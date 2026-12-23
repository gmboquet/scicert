import IntervalFlux
import IntervalProfile

namespace SciCert.Scientific.FluxProfile
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific SciCert.Scientific.Objects
open SciCert.Scientific.General SciCert.Scientific.IntervalFEM
open scoped BigOperators

structure Data where
  candidate : List RationalLiteral
  coefficient : List RationalLiteral
  energyUpper : RationalLiteral
  flux : List RationalLiteral
  load : List RationalLiteral
  mesh : List RationalLiteral
  deriving DecidableEq

def value (p : Data) : Json := .object [
  ("candidate",literalListValue p.candidate),("coefficient",literalListValue p.coefficient),
  ("energy_upper",literalValue p.energyUpper),("flux",literalListValue p.flux),
  ("format",.string "scicert-equilibrated-interval/0.1"),("load",literalListValue p.load),("mesh",literalListValue p.mesh)]

def problemValue (p : Data) : Json := .object [
  ("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",literalListValue p.coefficient),
  ("load",literalListValue p.load),("mesh",literalListValue p.mesh),
  ("profile",.string "poisson-interval-normalized-energy/0.1")]

def goalValue (p : Data) : Json := .object [
  ("candidate",literalListValue p.candidate),("energy_upper",literalValue p.energyUpper),("problem",problemValue p)]

def extract : Json → Option Data
  | .object [("candidate",candidate),("coefficient",coefficient),("energy_upper",energyUpper),("flux",flux),
      ("format",.string "scicert-equilibrated-interval/0.1"),("load",load),("mesh",mesh)] => do
    let candidate ← decodeLiteralList candidate
    let coefficient ← decodeLiteralList coefficient
    let energyUpper ← decodeLiteral energyUpper
    let flux ← decodeLiteralList flux
    let load ← decodeLiteralList load
    let mesh ← decodeLiteralList mesh
    some ⟨candidate,coefficient,energyUpper,flux,load,mesh⟩
  | _ => none

def decode := Graph.checkedDecode extract value (fun _ => True)

theorem decode_source {input p} (accepted : decode input=some p) : input=value p :=
  (Graph.checkedDecode_sound accepted).1

theorem decode_complete (p : Data) : decode (value p)=some p := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [value,extract,literalList_complete,decodeLiteral_complete]

abbrev Data.cells (p : Data) := p.load.length
def Shape (p : Data) : Prop :=
  0<p.cells ∧ p.cells≤64 ∧ p.coefficient.length=p.cells ∧ p.mesh.length=p.cells+1 ∧
  p.candidate.length=p.cells+1 ∧ p.flux.length=p.cells+1
instance (p : Data) : Decidable (Shape p) := by unfold Shape;infer_instance
structure Sized (p : Data) where
  valid : Shape p
def Sized.coefficient {p} (s : Sized p) : Vector Rat p.cells := sourceVector p.coefficient _ s.valid.2.2.1
def Sized.mesh {p} (s : Sized p) : Vector Rat (p.cells+1) := sourceVector p.mesh _ s.valid.2.2.2.1
def Sized.candidate {p} (s : Sized p) : Vector Rat (p.cells+1) := sourceVector p.candidate _ s.valid.2.2.2.2.1
def Sized.flux {p} (s : Sized p) : Vector Rat (p.cells+1) := sourceVector p.flux _ s.valid.2.2.2.2.2
def Sized.load {p} (_ : Sized p) : Vector Rat p.cells := sourceVector p.load _ rfl

/- Owned rational existence producer for this special one-dimensional class.
   It shifts the equilibrated flux to meet both Dirichlet boundaries and
   integrates it. ALL resulting equations are independently rechecked by
   certifyPoisson. Neither its success nor totality is assumed as an axiom.
   This private existence witness is NOT the submitted majorant flux. -/
def existenceFlux {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) : Vector Rat (n+1) :=
  let displacement := ∑ c,(flux.get c.castSucc*mesh.length c-load.get c*(mesh.length c)^2/2)/material.coefficient.get c
  let compliance := ∑ c,mesh.length c/material.coefficient.get c
  Vector.ofFn fun i => flux.get i-displacement/compliance

def existenceSolution {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) : Vector Rat (n+1) :=
  Vector.ofFn fun i => ∑ c : Fin n,if c.val < i.val then
    (flux.get c.castSucc*mesh.length c-load.get c*(mesh.length c)^2/2)/material.coefficient.get c else 0

structure Certificate (p : Data) where
  sized : Sized p
  geometry : IntervalMesh p.cells
  geometry_source : geometry.vertices=sized.mesh
  material : DiffusionElements geometry
  material_source : material.coefficient=sized.coefficient
  candidate : HomogeneousNodalField geometry
  candidate_source : candidate.values=sized.candidate
  existence : PoissonCertificate material sized.load
    (existenceSolution material sized.load (existenceFlux material sized.load sized.flux))
    (existenceFlux material sized.load sized.flux)
  energy : FluxEnergyCertificate material sized.load sized.flux candidate p.energyUpper.value

def certify (p : Data) : Option (Certificate p) := do
  if shape : Shape p then
    let sized : Sized p := ⟨shape⟩
    match gs : certifyIntervalMesh sized.mesh with
    | none => none
    | some geometry =>
      match ms : certifyDiffusionElements geometry sized.coefficient with
      | none => none
      | some material =>
        match cs : certifyHomogeneousField geometry sized.candidate with
        | none => none
        | some candidate => do
          let energy ← certifyFluxEnergy material sized.load sized.flux candidate p.energyUpper.value
          let q := existenceFlux material sized.load sized.flux
          let u := existenceSolution material sized.load q
          let existence ← certifyPoisson material sized.load u q
          some ⟨sized,geometry,certifyIntervalMesh_source gs,material,certifyDiffusionElements_source ms,
            candidate,certifyHomogeneousField_source cs,existence,energy⟩
  else none

structure OriginalCertificate (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  source : Data
  original : normalizeFast parsed=value source
  requested : requestedGoal=goalValue source
  certificate : Certificate source

def certifyOriginal (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) :
    Option (OriginalCertificate bytes limits requestedGoal) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok input =>
    match decoded : decode (normalizeFast input) with
    | none => none
    | some source =>
      if requested : requestedGoal=goalValue source then
        let certificate ← certify source
        some ⟨input,parsed,source,decode_source decoded,requested,certificate⟩
      else none

theorem OriginalCertificate.source_binding {bytes limits requestedGoal} (root : OriginalCertificate bytes limits requestedGoal) :
    parseBytes bytes limits=.ok root.parsed ∧ normalizeFast root.parsed=value root.source ∧
    requestedGoal=goalValue root.source := ⟨root.parsing,root.original,root.requested⟩

theorem OriginalCertificate.solution_and_bound {bytes limits requestedGoal} (root : OriginalCertificate bytes limits requestedGoal) :
    (∃ u : DirichletField root.certificate.geometry,WeakSolution root.certificate.material root.certificate.sized.load u) ∧
    ∀ u : DirichletField root.certificate.geometry,WeakSolution root.certificate.material root.certificate.sized.load u →
      Real.sqrt (energyPair root.certificate.material (u.sub (p1Field root.certificate.candidate))
        (u.sub (p1Field root.certificate.candidate))) ≤ (root.source.energyUpper.value : ℝ) :=
  ⟨⟨root.certificate.existence.field,root.certificate.existence.weak_solution⟩,
    fun u weak => root.certificate.energy.sound u weak⟩

#print axioms decode_source
#print axioms decode_complete
#print axioms OriginalCertificate.source_binding
#print axioms OriginalCertificate.solution_and_bound
end SciCert.Scientific.FluxProfile
