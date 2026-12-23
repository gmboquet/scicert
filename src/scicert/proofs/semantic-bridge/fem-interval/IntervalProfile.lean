import PoissonEnergy

namespace SciCert.Scientific.IntervalFEM
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific SciCert.Scientific.Objects SciCert.Scientific.General

structure ProfileData where
  candidate : List RationalLiteral
  coefficient : List RationalLiteral
  exactFlux : List RationalLiteral
  exactSolution : List RationalLiteral
  load : List RationalLiteral
  mesh : List RationalLiteral
  rhs : List RationalLiteral
  stiffness : List (List RationalLiteral)
  energyUpper : RationalLiteral
  deriving DecidableEq

def matrixValue (rows : List (List RationalLiteral)) : Json := .array (rows.map literalListValue)
def decodeMatrixValue : Json → Option (List (List RationalLiteral))
  | .array rows => rows.mapM decodeLiteralList
  | _ => none

def profileValue (p : ProfileData) : Json := .object [
  ("candidate",literalListValue p.candidate),("coefficient",literalListValue p.coefficient),
  ("energy_upper",literalValue p.energyUpper),("exact_flux",literalListValue p.exactFlux),
  ("exact_solution",literalListValue p.exactSolution),("format",.string "scicert-poisson-interval/0.1"),
  ("load",literalListValue p.load),("mesh",literalListValue p.mesh),("rhs",literalListValue p.rhs),
  ("stiffness",matrixValue p.stiffness)]

def problemValue (p : ProfileData) : Json := .object [
  ("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",literalListValue p.coefficient),
  ("load",literalListValue p.load),("mesh",literalListValue p.mesh),
  ("profile",.string "poisson-interval-normalized-energy/0.1")]

def goalValue (p : ProfileData) : Json := .object [
  ("candidate",literalListValue p.candidate),("energy_upper",literalValue p.energyUpper),("problem",problemValue p)]

def extractProfile : Json → Option ProfileData
  | .object [("candidate",candidate),("coefficient",coefficient),("energy_upper",energyUpper),
      ("exact_flux",exactFlux),("exact_solution",exactSolution),("format",.string "scicert-poisson-interval/0.1"),
      ("load",load),("mesh",mesh),("rhs",rhs),("stiffness",stiffness)] => do
    let candidate ← decodeLiteralList candidate
    let coefficient ← decodeLiteralList coefficient
    let energyUpper ← decodeLiteral energyUpper
    let exactFlux ← decodeLiteralList exactFlux
    let exactSolution ← decodeLiteralList exactSolution
    let load ← decodeLiteralList load
    let mesh ← decodeLiteralList mesh
    let rhs ← decodeLiteralList rhs
    let stiffness ← decodeMatrixValue stiffness
    some ⟨candidate,coefficient,exactFlux,exactSolution,load,mesh,rhs,stiffness,energyUpper⟩
  | _ => none

def decodeProfile := Graph.checkedDecode extractProfile profileValue (fun _ => True)

theorem decodeProfile_source {input p} (accepted : decodeProfile input=some p) : input=profileValue p :=
  (Graph.checkedDecode_sound accepted).1

theorem decodeMatrixValue_complete (rows : List (List RationalLiteral)) : decodeMatrixValue (matrixValue rows)=some rows := by
  change (rows.map literalListValue).mapM decodeLiteralList=some rows
  induction rows with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons,List.mapM_cons,literalList_complete,ih];rfl

theorem decodeProfile_complete (p : ProfileData) : decodeProfile (profileValue p)=some p := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [profileValue,extractProfile,literalList_complete,decodeLiteral_complete,decodeMatrixValue_complete]

abbrev ProfileData.cells (p : ProfileData) := p.load.length

def ProfileShape (p : ProfileData) : Prop :=
  0<p.cells ∧ p.cells≤64 ∧ p.coefficient.length=p.cells ∧ p.mesh.length=p.cells+1 ∧
  p.candidate.length=p.cells+1 ∧ p.exactFlux.length=p.cells+1 ∧ p.exactSolution.length=p.cells+1 ∧
  p.rhs.length=p.cells+1 ∧ p.stiffness.length=p.cells+1 ∧ ∀ row∈p.stiffness,row.length=p.cells+1

instance (p : ProfileData) : Decidable (ProfileShape p) := by unfold ProfileShape;infer_instance

structure SizedProfile (p : ProfileData) where
  valid : ProfileShape p

def sourceVector (values : List RationalLiteral) (n : Nat) (size : values.length=n) : Vector Rat n :=
  Vector.ofFn fun i => (values.get ⟨i.val,by rw [size];exact i.isLt⟩).value

def SizedProfile.coefficient {p} (s : SizedProfile p) : Vector Rat p.cells := sourceVector p.coefficient _ s.valid.2.2.1
def SizedProfile.mesh {p} (s : SizedProfile p) : Vector Rat (p.cells+1) := sourceVector p.mesh _ s.valid.2.2.2.1
def SizedProfile.candidate {p} (s : SizedProfile p) : Vector Rat (p.cells+1) := sourceVector p.candidate _ s.valid.2.2.2.2.1
def SizedProfile.flux {p} (s : SizedProfile p) : Vector Rat (p.cells+1) := sourceVector p.exactFlux _ s.valid.2.2.2.2.2.1
def SizedProfile.solution {p} (s : SizedProfile p) : Vector Rat (p.cells+1) := sourceVector p.exactSolution _ s.valid.2.2.2.2.2.2.1
def SizedProfile.rhs {p} (s : SizedProfile p) : Vector Rat (p.cells+1) := sourceVector p.rhs _ s.valid.2.2.2.2.2.2.2.1
def SizedProfile.load {p} (_ : SizedProfile p) : Vector Rat p.cells := sourceVector p.load _ rfl

def SizedProfile.matrix {p} (s : SizedProfile p) : Fin (p.cells+1) → Fin (p.cells+1) → Rat := fun i j =>
  let row := p.stiffness.get ⟨i.val,by rw [s.valid.2.2.2.2.2.2.2.2.1];exact i.isLt⟩
  let size : row.length=p.cells+1 := s.valid.2.2.2.2.2.2.2.2.2 row (List.get_mem _ _)
  (sourceVector row _ size).get j

/- These equalities are nominal source binding, additional to mathematical
   agreement. An unrelated material/mesh with coincident energy is not enough. -/
structure ProfileCertificate (p : ProfileData) where
  sized : SizedProfile p
  geometry : IntervalMesh p.cells
  geometry_source : geometry.vertices=sized.mesh
  material : DiffusionElements geometry
  material_source : material.coefficient=sized.coefficient
  candidate : HomogeneousNodalField geometry
  candidate_source : candidate.values=sized.candidate
  assembly : AssemblyCertificate material sized.load sized.matrix sized.rhs
  poisson : PoissonCertificate material sized.load sized.solution sized.flux
  energy : EnergyCertificate poisson candidate p.energyUpper.value

def certifyProfile (p : ProfileData) : Option (ProfileCertificate p) := do
  if shape : ProfileShape p then
    let sized : SizedProfile p := ⟨shape⟩
    match geometrySource : certifyIntervalMesh sized.mesh with
    | none => none
    | some geometry =>
      match materialSource : certifyDiffusionElements geometry sized.coefficient with
      | none => none
      | some material =>
        match candidateSource : certifyHomogeneousField geometry sized.candidate with
        | none => none
        | some candidate => do
          let assembly ← certifyAssembly material sized.load sized.matrix sized.rhs
          let poisson ← certifyPoisson material sized.load sized.solution sized.flux
          let energy ← certifyEnergy poisson candidate p.energyUpper.value
          some ⟨sized,geometry,certifyIntervalMesh_source geometrySource,
            material,certifyDiffusionElements_source materialSource,
            candidate,certifyHomogeneousField_source candidateSource,assembly,poisson,energy⟩
  else none

structure OriginalCertificate (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) where
  parsed : Json
  parsing : parseBytes bytes limits=.ok parsed
  source : ProfileData
  original : normalizeFast parsed=profileValue source
  requested : requestedGoal=goalValue source
  certificate : ProfileCertificate source

def certifyOriginal (bytes : List UInt8) (limits : Limits) (requestedGoal : Json) :
    Option (OriginalCertificate bytes limits requestedGoal) := do
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok value =>
    match decoded : decodeProfile (normalizeFast value) with
    | none => none
    | some source =>
      if request : requestedGoal=goalValue source then
        let certificate ← certifyProfile source
        some ⟨value,parsed,source,decodeProfile_source decoded,request,certificate⟩
      else none

theorem OriginalCertificate.source_binding {bytes limits requestedGoal} (root : OriginalCertificate bytes limits requestedGoal) :
    parseBytes bytes limits=.ok root.parsed ∧ normalizeFast root.parsed=profileValue root.source ∧
    requestedGoal=goalValue root.source := ⟨root.parsing,root.original,root.requested⟩

theorem OriginalCertificate.solution_and_bound {bytes limits requestedGoal} (root : OriginalCertificate bytes limits requestedGoal) :
    WeakSolution root.certificate.material root.certificate.sized.load root.certificate.poisson.field ∧
    ∀ u : DirichletField root.certificate.geometry,
      WeakSolution root.certificate.material root.certificate.sized.load u →
      Real.sqrt (energyPair root.certificate.material (u.sub (p1Field root.certificate.candidate))
        (u.sub (p1Field root.certificate.candidate))) ≤ (root.source.energyUpper.value : ℝ) :=
  ⟨root.certificate.poisson.weak_solution,fun u h => root.certificate.energy.all_weak_solutions u h⟩

#print axioms decodeProfile_source
#print axioms decodeProfile_complete
#print axioms OriginalCertificate.source_binding
#print axioms OriginalCertificate.solution_and_bound
end SciCert.Scientific.IntervalFEM
