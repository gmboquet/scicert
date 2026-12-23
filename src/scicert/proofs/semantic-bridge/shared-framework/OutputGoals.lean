import OutputProfile

namespace SciCert.Scientific.Shared
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.General
open SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalEnergy

/- A proposition descriptor has no flux, dual or exact-solution witness. Its
   interpretation must exist and be unique independently of certificate search. -/
structure OutputGoal where
  candidate : List RationalLiteral
  coefficient : List RationalLiteral
  energyUpper : RationalLiteral
  load : List RationalLiteral
  mesh : List RationalLiteral
  outputUpper : RationalLiteral
  reported : RationalLiteral
  weights : List RationalLiteral
  deriving DecidableEq

def OutputGoal.ofData (p : IntervalOutput.Data) : OutputGoal :=
  ⟨p.primal.candidate,p.primal.coefficient,p.primal.energyUpper,p.primal.load,p.primal.mesh,p.outputUpper,p.reported,p.weights⟩

def OutputGoal.value (p : OutputGoal) : Json := .object [
  ("output_upper",literalValue p.outputUpper),
  ("primal",.object [("candidate",literalListValue p.candidate),("energy_upper",literalValue p.energyUpper),
    ("problem",.object [("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",literalListValue p.coefficient),
      ("load",literalListValue p.load),("mesh",literalListValue p.mesh),("profile",.string "poisson-interval-normalized-energy/0.1")])]),
  ("reported",literalValue p.reported),("weights",literalListValue p.weights)]

def extractOutputGoal : Json → Option OutputGoal
  | .object [("output_upper",outputUpper),("primal",.object [("candidate",candidate),("energy_upper",energyUpper),
      ("problem",.object [("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",coefficient),
        ("load",load),("mesh",mesh),("profile",.string "poisson-interval-normalized-energy/0.1")])]),
      ("reported",reported),("weights",weights)] => do
    let candidate ← decodeLiteralList candidate
    let coefficient ← decodeLiteralList coefficient
    let energyUpper ← decodeLiteral energyUpper
    let load ← decodeLiteralList load
    let mesh ← decodeLiteralList mesh
    let outputUpper ← decodeLiteral outputUpper
    let reported ← decodeLiteral reported
    let weights ← decodeLiteralList weights
    some ⟨candidate,coefficient,energyUpper,load,mesh,outputUpper,reported,weights⟩
  | _ => none

def decodeOutputGoal := Graph.checkedDecode extractOutputGoal OutputGoal.value (fun _ => True)
theorem decodeOutputGoal_source {input p} (accepted : decodeOutputGoal input=some p) : input=p.value :=
  (Graph.checkedDecode_sound accepted).1
theorem decodeOutputGoal_complete (p : OutputGoal) : decodeOutputGoal p.value=some p := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [OutputGoal.value,extractOutputGoal,literalList_complete,decodeLiteral_complete]

theorem OutputGoal.original_goal (p : IntervalOutput.Data) : (OutputGoal.ofData p).value=IntervalOutput.goalValue p := rfl

abbrev OutputGoal.cells (p : OutputGoal) := p.load.length
structure OutputShape (p : OutputGoal) : Prop where
  nonempty : 0<p.cells
  cap : p.cells≤64
  coefficient : p.coefficient.length=p.cells
  mesh : p.mesh.length=p.cells+1
  candidate : p.candidate.length=p.cells+1
  weights : p.weights.length=p.cells+1
  energy_nonnegative : 0≤p.energyUpper.value
  output_nonnegative : 0≤p.outputUpper.value

def OutputShape.meshVector {p} (s : OutputShape p) : Vector Rat (p.cells+1) := sourceVector p.mesh _ s.mesh
def OutputShape.coefficients {p} (s : OutputShape p) : Vector Rat p.cells := sourceVector p.coefficient _ s.coefficient
def OutputShape.candidateVector {p} (s : OutputShape p) : Vector Rat (p.cells+1) := sourceVector p.candidate _ s.candidate
def OutputShape.weightsVector {p} (s : OutputShape p) : Vector Rat (p.cells+1) := sourceVector p.weights _ s.weights
def OutputGoal.loadVector (p : OutputGoal) : Vector Rat p.cells := sourceVector p.load _ rfl

structure OutputContext (p : OutputGoal) where
  shape : OutputShape p
  geometry : IntervalMesh p.cells
  geometry_source : geometry.vertices=shape.meshVector
  material : DiffusionElements geometry
  material_source : material.coefficient=shape.coefficients
  candidate : HomogeneousNodalField geometry
  candidate_source : candidate.values=shape.candidateVector

def readOutputContext (p : OutputGoal) : Option (OutputContext p) := do
  if h : 0<p.cells ∧ p.cells≤64 ∧ p.coefficient.length=p.cells ∧ p.mesh.length=p.cells+1 ∧
      p.candidate.length=p.cells+1 ∧ p.weights.length=p.cells+1 ∧ 0≤p.energyUpper.value ∧ 0≤p.outputUpper.value then
    let shape : OutputShape p := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
    match gs : certifyIntervalMesh shape.meshVector with
    | none => none
    | some geometry =>
      match ms : certifyDiffusionElements geometry shape.coefficients with
      | none => none
      | some material =>
        match cs : certifyHomogeneousField geometry shape.candidateVector with
        | none => none
        | some candidate =>
          some ⟨shape,geometry,certifyIntervalMesh_source gs,material,certifyDiffusionElements_source ms,
            candidate,certifyHomogeneousField_source cs⟩
  else none

theorem geometry_ext {n} {first second : IntervalMesh n} (same : first.vertices=second.vertices) : first=second := by
  cases first;cases second;cases same;rfl
theorem material_ext {n} {mesh : IntervalMesh n} {first second : DiffusionElements mesh}
    (same : first.coefficient=second.coefficient) : first=second := by
  cases first;cases second;cases same;rfl
theorem nodal_ext {n} {mesh : IntervalMesh n} {first second : HomogeneousNodalField mesh}
    (same : first.values=second.values) : first=second := by
  cases first;cases second;cases same;rfl

theorem outputContext_unique {p} (first second : OutputContext p) : first=second := by
  cases first with | mk fs fg fgs fm fms fc fcs =>
    cases second with | mk ss sg sgs sm sms sc scs =>
      have shapes : fs=ss := Subsingleton.elim _ _
      cases shapes
      have geometries : fg=sg := geometry_ext (fgs.trans sgs.symm)
      cases geometries
      have materials : fm=sm := material_ext (fms.trans sms.symm)
      cases materials
      have candidates : fc=sc := nodal_ext (fcs.trans scs.symm)
      cases candidates
      rfl

/- This mathematical meaning quantifies over actual weak solutions. Existence
   and a well-formed source interpretation are mandatory; it is not 'some
   certificate verifies', and does not inspect any numerical witness fields. -/
noncomputable def OutputContext.holds {p} (context : OutputContext p) : Prop :=
  (∃ u : DirichletField context.geometry,WeakSolution context.material p.loadVector u) ∧
  ∀ u : DirichletField context.geometry,WeakSolution context.material p.loadVector u →
    Real.sqrt (energyPair context.material (u.sub (p1Field context.candidate)) (u.sub (p1Field context.candidate)))≤(p.energyUpper.value : ℝ) ∧
    |nodalOutput context.shape.weightsVector u-(p.reported.value : ℝ)|≤(p.outputUpper.value : ℝ)

noncomputable def outputMeaning (p : OutputGoal) : Prop := ∃ context : OutputContext p,context.holds

theorem outputMeaning_iff {p} (context : OutputContext p) : outputMeaning p ↔ context.holds := by
  constructor
  · rintro ⟨other,proof⟩
    have same := outputContext_unique other context
    cases same;exact proof
  · exact fun proof => ⟨context,proof⟩

def contextOfCertificate {p} (certificate : IntervalOutput.Certificate p) : OutputContext (OutputGoal.ofData p) :=
  let valid := certificate.primal.sized.valid
  let shape : OutputShape (OutputGoal.ofData p) := ⟨valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1,valid.2.2.2.2.1,
    certificate.sized.weights_length,certificate.primal.energy.nonnegative,certificate.nonnegative⟩
  ⟨shape,certificate.primal.geometry,certificate.primal.geometry_source,
    certificate.primal.material,certificate.primal.material_source,certificate.primal.candidate,certificate.primal.candidate_source⟩

theorem outputCertificate_meaning {p} (certificate : IntervalOutput.Certificate p) : outputMeaning (OutputGoal.ofData p) := by
  refine ⟨contextOfCertificate certificate,?_,?_⟩
  · exact ⟨certificate.primal.existence.field,certificate.primal.existence.weak_solution⟩
  · intro u weak
    exact ⟨certificate.primal.energy.sound u weak,certificate.output_sound u weak⟩

#print axioms decodeOutputGoal_source
#print axioms decodeOutputGoal_complete
#print axioms OutputGoal.original_goal
#print axioms outputContext_unique
#print axioms outputMeaning_iff
#print axioms outputCertificate_meaning
end SciCert.Scientific.Shared
