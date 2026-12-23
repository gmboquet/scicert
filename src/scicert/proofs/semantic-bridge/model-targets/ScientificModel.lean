import OutputGoals

namespace SciCert.Scientific.ModelTargets
open SciCert.Scientific.Shared SciCert.Scientific.Objects
open SciCert.Scientific.General
open SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalEnergy

/- This model/QoI descriptor deliberately excludes solver candidates, reports,
   numerical tolerances, fluxes and proof witnesses. The version fixes the
   normalized interval, homogeneous boundary condition and diffusion PDE. -/
structure OutputModel where
  coefficient : List RationalLiteral
  load : List RationalLiteral
  mesh : List RationalLiteral
  weights : List RationalLiteral
  deriving DecidableEq

def OutputModel.ofGoal (g : OutputGoal) : OutputModel :=
  ⟨g.coefficient,g.load,g.mesh,g.weights⟩

abbrev OutputModel.cells (m : OutputModel) := m.load.length
structure ModelShape (m : OutputModel) : Prop where
  nonempty : 0<m.cells
  cap : m.cells≤64
  coefficient : m.coefficient.length=m.cells
  mesh : m.mesh.length=m.cells+1
  weights : m.weights.length=m.cells+1

def ModelShape.meshVector {m} (s : ModelShape m) : Vector Rat (m.cells+1) := sourceVector m.mesh _ s.mesh
def ModelShape.coefficients {m} (s : ModelShape m) : Vector Rat m.cells := sourceVector m.coefficient _ s.coefficient
def ModelShape.weightsVector {m} (s : ModelShape m) : Vector Rat (m.cells+1) := sourceVector m.weights _ s.weights
def OutputModel.loadVector (m : OutputModel) : Vector Rat m.cells := sourceVector m.load _ rfl

structure ModelContext (m : OutputModel) where
  shape : ModelShape m
  geometry : IntervalMesh m.cells
  geometry_source : geometry.vertices=shape.meshVector
  material : DiffusionElements geometry
  material_source : material.coefficient=shape.coefficients

def modelContextOfOutput {g} (context : OutputContext g) : ModelContext (OutputModel.ofGoal g) :=
  ⟨⟨context.shape.nonempty,context.shape.cap,context.shape.coefficient,context.shape.mesh,context.shape.weights⟩,
    context.geometry,context.geometry_source,context.material,context.material_source⟩

theorem modelContext_unique {m} (first second : ModelContext m) : first=second := by
  cases first with | mk fs fg fgs fm fms =>
    cases second with | mk ss sg sgs sm sms =>
      have shapes : fs=ss := Subsingleton.elim _ _
      cases shapes
      have geometries : fg=sg := geometry_ext (fgs.trans sgs.symm)
      cases geometries
      have materials : fm=sm := material_ext (fms.trans sms.symm)
      cases materials
      rfl

noncomputable def modelValues (m : OutputModel) (q : ℝ) : Prop :=
  ∃ context : ModelContext m,∃ u : DirichletField context.geometry,
    WeakSolution context.material m.loadVector u ∧ nodalOutput context.shape.weightsVector u=q

noncomputable def ModelWellDefined (m : OutputModel) : Prop := ∃! q,modelValues m q
noncomputable def modelOutput (m : OutputModel) : ℝ := by
  classical
  exact if defined : ModelWellDefined m then Classical.choose defined else 0

theorem modelOutput_spec {m} (defined : ModelWellDefined m) : modelValues m (modelOutput m) := by
  rw [modelOutput,dif_pos defined]
  exact (Classical.choose_spec defined).1

theorem modelOutput_eq {m q} (defined : ModelWellDefined m) (value : modelValues m q) : modelOutput m=q := by
  rw [modelOutput,dif_pos defined]
  exact ((Classical.choose_spec defined).2 q value).symm

/- Numerical changes preserve the target only via this exact model equality,
   never because reported scalars happen to agree. -/
theorem modelOutput_congr {first second : OutputModel} (same : first=second) :
    modelOutput first=modelOutput second := congrArg modelOutput same

#print axioms modelContext_unique
#print axioms modelOutput_spec
#print axioms modelOutput_eq
#print axioms modelOutput_congr
end SciCert.Scientific.ModelTargets
