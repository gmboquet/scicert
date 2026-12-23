import SciCert.FEM.MeshInteriorBump
import SciCert.FEM.DirichletProblem

/-! Actual coordinate, measure and L2 interpretations between finite coordinate
arrays and the product-coordinate Dirichlet graph. Vector norm transport uses
the actual Euclidean continuous linear equivalence, not an array-norm label. -/
namespace SciCert.FEM.CartesianBridge
open MeasureTheory Set
open scoped InnerProductSpace ContDiff ENNReal
noncomputable section

def chart (d : Nat) : DirichletGraph.Point d ≃L[ℝ] SimplexIntegration.Coordinates (d+1) :=
  Fin.consEquivL ℝ (fun _ : Fin (d+1) => ℝ)

theorem chart_apply (d : Nat) (p : DirichletGraph.Point d) : chart d p=Fin.cons p.1 p.2 := rfl

theorem chart_symm_apply (d : Nat) (x : SimplexIntegration.Coordinates (d+1)) :
    (chart d).symm x=(x 0,fun i => x i.succ) := rfl

theorem chart_preserves (d : Nat) : MeasurePreserving (chart d) (DirichletGraph.measure d) volume := by
  have preserves := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (0 : Fin (d+1))).symm
  have same : (fun p : DirichletGraph.Point d => chart d p)=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).symm := by
    funext p
    change Fin.cons p.1 p.2=Fin.insertNth (α := fun _ : Fin (d+1) => ℝ) 0 p.1 p.2
    rw [Fin.insertNth_zero']
  change MeasurePreserving (fun p : DirichletGraph.Point d => chart d p) (DirichletGraph.measure d) volume
  rw [same]
  exact preserves

theorem chart_integral (d : Nat) (f : SimplexIntegration.Coordinates (d+1) → ℝ) :
    (∫ p,f (chart d p) ∂DirichletGraph.measure d)=∫ x,f x :=
  (chart_preserves d).integral_comp (chart d).toHomeomorph.measurableEmbedding f

theorem inverse_direction (d : Nat) (i : Fin (d+1)) :
    (chart d).symm (Pi.single i 1)=DirichletGraph.direction d i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · ext k <;> simp [chart_symm_apply,DirichletGraph.direction]
  · ext k <;> simp [chart_symm_apply,DirichletGraph.direction,Pi.single_apply,eq_comm]

def toVector (d : Nat) : SimplexIntegration.Coordinates (d+1) ≃L[ℝ] DirichletGraph.Vector d :=
  (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm

theorem toVector_apply (d : Nat) (v : SimplexIntegration.Coordinates (d+1)) (i : Fin (d+1)) :
    toVector d v i=v i := rfl

theorem derivative_pairing {d : Nat} {f : DirichletGraph.Point d → ℝ}
    (p : DirichletGraph.Point d) (v : SimplexIntegration.Coordinates (d+1))
    (differentiable : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f ((chart d).symm x)) (chart d p) v=
      ⟪toVector d v,DirichletGraph.smoothGradient f p⟫_ℝ := by
  have derivative := differentiable.hasFDerivAt.comp (chart d p)
    (chart d).symm.toContinuousLinearMap.hasFDerivAt
  trans fderiv ℝ f p ((chart d).symm v)
  · exact congrArg (fun L : SimplexIntegration.Coordinates (d+1) →L[ℝ] ℝ => L v) derivative.fderiv
  · have expansion := SimplexIntegration.linear_apply_sum
      ((fderiv ℝ f p).comp (chart d).symm.toContinuousLinearMap) v
    change fderiv ℝ f p ((chart d).symm v)=
      ∑ i,v i*fderiv ℝ f p ((chart d).symm (Pi.single i 1)) at expansion
    rw [expansion]
    simp_rw [inverse_direction]
    simp only [PiLp.inner_apply,DirichletGraph.smoothGradient,toVector_apply,RCLike.inner_apply,
      PiLp.toLp_apply,conj_trivial,mul_comm]

def vectorField {d : Nat} (q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1))
    (p : DirichletGraph.Point d) : DirichletGraph.Vector d := toVector d (q (chart d p))

def scalarField {d : Nat} (s : SimplexIntegration.Coordinates (d+1) → ℝ) (p : DirichletGraph.Point d) : ℝ :=
  s (chart d p)

theorem vectorField_memLp {d : Nat} {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (member : MemLp q 2 volume) : MemLp (vectorField q) 2 (DirichletGraph.measure d) :=
  (member.comp_measurePreserving (chart_preserves d)).continuousLinearMap_comp (toVector d).toContinuousLinearMap

theorem scalarField_memLp {d : Nat} {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (member : MemLp s 2 volume) : MemLp (scalarField s) 2 (DirichletGraph.measure d) :=
  member.comp_measurePreserving (chart_preserves d)

def flux {d : Nat} {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (member : MemLp q 2 volume) : DirichletGraph.Gradients d :=
  (vectorField_memLp member).toLp (vectorField q)

def source {d : Nat} {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (member : MemLp s 2 volume) : DirichletGraph.Values d :=
  (scalarField_memLp member).toLp (scalarField s)

theorem flux_agrees {d : Nat} {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (member : MemLp q 2 volume) : (flux member : DirichletGraph.Point d → DirichletGraph.Vector d)
      =ᵐ[DirichletGraph.measure d] vectorField q := (vectorField_memLp member).coeFn_toLp

theorem source_agrees {d : Nat} {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (member : MemLp s 2 volume) : (source member : DirichletGraph.Point d → ℝ)
      =ᵐ[DirichletGraph.measure d] scalarField s := (scalarField_memLp member).coeFn_toLp

theorem toVector_norm_sq (d : Nat) (v : SimplexIntegration.Coordinates (d+1)) :
    ‖toVector d v‖^2=∑ i,v i^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [toVector_apply,RCLike.inner_apply,pow_two]

theorem flux_norm_sq {d : Nat} {q : SimplexIntegration.Coordinates (d+1) → SimplexIntegration.Coordinates (d+1)}
    (member : MemLp q 2 volume) : ‖flux member‖^2=∫ x,∑ i,q x i^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  trans ∫ p,∑ i,q (chart d p) i^2 ∂DirichletGraph.measure d
  · apply integral_congr_ae
    filter_upwards [flux_agrees member] with p same
    rw [same,real_inner_self_eq_norm_sq]
    exact toVector_norm_sq d _
  · exact chart_integral d (fun x => ∑ i,q x i^2)

theorem source_norm_sq {d : Nat} {s : SimplexIntegration.Coordinates (d+1) → ℝ}
    (member : MemLp s 2 volume) : ‖source member‖^2=∫ x,(s x)^2 := by
  rw [DirichletGraph.norm_sq_of_ae (source member) (source_agrees member)]
  exact chart_integral d (fun x => (s x)^2)

theorem pull_test_supported {d : Nat} {domain : Set (SimplexIntegration.Coordinates (d+1))}
    {f : DirichletGraph.Point d → ℝ} (supported : tsupport f ⊆ (chart d) ⁻¹' domain) :
    tsupport (fun x => f ((chart d).symm x)) ⊆ domain := by
  have included : Function.support (fun x => f ((chart d).symm x)) ⊆
      (chart d).symm ⁻¹' tsupport f := fun _ nonzero => subset_tsupport f nonzero
  have closed : IsClosed ((chart d).symm ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage (chart d).symm.continuous
  intro x hx
  have member := supported (closure_minimal included closed hx)
  simpa only [mem_preimage,(chart d).apply_symm_apply] using member

#print axioms SciCert.FEM.CartesianBridge.chart_apply
#print axioms SciCert.FEM.CartesianBridge.chart_symm_apply
#print axioms SciCert.FEM.CartesianBridge.chart_preserves
#print axioms SciCert.FEM.CartesianBridge.chart_integral
#print axioms SciCert.FEM.CartesianBridge.inverse_direction
#print axioms SciCert.FEM.CartesianBridge.toVector_apply
#print axioms SciCert.FEM.CartesianBridge.derivative_pairing
#print axioms SciCert.FEM.CartesianBridge.vectorField_memLp
#print axioms SciCert.FEM.CartesianBridge.scalarField_memLp
#print axioms SciCert.FEM.CartesianBridge.flux_agrees
#print axioms SciCert.FEM.CartesianBridge.source_agrees
#print axioms SciCert.FEM.CartesianBridge.toVector_norm_sq
#print axioms SciCert.FEM.CartesianBridge.flux_norm_sq
#print axioms SciCert.FEM.CartesianBridge.source_norm_sq
#print axioms SciCert.FEM.CartesianBridge.pull_test_supported
end
end SciCert.FEM.CartesianBridge
