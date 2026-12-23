import SciCert.FEM.P1Green
import SciCert.FEM.MeshEnergyRadius
import SciCert.FEM.WeakGradient

/-! Actual source-defined P1 states in the distributional H1 graph. Finite
trace/matrix checks derive the weak gradient. Homogeneous Dirichlet completion
membership remains a separate approximation theorem, not a packet assertion. -/
namespace SciCert.FEM.CartesianBridge
open MeasureTheory
open scoped ContDiff
noncomputable section

theorem pull_coordinateDerivative {d : Nat} (t : DirichletGraph.Test d) (i : Fin (d+1)) (p : DirichletGraph.Point d) :
    SimplexIntegration.coordinateDerivative (fun x => t.function ((chart d).symm x)) i (chart d p)=t.partial i p := by
  have derivative := (t.smooth.differentiable (by simp) p).hasFDerivAt.comp (chart d p)
    (chart d).symm.toContinuousLinearMap.hasFDerivAt
  rw [DirichletGraph.Test.partial_apply]
  change fderiv ℝ (fun x => t.function ((chart d).symm x)) (chart d p) (Pi.single i 1)=_
  trans fderiv ℝ t.function p ((chart d).symm (Pi.single i 1))
  · exact congrArg (fun L : SimplexIntegration.Coordinates (d+1) →L[ℝ] ℝ => L (Pi.single i 1)) derivative.fderiv
  · rw [inverse_direction]

#print axioms SciCert.FEM.CartesianBridge.pull_coordinateDerivative
end
end SciCert.FEM.CartesianBridge

namespace SciCert.FEM.SimplexIntegration.RationalP1Data
open MeasureTheory Set
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

def value (data : RationalP1Data mesh pairing) : DirichletGraph.Values d :=
  CartesianBridge.source data.field_memLp

def gradientValue (data : RationalP1Data mesh pairing) : DirichletGraph.Gradients d :=
  CartesianBridge.flux data.gradientField_memLp

theorem isWeakGradient (data : RationalP1Data mesh pairing) :
    DirichletGraph.IsWeakGradient data.value data.gradientValue := by
  intro t i
  let test : Coordinates (d+1) → ℝ := fun x => t.function ((CartesianBridge.chart d).symm x)
  have smooth : ContDiff ℝ 1 test := (t.smooth.comp (CartesianBridge.chart d).symm.contDiff).of_le (by simp)
  have transported : (∫ p,data.field (CartesianBridge.chart d p)*coordinateDerivative test i (CartesianBridge.chart d p)+
      data.gradientField (CartesianBridge.chart d p) i*test (CartesianBridge.chart d p) ∂DirichletGraph.measure d)=0 :=
    (CartesianBridge.chart_integral d (fun x => data.field x*coordinateDerivative test i x+data.gradientField x i*test x)).trans
      (data.weak_derivative smooth i)
  apply eq_neg_iff_add_eq_zero.mpr
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  trans ∫ p,data.field (CartesianBridge.chart d p)*coordinateDerivative test i (CartesianBridge.chart d p)+
      data.gradientField (CartesianBridge.chart d p) i*test (CartesianBridge.chart d p) ∂DirichletGraph.measure d
  · apply integral_congr_ae
    filter_upwards [CartesianBridge.source_agrees data.field_memLp,CartesianBridge.flux_agrees data.gradientField_memLp,
      (DirichletGraph.coordinate d i).coeFn_compLp data.gradientValue,t.partialValue_ae i,t.value_ae] with p vp gp cp tp tv
    change ⟪(CartesianBridge.source data.field_memLp : DirichletGraph.Values d) p,(t.partialValue i : DirichletGraph.Values d) p⟫_ℝ+
      ⟪((DirichletGraph.coordinate d i).compLp data.gradientValue : DirichletGraph.Values d) p,(t.value : DirichletGraph.Values d) p⟫_ℝ=_
    rw [vp,tp,cp,tv]
    change ⟪CartesianBridge.scalarField data.field p,t.partial i p⟫_ℝ+
      ⟪DirichletGraph.coordinate d i (CartesianBridge.flux data.gradientField_memLp p),t.function p⟫_ℝ=_
    rw [gp]
    simp only [CartesianBridge.scalarField,CartesianBridge.vectorField,DirichletGraph.coordinate_apply,
      CartesianBridge.toVector_apply,RCLike.inner_apply,conj_trivial]
    rw [CartesianBridge.pull_coordinateDerivative t i p]
    change _=data.field (CartesianBridge.chart d p)*t.partial i p+
      data.gradientField (CartesianBridge.chart d p) i*t.function ((CartesianBridge.chart d).symm (CartesianBridge.chart d p))
    rw [(CartesianBridge.chart d).symm_apply_apply]
    ring
  · exact transported

def h1 (data : RationalP1Data mesh pairing) : DirichletGraph.H1 d :=
  ⟨WithLp.toLp 2 (data.value,data.gradientValue),(DirichletGraph.mem_weakGraph _).mpr data.isWeakGradient⟩

theorem h1_value (data : RationalP1Data mesh pairing) : DirichletGraph.H1.values d data.h1=data.value := rfl
theorem h1_gradient (data : RationalP1Data mesh pairing) : DirichletGraph.H1.gradients d data.h1=data.gradientValue := rfl

theorem value_norm (data : RationalP1Data mesh pairing) : ‖data.value‖^2=(data.normSquared : ℝ) := by
  rw [value,CartesianBridge.source_norm_sq,data.field_norm_integral]

/-- A Dirichlet state with the actual P1 value has its physical gradient
determined by weak-gradient uniqueness, rather than an independent assertion. -/
theorem gradient_of_value (data : RationalP1Data mesh pairing) {domain : Set (DirichletGraph.Point d)}
    (candidate : DirichletGraph.Space d domain) (valueAgrees : DirichletGraph.values domain candidate=data.value) :
    DirichletGraph.gradients domain candidate=CartesianBridge.flux (mesh.constantGradient_memLp data.gradient) := by
  have first := DirichletGraph.isWeakGradient domain candidate
  rw [valueAgrees] at first
  exact first.unique data.isWeakGradient

theorem energy_radius_of_value (data : RationalP1Data mesh pairing)
    {loads : Fin count → ℚ} (certificate : MeshVariationalBridge.RationalRT0Certificate mesh pairing loads)
    (boundary : MeshBoundary pairing) (slab : MeshVariationalBridge.Slab mesh) (diffusion : ℚ) (positive : 0<diffusion)
    (candidate : DirichletGraph.Space d (MeshVariationalBridge.domain mesh))
    (valueAgrees : DirichletGraph.values (MeshVariationalBridge.domain mesh) candidate=data.value)
    (radius : ℚ) (nonnegative : 0≤radius)
    (bound : diffusion⁻¹*certificate.residualSquared diffusion data.gradient≤radius^2) :
    ‖(MeshVariationalBridge.gradient mesh (diffusion : ℝ) loads (by exact_mod_cast positive)).map
      ((MeshVariationalBridge.problem mesh (diffusion : ℝ) loads).value
        (slab.stable (diffusion : ℝ) loads (by exact_mod_cast positive)).defined-candidate)‖≤(radius : ℝ) :=
  certificate.energy_radius boundary slab diffusion positive candidate data.gradient
    (data.gradient_of_value candidate valueAgrees) radius nonnegative bound

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.isWeakGradient
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.h1
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.h1_value
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.h1_gradient
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.value_norm
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradient_of_value
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.energy_radius_of_value
end
end SciCert.FEM.SimplexIntegration.RationalP1Data
