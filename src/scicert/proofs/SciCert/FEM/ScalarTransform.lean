import SciCert.FEM.P1Representative

/-! Smooth scalar transformations with actual derivative bounds. This is an
owned mathematical contract, not authority to accept producer functions or
derivative assertions through a packet. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
noncomputable section

structure ScalarTransform where
  function : ℝ → ℝ
  smooth : ContDiff ℝ ∞ function
  zero : function 0=0
  bound : NNReal
  derivative_bound : ∀ s,‖deriv function s‖≤bound

namespace ScalarTransform

theorem lipschitz (T : ScalarTransform) : LipschitzWith T.bound T.function := by
  apply lipschitzWith_of_nnnorm_deriv_le (T.smooth.differentiable (by simp))
  intro s
  exact_mod_cast T.derivative_bound s

theorem derivative_continuous (T : ScalarTransform) : Continuous (deriv T.function) :=
  T.smooth.continuous_deriv (by simp)

def value {d : Nat} (T : ScalarTransform) (u : Values d) : Values d :=
  T.lipschitz.compLp T.zero u

theorem value_ae {d : Nat} (T : ScalarTransform) (u : Values d) :
    (T.value u : Point d → ℝ)=ᵐ[measure d] (fun x => T.function (u x)) :=
  T.lipschitz.coeFn_compLp T.zero u

theorem gradient_memLp {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d) :
    MemLp (fun x => deriv T.function (u x) • g x) 2 (measure d) := by
  apply (Lp.memLp g).of_le_mul
    ((T.derivative_continuous.comp_aestronglyMeasurable (Lp.memLp u).aestronglyMeasurable).smul
      (Lp.memLp g).aestronglyMeasurable)
  exact Eventually.of_forall (fun x => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (T.derivative_bound _) (norm_nonneg _))

def gradient {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d) : Gradients d :=
  (T.gradient_memLp u g).toLp (fun x => deriv T.function (u x) • g x)

theorem gradient_ae {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d) :
    (T.gradient u g : Point d → Vector d)=ᵐ[measure d] (fun x => deriv T.function (u x) • g x) :=
  (T.gradient_memLp u g).coeFn_toLp

def test {d : Nat} (T : ScalarTransform) (t : Test d) : Test d where
  function := T.function ∘ t.function
  smooth := T.smooth.comp t.smooth
  compact := t.compact.comp_left T.zero

theorem smooth_gradient {d : Nat} (T : ScalarTransform) (t : Test d) (x : Point d) :
    smoothGradient (T.test t).function x=deriv T.function (t.function x) • smoothGradient t.function x := by
  have derivative := ((T.smooth.differentiable (by simp)) (t.function x)).hasDerivAt.comp_hasFDerivAt x
    ((t.smooth.differentiable (by simp)) x).hasFDerivAt
  ext i
  change fderiv ℝ (T.function ∘ t.function) x (direction d i)=
    deriv T.function (t.function x)*fderiv ℝ t.function x (direction d i)
  rw [derivative.fderiv]
  rfl

theorem test_value {d : Nat} (T : ScalarTransform) (t : Test d) :
    (T.test t).value=T.value t.value := by
  apply Lp.ext
  filter_upwards [(T.test t).value_ae,T.value_ae t.value,t.value_ae] with x transformed lifted source
  rw [transformed,lifted,source]
  rfl

theorem value_continuous {d : Nat} (T : ScalarTransform) : Continuous (T.value : Values d → Values d) :=
  T.lipschitz.continuous_compLp T.zero

theorem gradient_component_bound {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d)
    (i : Fin (d+1)) {G : ℝ} (bounded : ∀ᵐ y ∂measure d,‖g y i‖≤G) :
    ∀ᵐ y ∂measure d,‖T.gradient u g y i‖≤(T.bound : ℝ)*G := by
  filter_upwards [T.gradient_ae u g,bounded] with y same bound
  rw [same,PiLp.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_mul (T.derivative_bound _) bound (norm_nonneg _) T.bound.coe_nonneg

theorem gradient_support {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d)
    {K : Set (Point d)} (supported : ∀ᵐ y ∂measure d,y∉K → g y=0) :
    ∀ᵐ y ∂measure d,y∉K → T.gradient u g y=0 := by
  filter_upwards [T.gradient_ae u g,supported] with y same source outside
  rw [same,source outside,smul_zero]

#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.lipschitz
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.derivative_continuous
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.value_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.gradient_memLp
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.gradient_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.smooth_gradient
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.test_value
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.value_continuous
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.gradient_component_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.gradient_support
end ScalarTransform
end
end SciCert.FEM.DirichletGraph.Regularization
