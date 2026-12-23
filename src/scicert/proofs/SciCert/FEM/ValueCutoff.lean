import SciCert.FEM.WeakChainRule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Concrete smooth value cutoffs obtained by integrating a smooth switch.
The derivative lies in [0,1], independently of scale. The function and its
derivative vanish at values within the shrinking cutoff band. -/
namespace SciCert.FEM.DirichletGraph.Regularization.ValueCutoff
open MeasureTheory Set Filter
open scoped ContDiff Topology Interval
noncomputable section

def weight (n : Nat) (s : ℝ) : ℝ :=
  SciCert.Foundation.Real.smoothTransition ((s/radius n)^2-1)

theorem weight_smooth (n : Nat) : ContDiff ℝ ∞ (weight n) := by
  apply SciCert.Foundation.Real.smoothTransition.contDiff.comp
  fun_prop

theorem weight_nonnegative (n : Nat) (s : ℝ) : 0≤weight n s :=
  SciCert.Foundation.Real.smoothTransition.nonneg _

theorem weight_le_one (n : Nat) (s : ℝ) : weight n s≤1 :=
  SciCert.Foundation.Real.smoothTransition.le_one _

theorem weight_zero (n : Nat) {s : ℝ} (small : |s|≤radius n) : weight n s=0 := by
  apply SciCert.Foundation.Real.smoothTransition.zero_of_nonpos
  have ratio : |s/radius n|≤1 := by
    rw [abs_div,abs_of_pos (radius_positive n)]
    exact (div_le_one (radius_positive n)).mpr small
  have square := pow_le_pow_left₀ (abs_nonneg (s/radius n)) ratio 2
  rw [sq_abs,one_pow] at square
  linarith

def function (n : Nat) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s,weight n t

theorem hasDerivAt (n : Nat) (s : ℝ) : HasDerivAt (function n) (weight n s) s :=
  intervalIntegral.integral_hasDerivAt_right ((weight_smooth n).continuous.intervalIntegrable _ _)
    (weight_smooth n).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    (weight_smooth n).continuous.continuousAt

theorem derivative (n : Nat) : deriv (function n)=weight n := funext (fun s => (hasDerivAt n s).deriv)

theorem smooth (n : Nat) : ContDiff ℝ ∞ (function n) := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun s => (hasDerivAt n s).differentiableAt,by rw [derivative];exact weight_smooth n⟩

theorem zero (n : Nat) : function n 0=0 := by simp [function]

def transform (n : Nat) : ScalarTransform where
  function := function n
  smooth := smooth n
  zero := zero n
  bound := 1
  derivative_bound s := by
    rw [derivative,Real.norm_of_nonneg (weight_nonnegative n s)]
    exact weight_le_one n s

theorem value_zero (n : Nat) {s : ℝ} (small : |s|≤radius n) : function n s=0 := by
  change (∫ t in (0 : ℝ)..s,weight n t)=0
  trans ∫ _ in (0 : ℝ)..s,(0 : ℝ)
  · apply intervalIntegral.integral_congr
    intro t inside
    apply weight_zero n
    have bound : |t|≤|s| := by simpa using abs_sub_left_of_mem_uIcc inside
    exact bound.trans small
  · simp

theorem value_bound (n : Nat) (s : ℝ) : ‖function n s‖≤‖s‖ := by
  have bound := (transform n).lipschitz.norm_sub_le s 0
  simpa only [transform,zero,sub_zero,NNReal.coe_one,one_mul] using bound

theorem weight_eventually_one {s : ℝ} (nonzero : s≠0) : ∀ᶠ n in atTop,weight n s=1 := by
  have positive : 0 < |s|/2 := div_pos (abs_pos.mpr nonzero) (by norm_num)
  have small := (tendsto_order.mp radius_tendsto).2 (|s|/2) positive
  filter_upwards [small] with n small
  apply SciCert.Foundation.Real.smoothTransition.one_of_one_le
  have ratio : 2 < |s/radius n| := by
    rw [abs_div,abs_of_pos (radius_positive n)]
    apply (lt_div_iff₀ (radius_positive n)).mpr
    linarith
  nlinarith [sq_abs (s/radius n),sq_nonneg (|s/radius n|-2)]

theorem derivative_tendsto {s : ℝ} (nonzero : s≠0) :
    Tendsto (fun n => deriv (function n) s) atTop (𝓝 1) := by
  simp_rw [derivative]
  exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (weight_eventually_one nonzero))

theorem value_tendsto (s : ℝ) : Tendsto (fun n => function n s) atTop (𝓝 s) := by
  have nonzero : ∀ᵐ t ∂(volume : Measure ℝ),t≠0 := by
    simpa only [Set.mem_singleton_iff] using
      (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ)))
  have integrals (a b : ℝ) :
      Tendsto (fun n => ∫ t in Ioc a b,weight n t) atTop (𝓝 (∫ _ in Ioc a b,(1 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (weight_smooth n).continuous.aestronglyMeasurable) (by
        exact integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
    · intro n
      exact Eventually.of_forall (fun t => by
        rw [Real.norm_of_nonneg (weight_nonnegative n t)]
        exact weight_le_one n t)
    · filter_upwards [ae_restrict_of_ae nonzero] with t nonzero
      exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (weight_eventually_one nonzero))
  have result := (integrals 0 s).sub (integrals s 0)
  change Tendsto (fun n => function n s) atTop
    (𝓝 (intervalIntegral (fun _ : ℝ => (1 : ℝ)) 0 s volume)) at result
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using result

#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.weight_smooth
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.weight_nonnegative
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.weight_le_one
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.weight_zero
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.hasDerivAt
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.derivative
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.smooth
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.zero
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.value_zero
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.value_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.weight_eventually_one
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.derivative_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.ValueCutoff.value_tendsto
end
end SciCert.FEM.DirichletGraph.Regularization.ValueCutoff
