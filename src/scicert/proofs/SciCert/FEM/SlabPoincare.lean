import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! An explicit slab Poincaré estimate. The transverse factor is an arbitrary
sigma-finite measure space, so this covers domains in two and three dimensions
contained in a finite-width slab. The constant comes from FTC and Cauchy–Schwarz,
not from a noncomputable choice of finite-dimensional norm equivalence. -/
namespace SciCert.FEM.SlabPoincare
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

theorem inner_toLp {f g : A → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f,hg.toLp g⟫_ℝ = ∫ x,f x*g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x first second
  simp [first,second,RCLike.inner_apply,mul_comm]

theorem norm_sq_toLp {f : A → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ x,(f x)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,inner_toLp]
  congr 1; funext x; ring

theorem squared_integral [IsFiniteMeasure μ] {f : A → ℝ} (hf : MemLp f 2 μ) :
    (∫ x,f x ∂μ)^2 ≤ μ.real univ * ∫ x,(f x)^2 ∂μ := by
  have one : MemLp (fun _ : A => (1 : ℝ)) 2 μ := memLp_const 1
  let c := one.toLp (fun _ : A => (1 : ℝ))
  let v := hf.toLp f
  have paired : ⟪c,v⟫_ℝ = ∫ x,f x ∂μ := by simpa [c,v] using inner_toLp one hf
  have constant : ‖c‖^2=μ.real univ := by simpa [c] using norm_sq_toLp one
  have squaredNorm : ‖v‖^2=∫ x,(f x)^2 ∂μ := norm_sq_toLp hf
  have cs := abs_real_inner_le_norm c v
  have square : ⟪c,v⟫_ℝ^2 ≤ ‖c‖^2*‖v‖^2 := by
    calc
      ⟪c,v⟫_ℝ^2 = |⟪c,v⟫_ℝ|^2 := (sq_abs _).symm
      _ ≤ (‖c‖*‖v‖)^2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr cs
      _ = _ := mul_pow _ _ _
  simpa only [paired,constant,squaredNorm] using square

theorem pointwise {f derivative : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b)
    (differentiable : ∀ t,HasDerivAt f (derivative t) t) (continuous : Continuous derivative)
    (boundary : f a=0) :
    (f x)^2 ≤ (b-a)*(∫ t in a..b,(derivative t)^2) := by
  have localSquare : MemLp derivative 2 (volume.restrict (Ioc a x)) := by
    apply (memLp_two_iff_integrable_sq continuous.aestronglyMeasurable).mpr
    exact ((continuous.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have cs := squared_integral localSquare
  have mass : (volume.restrict (Ioc a x)).real univ=x-a := by
    simpa only [Measure.real,Measure.restrict_apply_univ] using Real.volume_real_Ioc_of_le hx.1
  rw [mass,← intervalIntegral.integral_of_le hx.1,← intervalIntegral.integral_of_le hx.1] at cs
  have ftc : (∫ t in a..x,derivative t)=f x := by
    simpa [boundary] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => differentiable t) (continuous.intervalIntegrable a x)
  rw [ftc] at cs
  have monotone : (∫ t in a..x,(derivative t)^2) ≤ ∫ t in a..b,(derivative t)^2 :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ((continuous.pow 2).intervalIntegrable a b)
  exact cs.trans (mul_le_mul (by linarith [hx.2]) monotone
    (intervalIntegral.integral_nonneg hx.1 (fun _ _ => sq_nonneg _)) (by linarith))

theorem interval {f derivative : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (differentiable : ∀ t,HasDerivAt f (derivative t) t) (continuous : Continuous derivative)
    (boundary : f a=0) :
    (∫ t in a..b,(f t)^2) ≤ (b-a)^2*(∫ t in a..b,(derivative t)^2) := by
  have fc : Continuous f := continuous_iff_continuousAt.mpr (fun t => (differentiable t).continuousAt)
  have bound := intervalIntegral.integral_mono_on hab ((fc.pow 2).intervalIntegrable a b)
    (intervalIntegrable_const (μ := volume) (a := a) (b := b) (c := (b-a)*(∫ t in a..b,(derivative t)^2)))
    (fun x hx => pointwise hab hx differentiable continuous boundary)
  simpa [intervalIntegral.integral_const,smul_eq_mul,pow_two,mul_assoc] using bound

theorem whole_line {f derivative : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (differentiable : ∀ t,HasDerivAt f (derivative t) t) (continuous : Continuous derivative)
    (boundary : f a=0) (outside : ∀ t,t ∉ Ioc a b → f t=0)
    (integrableDerivative : Integrable (fun t => (derivative t)^2)) :
    (∫ t,(f t)^2) ≤ (b-a)^2*(∫ t,(derivative t)^2) := by
  have supported : (∫ t,(f t)^2) = ∫ t in a..b,(f t)^2 := by
    rw [intervalIntegral.integral_of_le hab]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht; rw [outside t ht]; norm_num
  rw [supported]
  apply (interval hab differentiable continuous boundary).trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [intervalIntegral.integral_of_le hab]
  exact integral_mono_measure Measure.restrict_le_self
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) integrableDerivative

theorem product {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    {f derivative : ℝ × E → ℝ} {a b : ℝ} (hab : a ≤ b)
    (differentiable : ∀ e t,HasDerivAt (fun s => f (s,e)) (derivative (t,e)) t)
    (continuous : ∀ e,Continuous (fun t => derivative (t,e)))
    (boundary : ∀ e,f (a,e)=0) (outside : ∀ t e,t ∉ Ioc a b → f (t,e)=0)
    (fSquare : Integrable (fun z => (f z)^2) (volume.prod ν))
    (derivativeSquare : Integrable (fun z => (derivative z)^2) (volume.prod ν)) :
    (∫ z,(f z)^2 ∂volume.prod ν) ≤ (b-a)^2*(∫ z,(derivative z)^2 ∂volume.prod ν) := by
  rw [integral_prod_symm _ fSquare,integral_prod_symm _ derivativeSquare,← integral_const_mul]
  apply integral_mono_ae fSquare.integral_prod_right (derivativeSquare.integral_prod_right.const_mul _)
  filter_upwards [derivativeSquare.prod_left_ae] with e integrable
  exact whole_line hab (differentiable e) (continuous e) (boundary e) (fun t ht => outside t e ht) integrable

/-- One-sided trace coercivity on a product. Only the left endpoint trace
vanishes. The right endpoint and transverse boundary values are unrestricted. -/
theorem product_restricted {E : Type*} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    {f derivative : ℝ × E → ℝ} {a b : ℝ} (hab : a ≤ b)
    (differentiable : ∀ e t, HasDerivAt (fun s => f (s,e)) (derivative (t,e)) t)
    (continuous : ∀ e, Continuous (fun t => derivative (t,e)))
    (boundary : ∀ᵐ e ∂ν, f (a,e) = 0)
    (fSquare : Integrable (fun z => (f z)^2) ((volume.restrict (Icc a b)).prod ν))
    (derivativeSquare : Integrable (fun z => (derivative z)^2) ((volume.restrict (Icc a b)).prod ν)) :
    (∫ z, (f z)^2 ∂(volume.restrict (Icc a b)).prod ν) ≤
      (b-a)^2*(∫ z, (derivative z)^2 ∂(volume.restrict (Icc a b)).prod ν) := by
  rw [integral_prod_symm _ fSquare, integral_prod_symm _ derivativeSquare, ← integral_const_mul]
  apply integral_mono_ae fSquare.integral_prod_right (derivativeSquare.integral_prod_right.const_mul _)
  filter_upwards [boundary] with e trace
  simpa only [intervalIntegral.integral_of_le hab, restrict_Ioc_eq_restrict_Icc] using
    interval hab (differentiable e) (continuous e) trace

#print axioms inner_toLp
#print axioms norm_sq_toLp
#print axioms squared_integral
#print axioms pointwise
#print axioms interval
#print axioms whole_line
#print axioms product
#print axioms product_restricted
end
end SciCert.FEM.SlabPoincare
