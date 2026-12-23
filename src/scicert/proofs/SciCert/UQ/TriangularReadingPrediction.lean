import SciCert.UQ.TriangularHistoryEnvelope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! A new reading has the original latent calibrated response plus a fresh
centered triangular error. Every frozen interval of future reading centers
has an explicit conditional probability, even for negative latent values. -/
namespace SciCert.UQ.TriangularReadingPrediction

open Set MeasureTheory
open TriangularHistoryEnvelope (kernel kernel_nonneg)

def cdfQ (w x : ℚ) : ℚ :=
  if x ≤ -w then 0 else if x ≤ 0 then (w+x)^2 / (2*w^2)
  else if x ≤ w then 1 - (w-x)^2 / (2*w^2) else 1

def probabilityQ (w lo hi y : ℚ) : ℚ := cdfQ w (hi-y) - cdfQ w (lo-y)

def bounds (w lo hi a b : ℚ) : ℚ × ℚ :=
  (min (probabilityQ w lo hi a) (probabilityQ w lo hi b),
   probabilityQ w lo hi (max a (min b ((lo+hi)/2))))

noncomputable section

def density (w x : ℝ) : ℝ := kernel w |x|

def cdf (w x : ℝ) : ℝ := ∫ t in (-w)..x, density w t

def probability (w lo hi y : ℝ) : ℝ := cdf w (hi-y) - cdf w (lo-y)

private theorem density_continuous (w : ℝ) : Continuous (density w) := by
  unfold density kernel
  exact (continuous_const.max (continuous_const.sub continuous_abs)).div_const _

private theorem vanishes {w x : ℝ} (outside : w ≤ |x|) : density w x = 0 := by
  simp [density,kernel,max_eq_left (sub_nonpos.mpr outside)]

private theorem support_inside (w : ℝ) : Function.support (density w) ⊆ Ioc (-w) w := by
  intro x hx
  have small : |x| < w := lt_of_not_ge fun h => hx (vanishes h)
  exact ⟨(abs_lt.mp small).1,(abs_lt.mp small).2.le⟩

private theorem rising {w a b : ℝ} (ha : -w ≤ a) (hab : a ≤ b) (hb : b ≤ 0) :
    (∫ t in a..b, density w t) = ((w+b)^2-(w+a)^2)/(2*w^2) := by
  have affine : (∫ t in a..b, density w t) = ∫ t in a..b, (w+t)/w^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have sign := ht.2.trans hb
    have nonneg : 0 ≤ w+t := by linarith [ht.1]
    simp [density,kernel,abs_of_nonpos sign,max_eq_right nonneg]
  have linear : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  have fixed : IntervalIntegrable (fun _ : ℝ => w) volume a b := intervalIntegrable_const
  rw [affine, intervalIntegral.integral_div, intervalIntegral.integral_add fixed linear,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  by_cases zero : w = 0
  · simp [zero]
  · field_simp [zero] <;> ring

private theorem falling {w a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (∫ t in a..b, density w t) = ((w-a)^2-(w-b)^2)/(2*w^2) := by
  have affine : (∫ t in a..b, density w t) = ∫ t in a..b, (w-t)/w^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    have sign := ha.trans ht.1
    have nonneg := sub_nonneg.mpr (ht.2.trans hb)
    simp [density,kernel,abs_of_nonneg sign,max_eq_right nonneg]
  have linear : IntervalIntegrable (fun x : ℝ => x) volume a b := continuous_id.intervalIntegrable _ _
  have fixed : IntervalIntegrable (fun _ : ℝ => w) volume a b := intervalIntegrable_const
  rw [affine, intervalIntegral.integral_div, intervalIntegral.integral_sub fixed linear,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]
  by_cases zero : w = 0
  · simp [zero]
  · field_simp [zero] <;> ring

private theorem left_tail {w x : ℝ} (hx : x ≤ -w) : cdf w x = 0 := by
  calc
    cdf w x = ∫ _ in (-w)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_ge hx] at ht
      exact vanishes (by linarith [ht.2,neg_le_abs t])
    _ = 0 := intervalIntegral.integral_zero

private theorem right_tail {w x : ℝ} (hx : w ≤ x) : cdf w x = cdf w w := by
  have zero : (∫ t in w..x, density w t) = 0 := by
    calc
      _ = ∫ _ in w..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hx] at ht
        exact vanishes (ht.1.trans (le_abs_self t))
      _ = 0 := intervalIntegral.integral_zero
  have c := density_continuous w
  simpa [cdf,zero] using
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (c.intervalIntegrable (-w) w) (c.intervalIntegrable w x)).symm

private theorem positive_branch {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (h : x ≤ w) :
    cdf w x = 1 - (w-x)^2/(2*w^2) := by
  have c := density_continuous w
  rw [cdf, ← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-w) 0) (c.intervalIntegrable 0 x),
    rising (w := w) (a := -w) (b := 0) le_rfl (by linarith) le_rfl, falling (w := w) le_rfl hx h]
  field_simp [hw.ne'] <;> ring

theorem cdf_formula {w : ℝ} (hw : 0 < w) (x : ℝ) :
    cdf w x = if x ≤ -w then 0 else if x ≤ 0 then (w+x)^2/(2*w^2)
      else if x ≤ w then 1-(w-x)^2/(2*w^2) else 1 := by
  by_cases left : x ≤ -w
  · simpa only [if_pos left] using left_tail left
  rw [if_neg left]
  by_cases neg : x ≤ 0
  · rw [if_pos neg,cdf,rising le_rfl (le_of_not_ge left) neg]
    ring
  rw [if_neg neg]
  by_cases right : x ≤ w
  · simpa only [if_pos right] using positive_branch hw (le_of_not_ge neg) right
  rw [if_neg right,right_tail (le_of_not_ge right),positive_branch hw hw.le le_rfl]
  simp

theorem cdfQ_cast {w : ℚ} (hw : 0 < w) (x : ℚ) : (cdfQ w x : ℝ) = cdf w x := by
  rw [cdf_formula (by exact_mod_cast hw)]
  by_cases a : x ≤ -w
  · have ar : (x : ℝ) ≤ -(w : ℝ) := by exact_mod_cast a
    simp [cdfQ,a,ar]
  · have ar : ¬ (x : ℝ) ≤ -(w : ℝ) := by exact_mod_cast a
    by_cases b : x ≤ 0
    · have br : (x : ℝ) ≤ 0 := by exact_mod_cast b
      simp [cdfQ,a,ar,b,br]
    · have br : ¬ (x : ℝ) ≤ 0 := by exact_mod_cast b
      by_cases c : x ≤ w
      · have cr : (x : ℝ) ≤ w := by exact_mod_cast c
        simp [cdfQ,a,ar,b,br,c,cr]
      · have cr : ¬ (x : ℝ) ≤ w := by exact_mod_cast c
        simp [cdfQ,a,ar,b,br,c,cr]

theorem probabilityQ_cast {w : ℚ} (hw : 0 < w) (lo hi y : ℚ) :
    (probabilityQ w lo hi y : ℝ) = probability w lo hi y := by
  simp only [probabilityQ,probability,Rat.cast_sub,cdfQ_cast hw]

theorem kernel_integral {w : ℝ} (hw : 0 < w) : (∫ e : ℝ, kernel w |e|) = 1 := by
  change (∫ e : ℝ, density w e) = 1
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (support_inside w)]
  simpa [cdf] using positive_branch hw hw.le (le_refl w)

theorem probability_integral {w lo hi : ℝ} (hw : 0 < w) (h : lo ≤ hi) (y : ℝ) :
    probability w lo hi y = ∫ e in Icc (lo-y) (hi-y), kernel w |e| := by
  have c := density_continuous w
  unfold probability cdf
  rw [intervalIntegral.integral_interval_sub_left
    (c.intervalIntegrable (-w) (hi-y)) (c.intervalIntegrable (-w) (lo-y)),
    intervalIntegral.integral_of_le (sub_le_sub_right h y),integral_Icc_eq_integral_Ioc] <;> rfl

private theorem density_integrable (w : ℝ) : Integrable (density w) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := Icc (-w) w)
    (fun _ hx => Ioc_subset_Icc_self (support_inside w hx))).mp
  exact (density_continuous w).continuousOn.integrableOn_compact isCompact_Icc

def noise (w : ℝ) : Measure ℝ := volume.withDensity (fun e => ENNReal.ofReal (density w e))

theorem noise_probability {w : ℝ} (hw : 0 < w) : IsProbabilityMeasure (noise w) := by
  constructor
  rw [noise,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable w) (Filter.Eventually.of_forall fun x => kernel_nonneg w |x|)]
  change ENNReal.ofReal (∫ x : ℝ, kernel w |x|) = 1
  rw [kernel_integral hw,ENNReal.ofReal_one]

/-- Under independent fresh noise, fixing the shared calibrated center y
leaves exactly this translated interval in the original error measure. -/
theorem noise_reading_probability {w lo hi : ℝ} (hw : 0 < w) (ordered : lo ≤ hi) (y : ℝ) :
    noise w {e | lo ≤ y+e ∧ y+e ≤ hi} = ENNReal.ofReal (probability w lo hi y) := by
  have sets : {e : ℝ | lo ≤ y+e ∧ y+e ≤ hi} = Icc (lo-y) (hi-y) := by
    ext e
    change (lo ≤ y+e ∧ y+e ≤ hi) ↔ (lo-y ≤ e ∧ e ≤ hi-y)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [sets,noise,withDensity_apply _ measurableSet_Icc,probability_integral hw ordered y]
  exact (ofReal_integral_eq_lintegral_ofReal (density_integrable w).integrableOn
    (Filter.Eventually.of_forall fun x => kernel_nonneg w |x|)).symm

/-- The product with a fresh instrument error integrates the single-center
probability over the fitted latent distribution. This holds for a finite
unnormalized evidence measure as well as a normalized posterior. -/
theorem independent_reading_event {Ω : Type*} [MeasurableSpace Ω] (prior : Measure Ω)
    (center : Ω → ℝ) (measured : Measurable center) {w lo hi : ℝ} (hw : 0 < w) (ordered : lo ≤ hi) :
    (prior.prod (noise w)) {p | lo ≤ center p.1 + p.2 ∧ center p.1 + p.2 ≤ hi} =
      ∫⁻ z, ENNReal.ofReal (probability w lo hi (center z)) ∂prior := by
  letI : IsProbabilityMeasure (noise w) := noise_probability hw
  have sum : Measurable (fun p : Ω × ℝ => center p.1 + p.2) := (measured.comp measurable_fst).add measurable_snd
  have event : MeasurableSet {p : Ω × ℝ | lo ≤ center p.1 + p.2 ∧ center p.1 + p.2 ≤ hi} :=
    (measurableSet_le measurable_const sum).inter (measurableSet_le sum measurable_const)
  rw [Measure.prod_apply event]
  exact lintegral_congr fun z => noise_reading_probability hw ordered (center z)

theorem probability_mem_unit {w lo hi : ℝ} (hw : 0 < w) (h : lo ≤ hi) (y : ℝ) :
    0 ≤ probability w lo hi y ∧ probability w lo hi y ≤ 1 := by
  rw [probability_integral hw h]
  have nonneg := fun x : ℝ => kernel_nonneg w |x|
  refine ⟨integral_nonneg nonneg,?_⟩
  rw [← kernel_integral hw]
  exact setIntegral_le_integral (density_integrable w) (Filter.Eventually.of_forall nonneg)

@[simp] theorem singleton (w t y : ℝ) : probability w t t y = 0 := sub_self _

private theorem cdf_derivative (w x : ℝ) : HasDerivAt (cdf w) (density w x) x := by
  have c := density_continuous w
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (-w) x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private theorem probability_derivative (w lo hi y : ℝ) : HasDerivAt (probability w lo hi)
    (density w (lo-y) - density w (hi-y)) y := by
  have upper := (cdf_derivative w (hi-y)).comp y ((hasDerivAt_const y hi).sub (hasDerivAt_id y))
  have lower := (cdf_derivative w (lo-y)).comp y ((hasDerivAt_const y lo).sub (hasDerivAt_id y))
  convert upper.sub lower using 1 <;> first | rfl | ring

theorem probability_continuous {w : ℝ} (_hw : 0 < w) (lo hi : ℝ) : Continuous (probability w lo hi) :=
  continuous_iff_continuousAt.mpr fun y => (probability_derivative w lo hi y).continuousAt

/-- The mass of a fresh reading under the fitted, unnormalized measure is
the original real-valued likelihood integral weighted by the interval's
conditional probability at the shared calibrated center. -/
theorem weighted_independent_reading_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L center : Ω → ℝ) (integrable : Integrable L μ) (nonnegative : 0 ≤ᵐ[μ] L)
    (measured : Measurable center) {w lo hi : ℝ} (hw : 0 < w) (ordered : lo ≤ hi) :
    ((μ.withDensity (fun z => ENNReal.ofReal (L z))).prod (noise w))
        {p | lo ≤ center p.1 + p.2 ∧ center p.1 + p.2 ≤ hi} =
      ENNReal.ofReal (∫ z, probability w lo hi (center z) * L z ∂μ) := by
  let p := fun z => probability w lo hi (center z)
  have hm : Measurable p := (probability_continuous hw lo hi).measurable.comp measured
  have unit (z : Ω) : 0 ≤ p z ∧ p z ≤ 1 := probability_mem_unit hw ordered (center z)
  have weighted : Integrable (fun z => p z * L z) μ := by
    apply integrable.mono (hm.aestronglyMeasurable.mul integrable.aestronglyMeasurable)
    filter_upwards [] with z
    calc
      ‖p z * L z‖ = p z * ‖L z‖ := by rw [norm_mul,Real.norm_eq_abs (p z),abs_of_nonneg (unit z).1]
      _ ≤ 1 * ‖L z‖ := mul_le_mul_of_nonneg_right (unit z).2 (norm_nonneg _)
      _ = ‖L z‖ := one_mul _
  have hn : 0 ≤ᵐ[μ] (fun z => p z * L z) := nonnegative.mono fun z hz => mul_nonneg (unit z).1 hz
  rw [independent_reading_event _ center measured hw ordered]
  change (∫⁻ z, ENNReal.ofReal (p z) ∂μ.withDensity (fun z => ENNReal.ofReal (L z))) =
    ENNReal.ofReal (∫ z, p z * L z ∂μ)
  rw [lintegral_withDensity_eq_lintegral_mul₀ integrable.aemeasurable.ennreal_ofReal hm.ennreal_ofReal.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal weighted hn]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (L z) * ENNReal.ofReal (p z) = ENNReal.ofReal (p z * L z)
  rw [ENNReal.ofReal_mul (unit z).1,mul_comm]

private theorem density_order {w a b : ℝ} (distance : |a| ≤ |b|) : density w b ≤ density w a :=
  div_le_div_of_nonneg_right (max_le_max_left 0 (sub_le_sub_left distance w)) (sq_nonneg _)

theorem shape {w lo hi : ℝ} (hw : 0 < w) (ordered : lo ≤ hi) :
    MonotoneOn (probability w lo hi) (Iic ((lo+hi)/2)) ∧
    AntitoneOn (probability w lo hi) (Ici ((lo+hi)/2)) := by
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _) (probability_continuous hw lo hi).continuousOn
      (fun x _ => (probability_derivative w lo hi x).hasDerivWithinAt)
    intro x hx
    have left : x ∈ Iic ((lo+hi)/2) := interior_subset hx
    apply sub_nonneg.mpr
    apply density_order
    apply sq_le_sq.mp
    nlinarith only [mul_nonneg (sub_nonneg.mpr ordered) (show 0 ≤ lo+hi-2*x by linarith [mem_Iic.mp left])]
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (probability_continuous hw lo hi).continuousOn
      (fun x _ => (probability_derivative w lo hi x).hasDerivWithinAt)
    intro x hx
    have right : x ∈ Ici ((lo+hi)/2) := interior_subset hx
    apply sub_nonpos.mpr
    apply density_order
    apply sq_le_sq.mp
    nlinarith only [mul_nonneg (sub_nonneg.mpr ordered) (show 0 ≤ 2*x-lo-hi by linarith [mem_Ici.mp right])]

theorem extrema {f : ℝ → ℝ} {a b y m : ℝ} (left : MonotoneOn f (Iic m))
    (right : AntitoneOn f (Ici m)) (hy : a ≤ y ∧ y ≤ b) :
    min (f a) (f b) ≤ f y ∧ f y ≤ f (max a (min b m)) := by
  by_cases ym : y ≤ m
  · refine ⟨(min_le_left _ _).trans (left (hy.1.trans ym) ym hy.1),?_⟩
    by_cases bm : b ≤ m
    · rw [min_eq_left bm,max_eq_right (hy.1.trans hy.2)]
      exact left ym bm hy.2
    · rw [min_eq_right (le_of_not_ge bm),max_eq_right (hy.1.trans ym)]
      exact left ym (mem_Iic.mpr le_rfl) ym
  · have my := le_of_not_ge ym
    refine ⟨(min_le_right _ _).trans (right my (my.trans hy.2) hy.2),?_⟩
    rw [min_eq_right (my.trans hy.2)]
    by_cases ma : m ≤ a
    · rw [max_eq_left ma]
      exact right ma my hy.1
    · rw [max_eq_right (le_of_not_ge ma)]
      exact right (mem_Ici.mpr le_rfl) my my

theorem bounds_sound {w lo hi a b : ℚ} (hw : 0 < w) (hband : lo ≤ hi) {y : ℝ}
    (hy : (a : ℝ) ≤ y ∧ y ≤ (b : ℝ)) :
    ((bounds w lo hi a b).1 : ℝ) ≤ probability w lo hi y ∧
      probability w lo hi y ≤ ((bounds w lo hi a b).2 : ℝ) := by
  have h := shape (w := (w : ℝ)) (lo := (lo : ℝ)) (hi := (hi : ℝ))
    (by exact_mod_cast hw) (by exact_mod_cast hband)
  simpa [bounds,Rat.cast_min,Rat.cast_max,probabilityQ_cast hw] using extrema h.1 h.2 hy

#print axioms kernel_integral
#print axioms probability_integral
#print axioms noise_probability
#print axioms noise_reading_probability
#print axioms independent_reading_event
#print axioms weighted_independent_reading_event
#print axioms probability_mem_unit
#print axioms probability_continuous
#print axioms bounds_sound
end
end SciCert.UQ.TriangularReadingPrediction
