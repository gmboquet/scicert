import SciCert.UQ.TriangularReadingPrediction
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! A single standardized triangular draw supplies errors to every registered
instrument. Scaling the draw gives the complete original marginal measure at
each width, even when every channel depends on the same draw. -/
namespace SciCert.UQ.SharedTriangularReadingLaw

open Set MeasureTheory TriangularReadingPrediction

noncomputable section

theorem cdf_scaled {w : ℝ} (hw : 0 < w) (t : ℝ) :
    cdf 1 (t / w) = cdf w t := by
  rw [cdf_formula zero_lt_one (t / w), cdf_formula hw t]
  have left : t / w ≤ -(1 : ℝ) ↔ t ≤ -w := by rw [div_le_iff₀ hw, neg_one_mul]
  have middle : t / w ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hw, zero_mul]
  have right : t / w ≤ 1 ↔ t ≤ w := by rw [div_le_iff₀ hw, one_mul]
  simp only [left, middle, right]
  split_ifs <;> field_simp [hw.ne'] <;> ring

private theorem noise_Ioc {w a b : ℝ} (hw : 0 < w) (ordered : a ≤ b) :
    noise w (Ioc a b) = ENNReal.ofReal (cdf w b - cdf w a) := by
  letI : NoAtoms (noise w) := by unfold noise; infer_instance
  calc
    noise w (Ioc a b) = noise w (Icc a b) := measure_congr Ioc_ae_eq_Icc
    _ = _ := by
      simpa only [Icc, zero_add, probability, sub_zero] using noise_reading_probability hw ordered 0

/-- Every measurable event in the scaled noise has its probability under the
registered triangular instrument law. -/
theorem scaled_noise {w : ℝ} (hw : 0 < w) :
    Measure.map (fun u : ℝ => w * u) (noise 1) = noise w := by
  letI : IsProbabilityMeasure (noise w) := noise_probability hw
  symm
  apply Measure.ext_of_Ioc
  intro a b hab
  have preimage : (fun u : ℝ => w * u) ⁻¹' Ioc a b = Ioc (a / w) (b / w) := by
    ext u
    simp only [mem_preimage, mem_Ioc, div_lt_iff₀ hw, le_div_iff₀ hw, mul_comm u w]
  have scale : Measurable (fun u : ℝ => w * u) := measurable_const.mul measurable_id
  rw [Measure.map_apply scale measurableSet_Ioc, preimage,
    noise_Ioc hw hab.le, noise_Ioc zero_lt_one (div_le_div_of_nonneg_right hab.le hw.le),
    cdf_scaled hw b, cdf_scaled hw a]

/-- A channel observes its physical center plus its own width times the common draw. -/
theorem reading_probability {w lo hi : ℝ} (hw : 0 < w) (ordered : lo ≤ hi) (center : ℝ) :
    noise 1 {u | lo ≤ center + w * u ∧ center + w * u ≤ hi} =
      ENNReal.ofReal (probability w lo hi center) := by
  have meas : MeasurableSet {e : ℝ | lo ≤ center + e ∧ center + e ≤ hi} :=
    measurableSet_Icc.preimage (measurable_const.add measurable_id)
  have h := noise_reading_probability hw ordered center
  have scale : Measurable (fun u : ℝ => w * u) := measurable_const.mul measurable_id
  rw [← scaled_noise hw, Measure.map_apply scale meas] at h
  exact h

/-- The entire vector of future readings is jointly measurable in the original
shared history and the one standardized noise coordinate. -/
theorem readings_measurable {Z ι : Type*} [MeasurableSpace Z] (width : ι → ℝ)
    (centers : ι → Z → ℝ) (meas : ∀ i, Measurable (centers i)) :
    Measurable (fun p : Z × ℝ => fun i => centers i p.1 + width i * p.2) := by
  exact measurable_pi_lambda _ fun i =>
    ((meas i).comp measurable_fst).add (measurable_const.mul measurable_snd)

#print axioms scaled_noise
#print axioms reading_probability
#print axioms readings_measurable

end
end SciCert.UQ.SharedTriangularReadingLaw
