import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Closed-interval compatibility for an affine response and a bounded measurement.
All readings refer to the same quantity, physical datum and observational support. -/
namespace SciCert.Statistics.AffineMeasurementOverlap

open scoped BigOperators

private theorem common_reading (lo hi shift sourceScale sourceOffset measured error
    measurementScale measurementOffset : ℝ) (ordered : lo ≤ hi)
    (sourcePositive : 0 < sourceScale) (measurementPositive : 0 < measurementScale)
    (errorNonnegative : 0 ≤ error) :
    (sourceScale * shift ≤
        measured * measurementScale + measurementOffset + error * measurementScale -
          (lo * sourceScale + sourceOffset) ∧
      -(sourceScale * shift) ≤ hi * sourceScale + sourceOffset -
        (measured * measurementScale + measurementOffset - error * measurementScale)) ↔
    ∃ reading : ℝ,
      (lo + shift) * sourceScale + sourceOffset ≤ reading ∧
      reading ≤ (hi + shift) * sourceScale + sourceOffset ∧
      (measured - error) * measurementScale + measurementOffset ≤ reading ∧
      reading ≤ (measured + error) * measurementScale + measurementOffset := by
  have intervalOrder := mul_le_mul_of_nonneg_right ordered sourcePositive.le
  have errorOrder := mul_nonneg errorNonnegative measurementPositive.le
  constructor
  · rintro ⟨upper, lower⟩
    refine ⟨max ((lo + shift) * sourceScale + sourceOffset)
              ((measured - error) * measurementScale + measurementOffset),
            le_max_left _ _, max_le ?_ ?_, le_max_right _ _, max_le ?_ ?_⟩ <;> linarith
  · rintro ⟨reading, predLo, predHi, obsLo, obsHi⟩
    constructor <;> linarith

/-- Two rows with opposite scaled sensitivities characterize the existence of
one physical reading compatible with both the prediction and the observation.
The same nuisance vector enters every term of the predicted response. -/
theorem channel_rows_iff_common_reading {d : Nat} (sensitivity z : Fin d → ℝ)
    (lo hi sourceScale sourceOffset measured error measurementScale measurementOffset : ℝ)
    (ordered : lo ≤ hi) (sourcePositive : 0 < sourceScale)
    (measurementPositive : 0 < measurementScale) (errorNonnegative : 0 ≤ error) :
    ((∑ j, (sourceScale * sensitivity j) * z j) ≤
        measured * measurementScale + measurementOffset + error * measurementScale -
          (lo * sourceScale + sourceOffset) ∧
     (∑ j, -(sourceScale * sensitivity j) * z j) ≤ hi * sourceScale + sourceOffset -
        (measured * measurementScale + measurementOffset - error * measurementScale)) ↔
    ∃ reading : ℝ,
      (lo + ∑ j, sensitivity j * z j) * sourceScale + sourceOffset ≤ reading ∧
      reading ≤ (hi + ∑ j, sensitivity j * z j) * sourceScale + sourceOffset ∧
      (measured - error) * measurementScale + measurementOffset ≤ reading ∧
      reading ≤ (measured + error) * measurementScale + measurementOffset := by
  have scaled : (∑ j, (sourceScale * sensitivity j) * z j) =
      sourceScale * ∑ j, sensitivity j * z j := by simp only [Finset.mul_sum, mul_assoc]
  simp only [neg_mul, Finset.sum_neg_distrib, scaled]
  exact common_reading lo hi _ sourceScale sourceOffset measured error measurementScale
    measurementOffset ordered sourcePositive measurementPositive errorNonnegative

#print axioms channel_rows_iff_common_reading
end SciCert.Statistics.AffineMeasurementOverlap
