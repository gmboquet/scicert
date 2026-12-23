import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace SciCert.Analysis

/-- A checked stability inequality turns a residual into a solution error.
    Existence is supplied explicitly; this theorem does not invent a solution. -/
theorem residual_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (u v b : E) (s r : ℝ)
    (hs : 0 < s) (stable : ∀ z, s * ‖z‖ ≤ ‖A z‖)
    (solution : A u = b) (residual : ‖b - A v‖ ≤ r) : ‖u - v‖ ≤ r / s := by
  apply (le_div_iff₀ hs).2
  have h := (stable (u - v)).trans (show ‖A (u - v)‖ ≤ r by
    simpa only [map_sub, solution] using residual)
  simpa only [mul_comm] using h

/-- Interval transport keeps physical discrepancy as an explicit premise. -/
theorem discrepancy_transport (physical model lower upper discrepancy : ℝ)
    (adequacy : |physical - model| ≤ discrepancy)
    (enclosure : lower ≤ model ∧ model ≤ upper) :
    lower - discrepancy ≤ physical ∧ physical ≤ upper + discrepancy := by
  obtain ⟨left,right⟩ := abs_le.mp adequacy
  constructor <;> linarith [enclosure.1,enclosure.2]

/-- Exact finite numerical enclosures survive averaging. -/
theorem mean_enclosure {ι : Type*} [Fintype ι] (lower value upper : ι → ℝ)
    (n : ℝ) (hn : 0 ≤ n) (pointwise : ∀ i, lower i ≤ value i ∧ value i ≤ upper i) :
    (∑ i, lower i) / n ≤ (∑ i, value i) / n ∧
    (∑ i, value i) / n ≤ (∑ i, upper i) / n := by
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (pointwise i).1) hn
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ (pointwise i).2) hn

/-- The truncated exponential witness is a lower bound, not a floating estimate. -/
theorem taylor_exp_lower (z lower : ℝ) (degree : ℕ) (hz : 0 ≤ z)
    (witness : lower ≤ ∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℝ)) :
    lower ≤ Real.exp z := witness.trans (Real.sum_le_exp_of_nonneg hz (degree + 1))

/-- A two-sided tail from one sub-Gaussian certificate; no independence is used. -/
theorem absolute_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (c : ℝ≥0)
    (subgaussian : HasSubgaussianMGF X c μ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * c)) := by
  have inclusion : {ω | ε ≤ |X ω|} ⊆ {ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω} := by
    intro ω h
    change ε ≤ |X ω| at h
    rcases le_abs.mp h with h | h
    · exact Or.inl h
    · exact Or.inr h
  have positive := subgaussian.measure_ge_le hε
  have negative := subgaussian.neg.measure_ge_le hε
  calc
    _ ≤ μ.real ({ω | ε ≤ X ω} ∪ {ω | ε ≤ -X ω}) := measureReal_mono inclusion
    _ ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} := measureReal_union_le _ _
    _ ≤ _ := by
      have negative' : μ.real {ω | ε ≤ -X ω} ≤ Real.exp (-ε ^ 2 / (2 * c)) := by
        simpa only [Pi.neg_apply] using negative
      linarith


/-- Independence is an explicit premise for summing sub-Gaussian variables. -/
theorem independent_sum_absolute_tail {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (c : ι → ℝ≥0) (independent : iIndepFun X μ)
    (subgaussian : ∀ i, HasSubgaussianMGF (X i) (c i) μ)
    (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i, X i ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (∑ i, c i : ℝ≥0))) := by
  apply absolute_tail μ (fun ω ↦ ∑ i, X i ω) (∑ i, c i) _ ε hε
  exact HasSubgaussianMGF.sum_of_iIndepFun independent (fun i _ ↦ subgaussian i)

/-- Pointwise certified lower/upper numerics can replace exact sample statistics
    in a coverage procedure without changing its failure event bound. -/
theorem numerical_statistical_composition {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y lower upper : Ω → ℝ)
    (target radius δ : ℝ)
    (enclosure : ∀ ω, lower ω ≤ Y ω ∧ Y ω ≤ upper ω)
    (tail : μ.real {ω | radius < |Y ω - target|} ≤ δ) :
    μ.real {ω | ¬ (lower ω - radius ≤ target ∧ target ≤ upper ω + radius)} ≤ δ := by
  apply le_trans (measureReal_mono (show
    {ω | ¬ (lower ω - radius ≤ target ∧ target ≤ upper ω + radius)} ⊆
    {ω | radius < |Y ω - target|} from ?_)) tail
  intro ω h
  by_contra contrary
  have bound : |Y ω - target| ≤ radius := le_of_not_gt contrary
  obtain ⟨left,right⟩ := abs_le.mp bound
  apply h
  constructor <;> linarith [(enclosure ω).1,(enclosure ω).2]

/-- False acceptance is an unconditional event bound. -/
theorem false_acceptance_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lower upper : Ω → ℝ)
    (target threshold δ : ℝ)
    (coverage : μ.real {ω | ¬ (lower ω ≤ target ∧ target ≤ upper ω)} ≤ δ) :
    μ.real {ω | upper ω ≤ threshold ∧ threshold < target} ≤ δ := by
  apply le_trans (measureReal_mono (show
    {ω | upper ω ≤ threshold ∧ threshold < target} ⊆
    {ω | ¬ (lower ω ≤ target ∧ target ≤ upper ω)} from ?_)) coverage
  intro ω h inside
  linarith [h.1,h.2,inside.2]

end SciCert.Analysis
