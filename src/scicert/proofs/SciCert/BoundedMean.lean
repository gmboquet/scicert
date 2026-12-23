import SciCert.Analysis

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace SciCert.Analysis

/-- Two-sided Hoeffding about the mean of the individual expectations of
a fixed independent bounded sample. The individual expectations may differ. -/
theorem bounded_component_mean_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (a b radius : ℝ) (means : Fin n → ℝ)
    (hab : a < b) (hradius : 0 ≤ radius)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = means i) :
    μ.real {ω | radius < |(∑ i, X i ω) / (n : ℝ) - (∑ i, means i) / (n : ℝ)|} ≤
      2 * Real.exp (-2 * n * radius ^ 2 / (b - a) ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - means i
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have subgaussian : ∀ i, HasSubgaussianMGF (Y i) c μ := by
    intro i
    simpa only [expectation i] using hasSubgaussianMGF_of_mem_Icc (measurable i) (bounded i)
  have centered_independent : iIndepFun Y μ := by
    exact independent.comp (fun i x ↦ x - means i) (fun i ↦ measurable_id.sub_const (means i))
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have raw := independent_sum_absolute_tail μ Y (fun _ ↦ c) centered_independent subgaussian
    ((n : ℝ) * radius) (mul_nonneg hnreal.le hradius)
  have inclusion : {ω | radius < |(∑ i, X i ω) / (n : ℝ) - (∑ i, means i) / (n : ℝ)|} ⊆
      {ω | (n : ℝ) * radius ≤ |∑ i, Y i ω|} := by
    intro ω h
    change radius < |(∑ i, X i ω) / (n : ℝ) - (∑ i, means i) / (n : ℝ)| at h
    have identity : (∑ i, Y i ω) = (n : ℝ) * ((∑ i, X i ω) / (n : ℝ) - (∑ i, means i) / (n : ℝ)) := by
      simp only [Y, Finset.sum_sub_distrib]
      field_simp [ne_of_gt hnreal] <;> ring
    change (n : ℝ) * radius ≤ |∑ i, Y i ω|
    rw [identity,abs_mul,abs_of_pos hnreal]
    exact mul_le_mul_of_nonneg_left h.le hnreal.le
  have coefficient : ((∑ _ : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * ((b - a) ^ 2 / 4) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, c, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
    ring
  have exponent : -((n : ℝ) * radius) ^ 2 / (2 * ((∑ _ : Fin n, c : ℝ≥0) : ℝ)) =
      -2 * n * radius ^ 2 / (b - a) ^ 2 := by
    rw [coefficient]
    field_simp
    ring
  exact (measureReal_mono inclusion).trans (by simpa only [exponent] using raw)


/-- Two-sided Hoeffding for a fixed independent bounded sample. All probabilistic
    premises are visible; this does not establish that a recorded study is iid. -/
theorem bounded_mean_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (a b mean radius : ℝ)
    (hab : a < b) (hradius : 0 ≤ radius)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = mean) :
    μ.real {ω | radius < |(∑ i, X i ω) / (n : ℝ) - mean|} ≤
      2 * Real.exp (-2 * n * radius ^ 2 / (b - a) ^ 2) := by
  have h := bounded_component_mean_tail μ n hn X a b radius (fun _ ↦ mean) hab hradius
    independent measurable bounded expectation
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have average : (∑ _ : Fin n, mean) / (n : ℝ) = mean := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnreal]
  simpa only [average] using h


/-- Turn an exact positive exponential lower witness into the requested tail risk. -/
theorem exponential_tail_from_lower (z δ : ℝ) (hδ : 0 < δ)
    (lower : 2 / δ ≤ Real.exp z) : 2 * Real.exp (-z) ≤ δ := by
  have product : 2 ≤ δ * Real.exp z := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp lower
  have bound : 2 / Real.exp z ≤ δ := (div_le_iff₀ (Real.exp_pos z)).mpr product
  simpa only [Real.exp_neg,div_eq_mul_inv] using bound

/-- Coverage for the equal-weight mean of heterogeneous expectations.
The reported intervals may depend on the whole execution and may keep
the full declared support when an outcome is missing. -/
theorem certified_enclosed_component_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X lower upper : Fin n → Ω → ℝ) (a b radius δ : ℝ) (means : Fin n → ℝ)
    (hab : a < b) (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = means i)
    (enclosure : ∀ i ω, lower i ω ≤ X i ω ∧ X i ω ≤ upper i ω)
    (witness : 2 / δ ≤ Real.exp (2 * n * radius ^ 2 / (b-a)^2)) :
    μ.real {ω | ¬ ((∑ i, lower i ω) / (n : ℝ) - radius ≤ (∑ i, means i) / (n : ℝ) ∧
      (∑ i, means i) / (n : ℝ) ≤ (∑ i, upper i ω) / (n : ℝ) + radius)} ≤ δ := by
  have hnreal : (0 : ℝ) ≤ n := by positivity
  apply numerical_statistical_composition μ
    (fun ω ↦ (∑ i, X i ω) / (n : ℝ))
    (fun ω ↦ (∑ i, lower i ω) / (n : ℝ))
    (fun ω ↦ (∑ i, upper i ω) / (n : ℝ)) ((∑ i, means i) / (n : ℝ)) radius δ
    (fun ω ↦ mean_enclosure (fun i ↦ lower i ω) (fun i ↦ X i ω)
      (fun i ↦ upper i ω) n hnreal (fun i ↦ enclosure i ω))
  have concentration := bounded_component_mean_tail μ n hn X a b radius means hab hradius
    independent measurable bounded expectation
  have risk := exponential_tail_from_lower (2 * n * radius ^ 2 / (b-a)^2) δ hδ witness
  apply concentration.trans
  simpa only [neg_mul, neg_div] using risk

/-- Complete fixed-N numerical/statistical composition. Per-draw bounds may depend
    on the whole execution trace, provided they enclose every retained observation.
    This accommodates retries and full-support solver-failure fallbacks. -/
theorem certified_enclosed_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X lower upper : Fin n → Ω → ℝ) (a b mean radius δ : ℝ)
    (hab : a < b) (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = mean)
    (enclosure : ∀ i ω, lower i ω ≤ X i ω ∧ X i ω ≤ upper i ω)
    (witness : 2 / δ ≤ Real.exp (2 * n * radius ^ 2 / (b-a)^2)) :
    μ.real {ω | ¬ ((∑ i, lower i ω) / (n : ℝ) - radius ≤ mean ∧
      mean ≤ (∑ i, upper i ω) / (n : ℝ) + radius)} ≤ δ := by
  have h := certified_enclosed_component_mean μ n hn X lower upper a b radius δ (fun _ ↦ mean)
    hab hradius hδ independent measurable bounded expectation enclosure witness
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have average : (∑ _ : Fin n, mean) / (n : ℝ) = mean := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hnreal]
  simpa only [average] using h


/-- When all block losses are exactly resolved, a true mean at least two
sampling radii below the decision limit gives a positive decision except on
an event of risk at most `δ`. This exposes the planning assumption used by
the fixed-component power calculation. -/
theorem component_upper_decision_failure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (a b radius δ limit : ℝ) (means : Fin n → ℝ)
    (hab : a < b) (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = means i)
    (gap : (∑ i, means i) / (n : ℝ) + 2 * radius ≤ limit)
    (witness : 2 / δ ≤ Real.exp (2 * n * radius ^ 2 / (b - a) ^ 2)) :
    μ.real {ω | limit < (∑ i, X i ω) / (n : ℝ) + radius} ≤ δ := by
  let empirical : Ω → ℝ := fun ω ↦ (∑ i, X i ω) / (n : ℝ)
  let target : ℝ := (∑ i, means i) / (n : ℝ)
  have included : {ω | limit < empirical ω + radius} ⊆
      {ω | radius < |empirical ω - target|} := by
    intro ω denied
    change limit < empirical ω + radius at denied
    change target + 2 * radius ≤ limit at gap
    change radius < |empirical ω - target|
    have difference : radius < empirical ω - target := by linarith
    exact difference.trans_le (le_abs_self _)
  have concentration := bounded_component_mean_tail μ n hn X a b radius means hab hradius
    independent measurable bounded expectation
  have risk := exponential_tail_from_lower (2 * n * radius ^ 2 / (b - a) ^ 2) δ hδ witness
  have witnessed : μ.real {ω | radius < |empirical ω - target|} ≤ δ :=
    concentration.trans (by simpa only [neg_mul, neg_div] using risk)
  exact (measureReal_mono included).trans witnessed

end SciCert.Analysis
