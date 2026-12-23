import SciCert.Analysis

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SciCert.EventBounds

/-- Joint failure on one probability space. Dependence is unrestricted; a product
    formula would require additional hypotheses and is deliberately absent. -/
theorem finite_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ι → Set Ω) (δ : ι → ℝ)
    (bound : ∀ i, μ.real (bad i) ≤ δ i) :
    μ.real (⋃ i, bad i) ≤ min 1 (∑ i, δ i) := by
  apply le_min
  · have total := measureReal_mono (μ := μ) (Set.subset_univ (⋃ i, bad i))
    simpa only [measureReal_univ_eq_one] using total
  · exact (measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun i _ ↦ bound i))

/-- Success inclusion reverses failure inclusion. It transports the source's
    failure upper bound to the larger success event, never the other way round. -/
theorem success_inclusion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (source destination : Set Ω) (δ : ℝ)
    (inclusion : source ⊆ destination) (bound : μ.real sourceᶜ ≤ δ) :
    μ.real destinationᶜ ≤ δ := by
  exact (measureReal_mono (Set.compl_subset_compl.mpr inclusion)).trans bound

#print axioms finite_union
#print axioms success_inclusion
end SciCert.EventBounds
