import SciCert.EventBounds

/-! A shared, non-enumerative risk calculus. Every premise is indexed by the
same measure. Dependence between events is unrestricted. -/
namespace SciCert.Statistics.Risk
open MeasureTheory ProbabilityTheory
open scoped BigOperators

structure Bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (event : Set Ω) (risk : ℝ) : Prop where
  bound : μ.real event ≤ risk

theorem union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : Set Ω} {p q : ℝ} (first : Bound μ a p) (second : Bound μ b q) :
    Bound μ (a ∪ b) (min 1 (p+q)) := by
  refine ⟨le_min (measureReal_le_one) ?_⟩
  exact (measureReal_union_le a b).trans (add_le_add first.bound second.bound)

theorem finite_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ι → Set Ω) (risk : ι → ℝ)
    (proof : ∀ i, Bound μ (bad i) (risk i)) :
    Bound μ (⋃ i, bad i) (min 1 (∑ i, risk i)) :=
  ⟨SciCert.EventBounds.finite_union μ bad risk (fun i => (proof i).bound)⟩

theorem idempotent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {a : Set Ω} {p : ℝ} (proof : Bound μ a p) : Bound μ (a ∪ a) p := by
  simpa only [Set.union_self] using proof

theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (source destination inputBad executionBad : Set Ω) (p q r : ℝ)
    (base : Bound μ source p) (inputs : Bound μ inputBad q) (execution : Bound μ executionBad r)
    (inclusion : destination ⊆ source ∪ inputBad ∪ executionBad) :
    Bound μ destination (min 1 (p+q+r)) := by
  refine ⟨le_min measureReal_le_one ?_⟩
  calc
    μ.real destination ≤ μ.real (source ∪ inputBad ∪ executionBad) := measureReal_mono inclusion
    _ ≤ μ.real (source ∪ inputBad)+μ.real executionBad := measureReal_union_le _ _
    _ ≤ (μ.real source+μ.real inputBad)+μ.real executionBad := by
      gcongr
      exact measureReal_union_le _ _
    _ ≤ p+q+r := add_le_add (add_le_add base.bound inputs.bound) execution.bound

/-- Selecting one of a finite family of simultaneously covered procedures
cannot increase the probability of failure beyond the same union budget. This
does not justify selection outside that proved family. -/
theorem selected {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bad : ι → Set Ω) (risk : ι → ℝ)
    (proof : ∀ i, Bound μ (bad i) (risk i)) (choose : Ω → ι) :
    Bound μ {ω | ω ∈ bad (choose ω)} (min 1 (∑ i, risk i)) := by
  refine ⟨(measureReal_mono ?_).trans (finite_union μ bad risk proof).bound⟩
  intro ω h
  exact Set.mem_iUnion.mpr ⟨choose ω,h⟩

#print axioms union
#print axioms finite_union
#print axioms idempotent
#print axioms transfer
#print axioms selected
end SciCert.Statistics.Risk
