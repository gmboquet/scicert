import SciCert.TotalProcedure

open MeasureTheory ProbabilityTheory

namespace SciCert.PhysicalDecision

/-- Transport repeated-sampling coverage through an explicit physical discrepancy
    premise. No empirical validation record is a proof of this premise. -/
theorem transport {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lower upper : Ω → ℝ) (model physical d δ : ℝ)
    (adequacy : |physical-model| ≤ d)
    (coverage : μ.real {ω | ¬ (lower ω ≤ model ∧ model ≤ upper ω)} ≤ δ) :
    μ.real {ω | ¬ (lower ω-d ≤ physical ∧ physical ≤ upper ω+d)} ≤ δ := by
  apply le_trans (measureReal_mono (show
    {ω | ¬ (lower ω-d ≤ physical ∧ physical ≤ upper ω+d)} ⊆
    {ω | ¬ (lower ω ≤ model ∧ model ≤ upper ω)} from ?_)) coverage
  intro ω failed covered
  exact failed (SciCert.Analysis.discrepancy_transport physical model (lower ω) (upper ω) d
    adequacy covered)

end SciCert.PhysicalDecision
