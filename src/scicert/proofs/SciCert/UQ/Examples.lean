import SciCert.UQ.Transport

/-! Concrete native counterparts of the strict host fixtures. -/

open MeasureTheory

namespace SciCert.UQ

/-- The concrete exact posterior has normalizer two and is a probability law. -/
theorem posterior_example_normalizes {Θ : Type*} [MeasurableSpace Θ]
    {prior : Measure Θ} {likelihood : Θ → ℝ}
    (integrable : Integrable likelihood prior)
    (nonnegative : 0 ≤ᵐ[prior] likelihood)
    (normalizer : ∫ θ, likelihood θ ∂prior = 2) :
    IsProbabilityMeasure (normalizedPosterior prior likelihood 2) :=
  normalizedPosterior_isProbability integrable nonnegative normalizer (by norm_num)

/-- The same exact/approximate normalizers and moments as the host fixture.
The additional numerical channel is zero; approximation error is 1/100. -/
theorem posterior_example_transport {Θ : Type*} [MeasurableSpace Θ]
    {prior : Measure Θ} {exactLikelihood approximateLikelihood test : Θ → ℝ}
    (exact_measurable : AEMeasurable exactLikelihood prior)
    (approximate_measurable : AEMeasurable approximateLikelihood prior)
    (exact_nonnegative : 0 ≤ᵐ[prior] exactLikelihood)
    (approximate_nonnegative : 0 ≤ᵐ[prior] approximateLikelihood)
    (exact_normalizer : ∫ θ, exactLikelihood θ ∂prior = 2)
    (approximate_normalizer : ∫ θ, approximateLikelihood θ ∂prior = 19 / 10)
    (exact_moment : ∫ θ, test θ * exactLikelihood θ ∂prior = 4)
    (approximate_moment : ∫ θ, test θ * approximateLikelihood θ ∂prior = 39 / 10)
    (computed : ℝ)
    (computed_gap :
      |(∫ θ, test θ ∂normalizedPosterior prior approximateLikelihood (19 / 10)) -
        computed| ≤ 1 / 100) :
    |(∫ θ, test θ ∂normalizedPosterior prior exactLikelihood 2) - computed| ≤
      619 / 1900 := by
  have bound := posterior_expectation_transport_with_errors
    (exactZ := 2) (approximateZ := 19 / 10) (normalizerLower := 19 / 10)
    (likelihoodError := 1 / 10) (testBound := 3)
    exact_measurable approximate_measurable exact_nonnegative approximate_nonnegative
    exact_normalizer approximate_normalizer
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by rw [exact_moment, approximate_moment]; norm_num)
    (by rw [approximate_moment]; norm_num)
    computed (1 / 100) 0 (by simpa using computed_gap)
  norm_num at bound ⊢
  exact bound

/-- A two-affine-output enclosure expanded by the checked radius 1/10. -/
theorem forward_example
    (law : Measure (Set.Icc (-1 : ℝ) 1)) [IsProbabilityMeasure law] :
    Measure.map (fun point => 2 * point.1 + 1) law
      (Set.Icc (-11 / 10) (31 / 10)) = 1 := by
  have bound := forward_affine_pushforward_enclosure
    (lower := -1) (upper := 1) (slope := 2) (intercept := 1)
    law (-1) 3 (1 / 10) (by norm_num) (by norm_num)
  norm_num at bound ⊢
  exact bound

/-- The dual `1-x` majorizes `x^2-x` everywhere on `[-1,1]`, not just at the
primal point.  Every probability law with mean zero therefore has objective at
most one; integrability remains an explicit premise. -/
theorem robust_example
    (law : Measure (Set.Icc (-1 : ℝ) 1)) [IsProbabilityMeasure law]
    (objective_integrable : Integrable (fun point => point.1 ^ 2 - point.1) law)
    (moment_integrable : Integrable (fun point => point.1) law)
    (moment_fixed : ∫ point, point.1 ∂law = 0) :
    (∫ point, (point.1 ^ 2 - point.1) ∂law) ≤ 1 := by
  have bound := global_affine_dual_upper law
    (fun point => point.1 ^ 2 - point.1) (fun point => point.1) 0 1 (-1)
    objective_integrable moment_integrable moment_fixed (by
      intro point
      have lower := point.property.1
      have upper := point.property.2
      nlinarith [sq_nonneg point.1])
  norm_num at bound ⊢
  exact bound

#print axioms posterior_example_normalizes
#print axioms posterior_example_transport
#print axioms forward_example
#print axioms robust_example

end SciCert.UQ
