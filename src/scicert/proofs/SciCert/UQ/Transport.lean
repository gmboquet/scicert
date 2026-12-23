import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Tactic

/-! Non-finite forward, posterior and robust-UQ transport.

The structures near the end retain the original development interface.  The
strict /v2 host profiles correspond to the general measure-theoretic results
below, not to finite tables, sampler diagnostics or local optimization.
-/

open MeasureTheory
open scoped ENNReal

namespace SciCert.UQ

/-- A likelihood normalized against an arbitrary prior measure. -/
noncomputable def normalizedPosterior {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (likelihood : Θ → ℝ) (normalizer : ℝ) : Measure Θ :=
  prior.withDensity fun θ => ENNReal.ofReal (likelihood θ / normalizer)

/-- Positive normalization makes the likelihood-weighted law a probability
measure on the same measurable parameter space, with no finite enumeration. -/
theorem normalizedPosterior_isProbability {Θ : Type*} [MeasurableSpace Θ]
    {prior : Measure Θ} {likelihood : Θ → ℝ} {normalizer : ℝ}
    (integrable : Integrable likelihood prior)
    (nonnegative : 0 ≤ᵐ[prior] likelihood)
    (normalizer_eq : ∫ θ, likelihood θ ∂prior = normalizer)
    (positive : 0 < normalizer) :
    IsProbabilityMeasure (normalizedPosterior prior likelihood normalizer) := by
  constructor
  simp_rw [normalizedPosterior, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ENNReal.ofReal_div_of_pos positive, div_eq_mul_inv]
  rw [lintegral_mul_const'' _ integrable.1.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal integrable nonnegative,
    normalizer_eq, ENNReal.mul_inv_cancel]
  · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact positive
  · simp

/-- The posterior cannot assign mass to a prior-null set. -/
theorem normalizedPosterior_absolutelyContinuous {Θ : Type*} [MeasurableSpace Θ]
    (prior : Measure Θ) (likelihood : Θ → ℝ) (normalizer : ℝ) :
    normalizedPosterior prior likelihood normalizer ≪ prior :=
  withDensity_absolutelyContinuous prior _

/-- Expectation under the normalized law is the corresponding unnormalized
moment divided by the checked normalizer. -/
theorem integral_normalizedPosterior {Θ : Type*} [MeasurableSpace Θ]
    {prior : Measure Θ} {likelihood : Θ → ℝ} {normalizer : ℝ}
    (measurable : AEMeasurable likelihood prior)
    (nonnegative : 0 ≤ᵐ[prior] likelihood)
    (positive : 0 < normalizer) (test : Θ → ℝ) :
    (∫ θ, test θ ∂normalizedPosterior prior likelihood normalizer) =
      (∫ θ, test θ * likelihood θ ∂prior) / normalizer := by
  rw [normalizedPosterior, integral_withDensity_eq_integral_toReal_smul₀
    (measurable.div_const normalizer).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [nonnegative] with θ hθ
  simp [ENNReal.toReal_ofReal (div_nonneg hθ positive.le), smul_eq_mul]
  ring

/-- Algebraic form of normalized-moment transport.  The second term uses
`|B| ≤ testBound * approximateZ`; no bound on the likelihood itself is hidden. -/
theorem posterior_moment_gap {exactMoment approximateMoment exactZ approximateZ
    normalizerLower likelihoodError testBound : ℝ}
    (lower_positive : 0 < normalizerLower)
    (lower_exact : normalizerLower ≤ exactZ)
    (lower_approximate : normalizerLower ≤ approximateZ)
    (normalizer_gap : |exactZ - approximateZ| ≤ likelihoodError)
    (moment_gap : |exactMoment - approximateMoment| ≤ testBound * likelihoodError)
    (approximate_moment_bound : |approximateMoment| ≤ testBound * approximateZ) :
    |exactMoment / exactZ - approximateMoment / approximateZ| ≤
      2 * testBound * likelihoodError / normalizerLower := by
  have exact_positive : 0 < exactZ := lower_positive.trans_le lower_exact
  have approximate_positive : 0 < approximateZ := lower_positive.trans_le lower_approximate
  have radius_nonnegative : 0 ≤ testBound * likelihoodError :=
    (abs_nonneg (exactMoment - approximateMoment)).trans moment_gap
  have normalized_approximate_bound : |approximateMoment / approximateZ| ≤ testBound := by
    rw [abs_div, abs_of_pos approximate_positive]
    exact (div_le_iff₀ approximate_positive).2 (by
      simpa [mul_comm] using approximate_moment_bound)
  have testBound_nonnegative : 0 ≤ testBound :=
    (abs_nonneg (approximateMoment / approximateZ)).trans normalized_approximate_bound
  have likelihoodError_nonnegative : 0 ≤ likelihoodError :=
    (abs_nonneg (exactZ - approximateZ)).trans normalizer_gap
  have first : |exactMoment - approximateMoment| / exactZ ≤
      testBound * likelihoodError / exactZ :=
    div_le_div_of_nonneg_right moment_gap exact_positive.le
  have second : |approximateMoment / approximateZ| *
      |approximateZ - exactZ| / exactZ ≤ testBound * likelihoodError / exactZ := by
    have reversed_gap : |approximateZ - exactZ| ≤ likelihoodError := by
      rwa [abs_sub_comm]
    gcongr
  have identity : exactMoment / exactZ - approximateMoment / approximateZ =
      (exactMoment - approximateMoment) / exactZ +
        (approximateMoment / approximateZ) * (approximateZ - exactZ) / exactZ := by
    field_simp
    ring
  rw [identity]
  calc
    |(exactMoment - approximateMoment) / exactZ +
        (approximateMoment / approximateZ) * (approximateZ - exactZ) / exactZ| ≤
      |(exactMoment - approximateMoment) / exactZ| +
        |(approximateMoment / approximateZ) * (approximateZ - exactZ) / exactZ| :=
      abs_add_le _ _
    _ = |exactMoment - approximateMoment| / exactZ +
        |approximateMoment / approximateZ| * |approximateZ - exactZ| / exactZ := by
      simp only [abs_div, abs_mul, abs_of_pos exact_positive]
    _ ≤ testBound * likelihoodError / exactZ +
        testBound * likelihoodError / exactZ := add_le_add first second
    _ = 2 * testBound * likelihoodError / exactZ := by ring
    _ ≤ 2 * testBound * likelihoodError / normalizerLower :=
      div_le_div_of_nonneg_left (by nlinarith) lower_positive lower_exact

/-- Continuous-posterior transport with separate likelihood, approximation and
numerical channels.  This is the theorem checked by continuous-posterior/v2. -/
theorem posterior_expectation_transport_with_errors {Θ : Type*} [MeasurableSpace Θ]
    {prior : Measure Θ} {exactLikelihood approximateLikelihood test : Θ → ℝ}
    {exactZ approximateZ normalizerLower likelihoodError testBound : ℝ}
    (exact_measurable : AEMeasurable exactLikelihood prior)
    (approximate_measurable : AEMeasurable approximateLikelihood prior)
    (exact_nonnegative : 0 ≤ᵐ[prior] exactLikelihood)
    (approximate_nonnegative : 0 ≤ᵐ[prior] approximateLikelihood)
    (_exact_normalizer : ∫ θ, exactLikelihood θ ∂prior = exactZ)
    (_approximate_normalizer : ∫ θ, approximateLikelihood θ ∂prior = approximateZ)
    (exact_positive : 0 < exactZ) (approximate_positive : 0 < approximateZ)
    (lower_positive : 0 < normalizerLower)
    (lower_exact : normalizerLower ≤ exactZ)
    (lower_approximate : normalizerLower ≤ approximateZ)
    (normalizer_gap : |exactZ - approximateZ| ≤ likelihoodError)
    (moment_gap :
      |(∫ θ, test θ * exactLikelihood θ ∂prior) -
        (∫ θ, test θ * approximateLikelihood θ ∂prior)| ≤ testBound * likelihoodError)
    (approximate_moment_bound :
      |∫ θ, test θ * approximateLikelihood θ ∂prior| ≤ testBound * approximateZ)
    (computed : ℝ) (approximationError numericalError : ℝ)
    (computed_gap :
      |(∫ θ, test θ ∂normalizedPosterior prior approximateLikelihood approximateZ) -
        computed| ≤ approximationError + numericalError) :
    |(∫ θ, test θ ∂normalizedPosterior prior exactLikelihood exactZ) - computed| ≤
      2 * testBound * likelihoodError / normalizerLower +
        approximationError + numericalError := by
  have exact_formula := integral_normalizedPosterior exact_measurable
    exact_nonnegative exact_positive test
  have approximate_formula := integral_normalizedPosterior approximate_measurable
    approximate_nonnegative approximate_positive test
  rw [approximate_formula] at computed_gap
  rw [exact_formula]
  have transport := posterior_moment_gap lower_positive lower_exact lower_approximate
    normalizer_gap moment_gap approximate_moment_bound
  calc
    |(∫ θ, test θ * exactLikelihood θ ∂prior) / exactZ - computed| =
      |((∫ θ, test θ * exactLikelihood θ ∂prior) / exactZ -
        (∫ θ, test θ * approximateLikelihood θ ∂prior) / approximateZ) +
        ((∫ θ, test θ * approximateLikelihood θ ∂prior) / approximateZ - computed)| := by
      congr 1
      ring
    _ ≤ |(∫ θ, test θ * exactLikelihood θ ∂prior) / exactZ -
        (∫ θ, test θ * approximateLikelihood θ ∂prior) / approximateZ| +
        |(∫ θ, test θ * approximateLikelihood θ ∂prior) / approximateZ - computed| :=
      abs_add_le _ _
    _ ≤ 2 * testBound * likelihoodError / normalizerLower +
        (approximationError + numericalError) := add_le_add transport computed_gap
    _ = 2 * testBound * likelihoodError / normalizerLower +
        approximationError + numericalError := by ring

/-- A pointwise enclosure transports to full mass for the pushforward of any
probability law, including non-atomic and non-finitely-supported laws. -/
theorem forward_pushforward_enclosure {Ω : Type*} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] (output : Ω → ℝ)
    (measurable : Measurable output) (lower upper : ℝ)
    (enclosure : ∀ ω, output ω ∈ Set.Icc lower upper) :
    Measure.map output law (Set.Icc lower upper) = 1 := by
  rw [Measure.map_apply measurable measurableSet_Icc]
  have preimage : output ⁻¹' Set.Icc lower upper = Set.univ :=
    Set.eq_univ_of_forall enclosure
  rw [preimage, measure_univ]

/-- Affine maps attain their enclosure at the endpoints of a real interval. -/
theorem affine_mem_endpoint_enclosure {lower upper slope intercept point : ℝ}
    (inside : point ∈ Set.Icc lower upper) :
    slope * point + intercept ∈ Set.Icc
      (min (slope * lower + intercept) (slope * upper + intercept))
      (max (slope * lower + intercept) (slope * upper + intercept)) := by
  rcases inside with ⟨lower_point, point_upper⟩
  constructor
  · cases le_total 0 slope with
    | inl nonnegative =>
      rw [min_eq_left (by nlinarith)]
      nlinarith
    | inr nonpositive =>
      rw [min_eq_right (by nlinarith)]
      nlinarith
  · cases le_total 0 slope with
    | inl nonnegative =>
      rw [max_eq_right (by nlinarith)]
      nlinarith
    | inr nonpositive =>
      rw [max_eq_left (by nlinarith)]
      nlinarith

/-- The strict forward/v2 witness: an affine model on a compact continuous
parameter interval, its computed enclosure and all declared numerical radii. -/
theorem forward_affine_pushforward_enclosure {lower upper slope intercept : ℝ}
    (law : Measure (Set.Icc lower upper)) [IsProbabilityMeasure law]
    (computedLower computedUpper error : ℝ)
    (model_lower : computedLower - error ≤
      min (slope * lower + intercept) (slope * upper + intercept))
    (model_upper : max (slope * lower + intercept) (slope * upper + intercept) ≤
      computedUpper + error) :
    Measure.map (fun point => slope * point.1 + intercept) law
      (Set.Icc (computedLower - error) (computedUpper + error)) = 1 := by
  apply forward_pushforward_enclosure law _ (by fun_prop)
  intro point
  have affine := affine_mem_endpoint_enclosure (slope := slope) (intercept := intercept)
    point.property
  exact ⟨model_lower.trans affine.1, affine.2.trans model_upper⟩

/-- An affine dual majorant gives a global expectation bound for every law with
the fixed moment.  Compactness of the parameter domain is carried by the
subtype or support premise; the dual inequality itself is global. -/
theorem global_affine_dual_upper {Θ : Type*} [MeasurableSpace Θ]
    (law : Measure Θ) [IsProbabilityMeasure law] (objective moment : Θ → ℝ)
    (target intercept slope : ℝ)
    (objective_integrable : Integrable objective law)
    (moment_integrable : Integrable moment law)
    (moment_fixed : ∫ θ, moment θ ∂law = target)
    (majorant : ∀ θ, objective θ ≤ intercept + slope * moment θ) :
    (∫ θ, objective θ ∂law) ≤ intercept + slope * target := by
  calc
    (∫ θ, objective θ ∂law) ≤ ∫ θ, (intercept + slope * moment θ) ∂law := by
      exact integral_mono objective_integrable
        ((integrable_const intercept).add (moment_integrable.const_mul slope)) majorant
    _ = intercept + slope * target := by
      rw [integral_add (integrable_const intercept) (moment_integrable.const_mul slope),
        integral_const, integral_const_mul, moment_fixed]
      simp

/-- Legacy input-law development structure; not itself a witness theorem. -/
structure InputLaw (Ω : Type*) where
  sourceDigest : String
  measurableOutput : Ω → ℝ
  premises : List Prop
  premises_hold : ∀ premise, premise ∈ premises → premise

structure ErrorChannels where
  distribution : ℝ
  sampling : ℝ
  discretization : ℝ
  solver : ℝ
  surrogate : ℝ
  numerical : ℝ
  nonnegative : 0 ≤ distribution ∧ 0 ≤ sampling ∧ 0 ≤ discretization ∧
    0 ≤ solver ∧ 0 ≤ surrogate ∧ 0 ≤ numerical

def totalNumerical (channels : ErrorChannels) : ℝ :=
  channels.distribution + channels.sampling + channels.discretization +
    channels.solver + channels.surrogate + channels.numerical

structure PosteriorTransport where
  normalizerLower : ℝ
  normalizer_positive : 0 < normalizerLower
  likelihoodError : ℝ
  expectationLipschitz : ℝ
  approximationError : ℝ
  likelihood_nonnegative : 0 ≤ likelihoodError
  lipschitz_nonnegative : 0 ≤ expectationLipschitz
  approximation_nonnegative : 0 ≤ approximationError

noncomputable def posteriorError (transport : PosteriorTransport) : ℝ :=
  transport.expectationLipschitz * transport.approximationError +
    transport.likelihoodError / transport.normalizerLower

structure GlobalDual (Ω : Type*) [TopologicalSpace Ω] where
  domain : Set Ω
  compact : IsCompact domain
  objective : Ω → ℝ
  feasible : ℝ
  dualBound : ℝ
  dualityGap : ℝ
  feasible_le_dual : feasible ≤ dualBound
  gap_eq : dualBound - feasible = dualityGap
  dual_valid : ∀ point, point ∈ domain → objective point ≤ dualBound

theorem global_dual_upper {Ω : Type*} [TopologicalSpace Ω] (certificate : GlobalDual Ω)
    (point : Ω) (inside : point ∈ certificate.domain) :
    certificate.objective point ≤ certificate.dualBound :=
  certificate.dual_valid point inside

theorem duality_gap_exact {Ω : Type*} [TopologicalSpace Ω] (certificate : GlobalDual Ω) :
    certificate.dualBound - certificate.feasible = certificate.dualityGap :=
  certificate.gap_eq

#print axioms normalizedPosterior_isProbability
#print axioms normalizedPosterior_absolutelyContinuous
#print axioms integral_normalizedPosterior
#print axioms posterior_moment_gap
#print axioms posterior_expectation_transport_with_errors
#print axioms forward_pushforward_enclosure
#print axioms affine_mem_endpoint_enclosure
#print axioms forward_affine_pushforward_enclosure
#print axioms global_affine_dual_upper
#print axioms global_dual_upper
#print axioms duality_gap_exact

end SciCert.UQ
