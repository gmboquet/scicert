import SciCert.UQ.PosteriorSource
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An original affine likelihood realization discharges the four moment
premises of the general continuous posterior transport theorem. -/
namespace SciCert.UQ.AffinePosteriorRealization

open MeasureTheory Set SciCert.Wire SciCert.Wire.Fields
open scoped ENNReal
open ForwardSource (Interval Affine decodeAffine)
open PosteriorSource (Packet OriginalCertificate affineLikelihoodFormat)

def priorName := "uniform-on-registered-interval/v1"

structure Realization where
  exactLikelihood : Affine
  approximateLikelihood : Affine
  observable : Affine
  computed : ℚ
  deriving DecidableEq

def decode (bits : Nat) (value : Value) : Option Realization := do
  let artifact ← object? ["format", "kind", "origin", "assumptions", "qualification", "projection", "realization"] value
  literal? affineLikelihoodFormat (← field? artifact "format")
  literal? "likelihood/v2" (← field? artifact "kind")
  let fields ← object?
    ["prior", "exact_likelihood", "approximate_likelihood", "observable", "computed"]
    (← field? artifact "realization")
  literal? priorName (← field? fields "prior")
  return ⟨← decodeAffine bits (← field? fields "exact_likelihood"),
    ← decodeAffine bits (← field? fields "approximate_likelihood"),
    ← decodeAffine bits (← field? fields "observable"), ← rational? bits (← field? fields "computed")⟩

def atPoint (f : Affine) (x : ℚ) := f.slope * x + f.intercept

def mean (d : Interval) := (d.lower + d.upper) / 2

def second (d : Interval) := (d.lower ^ 2 + d.lower * d.upper + d.upper ^ 2) / 3

def normalizer (d : Interval) (f : Affine) := f.slope * mean d + f.intercept

def moment (d : Interval) (test f : Affine) :=
  test.slope * f.slope * second d +
    (test.slope * f.intercept + test.intercept * f.slope) * mean d +
    test.intercept * f.intercept

def Nonnegative (d : Interval) (f : Affine) : Prop :=
  0 ≤ atPoint f d.lower ∧ 0 ≤ atPoint f d.upper

instance (d : Interval) (f : Affine) : Decidable (Nonnegative d f) := by
  unfold Nonnegative
  infer_instance

def Checks (p : Packet) (r : Realization) : Prop :=
  let d := p.profile.domain
  d.lower < d.upper ∧ priorName ∈ p.law.premises ∧
    Nonnegative d r.exactLikelihood ∧ Nonnegative d r.approximateLikelihood ∧
    normalizer d r.exactLikelihood = p.profile.exactNormalizer ∧
    normalizer d r.approximateLikelihood = p.profile.approximateNormalizer ∧
    moment d r.observable r.exactLikelihood = p.profile.exactUnnormalizedExpectation ∧
    moment d r.observable r.approximateLikelihood = p.profile.approximateUnnormalizedExpectation ∧
    |p.profile.approximateUnnormalizedExpectation / p.profile.approximateNormalizer - r.computed| ≤
      p.profile.approximationError + p.channels.total

instance (p : Packet) (r : Realization) : Decidable (Checks p r) := by
  unfold Checks
  infer_instance

abbrev Parameters (d : Interval) := Icc (d.lower : ℝ) (d.upper : ℝ)

noncomputable section

def uniform (d : Interval) : Measure (Parameters d) :=
  (ENNReal.ofReal ((d.upper : ℝ) - d.lower))⁻¹ • (volume : Measure ℝ).comap Subtype.val

theorem uniform_probability (d : Interval) (positive : d.lower < d.upper) :
    IsProbabilityMeasure (uniform d) := by
  have image : Subtype.val '' (univ : Set (Parameters d)) = Icc (d.lower : ℝ) (d.upper : ℝ) := by
    ext x
    simp
  have width : 0 < (d.upper : ℝ) - d.lower := sub_pos.mpr (by exact_mod_cast positive)
  constructor
  rw [uniform, Measure.smul_apply, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, image,
    Real.volume_Icc, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr width)) ENNReal.ofReal_ne_top

def evaluate {d : Interval} (f : Affine) (x : Parameters d) : ℝ :=
  (f.slope : ℝ) * x.val + (f.intercept : ℝ)

private theorem continuous_evaluate (d : Interval) (f : Affine) : Continuous (evaluate (d := d) f) :=
  (continuous_const.mul continuous_subtype_val).add continuous_const

private theorem nonnegative_evaluate (d : Interval) (f : Affine) (checked : Nonnegative d f) :
    0 ≤ᵐ[uniform d] evaluate f := Filter.Eventually.of_forall fun x => by
  obtain ⟨lower,upper⟩ := checked
  change 0 ≤ f.slope * d.lower + f.intercept at lower
  change 0 ≤ f.slope * d.upper + f.intercept at upper
  have lo : 0 ≤ (f.slope : ℝ) * (d.lower : ℝ) + (f.intercept : ℝ) := by
    exact_mod_cast lower
  have hi : 0 ≤ (f.slope : ℝ) * (d.upper : ℝ) + (f.intercept : ℝ) := by
    exact_mod_cast upper
  change 0 ≤ (f.slope : ℝ) * x.val + (f.intercept : ℝ)
  by_cases sign : 0 ≤ (f.slope : ℝ)
  · exact lo.trans (add_le_add_right (mul_le_mul_of_nonneg_left x.property.1 sign) _)
  · exact hi.trans (add_le_add_right (mul_le_mul_of_nonpos_left x.property.2 (le_of_not_ge sign)) _)

private theorem uniform_integral (d : Interval) (positive : d.lower < d.upper) (f : ℝ → ℝ) :
    (∫ x : Parameters d, f x.val ∂uniform d) =
      (∫ x in (d.lower : ℝ)..(d.upper : ℝ), f x) / ((d.upper : ℝ) - d.lower) := by
  have ordered : (d.lower : ℝ) ≤ d.upper := by exact_mod_cast positive.le
  rw [uniform, integral_smul_measure, integral_subtype_comap measurableSet_Icc f,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ordered, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr ordered)]
  exact (div_eq_inv_mul _ _).symm

theorem quadratic_integral (d : Interval) (positive : d.lower < d.upper) (a b c : ℝ) :
    (∫ x : Parameters d, a * x.val ^ 2 + b * x.val + c ∂uniform d) =
      a * (second d : ℝ) + b * (mean d : ℝ) + c := by
  rw [uniform_integral d positive (fun x => a * x ^ 2 + b * x + c)]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  have width : (d.upper : ℝ) - d.lower ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast positive))
  norm_num [mean, second, smul_eq_mul, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow] <;>
    field_simp [width] <;> ring

private theorem normalizer_integral (d : Interval) (positive : d.lower < d.upper) (f : Affine) :
    (∫ x, evaluate f x ∂uniform d) = (normalizer d f : ℝ) := by
  simpa [evaluate, normalizer, Rat.cast_add, Rat.cast_mul] using
    quadratic_integral d positive 0 f.slope f.intercept

private theorem moment_integral (d : Interval) (positive : d.lower < d.upper) (test f : Affine) :
    (∫ x, evaluate test x * evaluate f x ∂uniform d) = (moment d test f : ℝ) := by
  have expansion : (fun x : Parameters d => evaluate test x * evaluate f x) =
      fun x => ((test.slope : ℝ) * f.slope) * x.val ^ 2 +
        ((test.slope : ℝ) * f.intercept + (test.intercept : ℝ) * f.slope) * x.val +
        (test.intercept : ℝ) * f.intercept := by
    funext x
    unfold evaluate
    ring
  rw [expansion]
  simp only [moment, Rat.cast_add, Rat.cast_mul]
  exact quadratic_integral d positive _ _ _

def Applied (p : Packet) (r : Realization) : Prop :=
  let prior := uniform p.profile.domain
  let exactPosterior := normalizedPosterior prior (evaluate r.exactLikelihood) (p.profile.exactNormalizer : ℝ)
  let approximatePosterior := normalizedPosterior prior (evaluate r.approximateLikelihood) (p.profile.approximateNormalizer : ℝ)
  let test := evaluate r.observable
  IsProbabilityMeasure prior ∧
    (∫ x, test x ∂exactPosterior) = ((p.profile.exactUnnormalizedExpectation / p.profile.exactNormalizer : ℚ) : ℝ) ∧
    (∫ x, test x ∂approximatePosterior) =
      ((p.profile.approximateUnnormalizedExpectation / p.profile.approximateNormalizer : ℚ) : ℝ) ∧
    |(∫ x, test x ∂exactPosterior) - (r.computed : ℝ)| ≤ (p.profile.endToEndBound : ℝ)

theorem applied (p : Packet) (r : Realization) (valid : p.Valid) (checked : Checks p r) :
    Applied p r := by
  obtain ⟨width,_,exactNonneg,approximateNonneg,exactZ,approximateZ,exactA,approximateA,gap⟩ := checked
  letI := uniform_probability p.profile.domain width
  have exactMeasurable : AEMeasurable (evaluate r.exactLikelihood) (uniform p.profile.domain) :=
    (continuous_evaluate p.profile.domain r.exactLikelihood).aemeasurable
  have approximateMeasurable : AEMeasurable (evaluate r.approximateLikelihood) (uniform p.profile.domain) :=
    (continuous_evaluate p.profile.domain r.approximateLikelihood).aemeasurable
  have testMeasurable : AEMeasurable (evaluate r.observable) (uniform p.profile.domain) :=
    (continuous_evaluate p.profile.domain r.observable).aemeasurable
  have exactPositive : 0 < (p.profile.exactNormalizer : ℝ) :=
    by exact_mod_cast lt_of_lt_of_le valid.2.2.2.1 valid.2.2.2.2.1
  have approximatePositive : 0 < (p.profile.approximateNormalizer : ℝ) :=
    by exact_mod_cast lt_of_lt_of_le valid.2.2.2.1 valid.2.2.2.2.2.1
  have exactIntegral := normalizer_integral p.profile.domain width r.exactLikelihood
  have approximateIntegral := normalizer_integral p.profile.domain width r.approximateLikelihood
  rw [exactZ] at exactIntegral
  rw [approximateZ] at approximateIntegral
  have exactMoment := moment_integral p.profile.domain width r.observable r.exactLikelihood
  have approximateMoment := moment_integral p.profile.domain width r.observable r.approximateLikelihood
  rw [exactA] at exactMoment
  rw [approximateA] at approximateMoment
  have exactReading :=
    integral_normalizedPosterior exactMeasurable (nonnegative_evaluate _ _ exactNonneg) exactPositive
      (evaluate r.observable)
  have approximateReading :=
    integral_normalizedPosterior approximateMeasurable (nonnegative_evaluate _ _ approximateNonneg)
      approximatePositive (evaluate r.observable)
  rw [exactMoment, ← Rat.cast_div] at exactReading
  rw [approximateMoment, ← Rat.cast_div] at approximateReading
  have bounded := PosteriorSource.packet_sound p valid (uniform p.profile.domain)
    (evaluate r.exactLikelihood) (evaluate r.approximateLikelihood) (evaluate r.observable)
    exactMeasurable approximateMeasurable testMeasurable
    (nonnegative_evaluate _ _ exactNonneg) (nonnegative_evaluate _ _ approximateNonneg)
    exactIntegral approximateIntegral exactMoment approximateMoment r.computed
  refine ⟨inferInstance,exactReading,approximateReading,bounded ?_⟩
  rw [approximateReading]
  exact_mod_cast gap

theorem original_application {source request lawBytes likelihoodBytes limits bits
    sourceDigest lawDigest likelihoodDigest}
    (certificate : OriginalCertificate source request lawBytes likelihoodBytes limits bits
      sourceDigest lawDigest likelihoodDigest) (r : Realization)
    (read : decodeBytes (decode bits) likelihoodBytes limits = some r)
    (checked : Checks certificate.packet r) :
    decodeBytes (decode bits) likelihoodBytes limits = some r ∧ Applied certificate.packet r :=
  ⟨read, applied certificate.packet r certificate.numeric_valid checked⟩

#print axioms uniform_probability
#print axioms quadratic_integral
#print axioms original_application
end
end SciCert.UQ.AffinePosteriorRealization
