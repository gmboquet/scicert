import SciCert.Statistics.ScientificChainObservations
import SciCert.Wire.StableSort

namespace SciCert.Statistics.ScientificChainDiscriminators

open SciCert.Wire SciCert.Wire.Fields
open ScientificChainObservations

def method : String := "affine-inverse-parameter-bands/v1"

def select (request maps : Fields) (worlds : List String) : Option (Option Fields) := do
  match field? request "discriminator_propagation" with
  | none =>
    guard ((field? maps "discriminators").isNone)
    return none
  | some selected =>
    literal? method selected
    return some (← object? worlds (← field? maps "discriminators"))

structure Law where
  name : String
  slope : ℚ
  offset : ℚ
  radius : ℚ
  support : Band
  observed : Band

def readLaws (source : Value) (world : Fields) (observations : List (String × Band))
    (chart : Band) (anchor : ℚ) : Option (List Law) := do
  guard (0 < chart.1)
  let names := observations.map Prod.fst
  let raw ← object? names source
  let predictions ← object? names (← field? world "predictions")
  let laws ← observations.mapM fun (name, observed) => do
    let row ← object? ["slope", "offset", "error", "parameter_support", "source_digest", "error_witness_digest"]
      (← field? raw name)
    let prediction ← objectField predictions name
    let sourceDigest ← textField prediction "source_digest"
    literal? sourceDigest (← field? row "source_digest")
    let witness ← textField row "error_witness_digest"
    guard (SciCert.Scientific.Measures.digestSyntax sourceDigest && SciCert.Scientific.Measures.digestSyntax witness)
    let slope ← rationalField row "slope"
    let offset ← rationalField row "offset"
    let radius ← rationalField row "error"
    let support ← object? ["lower", "upper"] (← field? row "parameter_support")
    let lower ← rationalField support "lower"
    let upper ← rationalField support "upper"
    let nominal ← rationalField prediction "predicted_value"
    let nominalError ← rationalField prediction "prediction_error"
    guard (lower ≤ anchor ∧ anchor ≤ upper ∧ 0 ≤ nominalError ∧
      slope * anchor + offset = chart.1 * nominal + chart.2 ∧ chart.1 * nominalError ≤ radius)
    return (⟨name, slope, offset, radius, (lower, upper), observed⟩ : Law)
  return laws.stableSort (fun a b => a.name ≤ b.name)

structure Check where
  name : String
  predicted : Band
  permitted : Option Band
  deriving DecidableEq

structure Conditioning where
  checks : List Check
  domain : Option Band
  compatible : Bool
  deriving DecidableEq

private def nonempty (band : Band) : Option Band :=
  if band.1 ≤ band.2 then some band else none

def affinePreimage (slope offset : ℚ) (band : Band) : Band :=
  let a := (band.1 - offset) / slope
  let b := (band.2 - offset) / slope
  (min a b, max a b)

private def responseBand (domain : Band) (law : Law) : Band :=
  let first := law.slope * domain.1 + law.offset
  let last := law.slope * domain.2 + law.offset
  (min first last - law.radius, max first last + law.radius)

private def widenedObservation (law : Law) : Band :=
  (law.observed.1 - law.radius, law.observed.2 + law.radius)

private def allowed (domain : Band) (law : Law) : Option Band :=
  if law.slope = 0 then
    let predicted := responseBand domain law
    if predicted.1 ≤ law.observed.2 ∧ law.observed.1 ≤ predicted.2 then some domain else none
  else
    let preimage := affinePreimage law.slope law.offset (widenedObservation law)
    nonempty (max domain.1 preimage.1, min domain.2 preimage.2)

private def check (domain : Band) (law : Law) : Option Check := do
  guard (law.support.1 ≤ domain.1 ∧ domain.1 ≤ domain.2 ∧ domain.2 ≤ law.support.2)
  return ⟨law.name, responseBand domain law, allowed domain law⟩

def condition (domain : Option Band) (laws : List Law) : Option Conditioning := do
  let some start := domain | return ⟨[], none, false⟩
  let checks ← laws.mapM (check start)
  let permitted := (checks.mapM Check.permitted).bind (fun bands => nonempty (commonBand start bands))
  return ⟨checks, permitted, permitted.isSome⟩

theorem response_compatibility_necessary (slope offset radius parameter reading : ℚ)
    (observed : Band) (measurement : inBand observed reading)
    (error : |reading - (slope * parameter + offset)| ≤ radius) :
    inBand (observed.1 - radius, observed.2 + radius) (slope * parameter + offset) := by
  unfold inBand at measurement ⊢
  have difference := abs_le.mp error
  constructor <;> linarith [measurement.1, measurement.2, difference.1, difference.2]

theorem affine_preimage_necessary (slope offset parameter : ℚ) (band : Band) (nonzero : slope ≠ 0)
    (fits : inBand band (slope * parameter + offset)) :
    inBand (affinePreimage slope offset band) parameter := by
  unfold inBand at fits ⊢
  unfold affinePreimage
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · have lower := (div_le_iff_of_neg' negative).mpr
      (show slope * parameter ≤ band.2 - offset by linarith [fits.2])
    have upper := (le_div_iff_of_neg negative).mpr
      (show band.1 - offset ≤ parameter * slope by
        rw [mul_comm parameter slope]
        linarith [fits.1])
    exact ⟨(min_le_right _ _).trans lower, upper.trans (le_max_left _ _)⟩
  · have lower := (div_le_iff₀ positive).mpr
      (show band.1 - offset ≤ parameter * slope by
        rw [mul_comm parameter slope]
        linarith [fits.1])
    have upper := (le_div_iff₀ positive).mpr
      (show parameter * slope ≤ band.2 - offset by
        rw [mul_comm parameter slope]
        linarith [fits.2])
    exact ⟨(min_le_left _ _).trans lower, upper.trans (le_max_right _ _)⟩

/-- One reading under the declared affine response and uniform residual. -/
def Law.Agrees (law : Law) (parameter : ℝ) : Prop :=
  ∃ reading ∈ realBand law.observed,
    |reading - ((law.slope : ℝ) * parameter + (law.offset : ℝ))| ≤ (law.radius : ℝ)

private theorem Law.nominal_within {law : Law} {parameter : ℝ} (fits : law.Agrees parameter) :
    (law.slope : ℝ) * parameter + (law.offset : ℝ) ∈ realBand (widenedObservation law) := by
  obtain ⟨reading, observed, residual⟩ := fits
  have lo : (law.observed.1 : ℝ) ≤ reading := observed.1
  have hi : reading ≤ (law.observed.2 : ℝ) := observed.2
  obtain ⟨under, above⟩ := abs_le.mp residual
  change (((law.observed.1 - law.radius : ℚ) : ℝ) ≤ (law.slope : ℝ) * parameter + law.offset) ∧
    ((law.slope : ℝ) * parameter + law.offset ≤ ((law.observed.2 + law.radius : ℚ) : ℝ))
  simp only [Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith only [lo, above], by linarith only [hi, under]⟩

private theorem preimage_contains_real (slope offset : ℚ) (band : Band) {parameter : ℝ}
    (nonzero : slope ≠ 0) (fits : (slope : ℝ) * parameter + offset ∈ realBand band) :
    parameter ∈ realBand (affinePreimage slope offset band) := by
  have lo : (band.1 : ℝ) ≤ (slope : ℝ) * parameter + offset := fits.1
  have hi : (slope : ℝ) * parameter + offset ≤ (band.2 : ℝ) := fits.2
  have nonzeroReal : (slope : ℝ) ≠ 0 := by exact_mod_cast nonzero
  let first := (band.1 - offset) / slope
  let last := (band.2 - offset) / slope
  change ((min first last : ℚ) : ℝ) ≤ parameter ∧ parameter ≤ ((max first last : ℚ) : ℝ)
  simp only [first, last, Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_sub]
  rcases lt_or_gt_of_ne nonzeroReal with negative | positive
  · have lower := (div_le_iff_of_neg' negative).mpr
      (show (slope : ℝ) * parameter ≤ (band.2 : ℝ) - offset by linarith only [hi])
    have upper := (le_div_iff_of_neg negative).mpr
      (show (band.1 : ℝ) - offset ≤ parameter * (slope : ℝ) by
        rw [mul_comm parameter (slope : ℝ)]
        linarith only [lo])
    exact ⟨(min_le_right _ _).trans lower, upper.trans (le_max_left _ _)⟩
  · have lower := (div_le_iff₀ positive).mpr
      (show (band.1 : ℝ) - offset ≤ parameter * (slope : ℝ) by
        rw [mul_comm parameter (slope : ℝ)]
        linarith only [lo])
    have upper := (le_div_iff₀ positive).mpr
      (show parameter * (slope : ℝ) ≤ (band.2 : ℝ) - offset by
        rw [mul_comm parameter (slope : ℝ)]
        linarith only [hi])
    exact ⟨(min_le_left _ _).trans lower, upper.trans (le_max_right _ _)⟩

private theorem nonempty_of_contains {band : Band} {parameter : ℝ}
    (inside : parameter ∈ realBand band) : nonempty band = some band := by
  have lo : (band.1 : ℝ) ≤ parameter := inside.1
  have hi : parameter ≤ (band.2 : ℝ) := inside.2
  have ordered : band.1 ≤ band.2 := by exact_mod_cast lo.trans hi
  exact if_pos ordered

private theorem allowed_preserves {domain : Band} {law : Law} {parameter : ℝ}
    (inside : parameter ∈ realBand domain) (fits : law.Agrees parameter) :
    ∃ enclosure, allowed domain law = some enclosure ∧ parameter ∈ realBand enclosure := by
  have nominal := Law.nominal_within fits
  by_cases constant : law.slope = 0
  · have lo : ((widenedObservation law).1 : ℝ) ≤ (law.offset : ℝ) := by
      simpa only [constant, Rat.cast_zero, zero_mul, zero_add] using nominal.1
    have hi : (law.offset : ℝ) ≤ ((widenedObservation law).2 : ℝ) := by
      simpa only [constant, Rat.cast_zero, zero_mul, zero_add] using nominal.2
    have loQ : (widenedObservation law).1 ≤ law.offset := by exact_mod_cast lo
    have hiQ : law.offset ≤ (widenedObservation law).2 := by exact_mod_cast hi
    change law.observed.1 - law.radius ≤ law.offset at loQ
    change law.offset ≤ law.observed.2 + law.radius at hiQ
    have overlap : (responseBand domain law).1 ≤ law.observed.2 ∧
        law.observed.1 ≤ (responseBand domain law).2 := by
      simp [responseBand, constant]
      exact ⟨by linarith only [hiQ], by linarith only [loQ]⟩
    exact ⟨domain, by simp [allowed, constant, overlap], inside⟩
  · let preimage := affinePreimage law.slope law.offset (widenedObservation law)
    have inPreimage : parameter ∈ realBand preimage :=
      preimage_contains_real law.slope law.offset (widenedObservation law) constant nominal
    let clipped : Band := (max domain.1 preimage.1, min domain.2 preimage.2)
    have kept : parameter ∈ realBand clipped := by
      change ((max domain.1 preimage.1 : ℚ) : ℝ) ≤ parameter ∧
        parameter ≤ ((min domain.2 preimage.2 : ℚ) : ℝ)
      simp only [Rat.cast_max, Rat.cast_min]
      exact ⟨max_le inside.1 inPreimage.1, le_min inside.2 inPreimage.2⟩
    refine ⟨clipped, ?_, kept⟩
    simpa only [allowed, if_neg constant, preimage, clipped] using nonempty_of_contains kept

private theorem check_preserves {domain : Band} {law : Law} {result : Check} {parameter : ℝ}
    (accepted : check domain law = some result)
    (inside : parameter ∈ realBand domain) (fits : law.Agrees parameter) :
    ∃ enclosure, result.permitted = some enclosure ∧ parameter ∈ realBand enclosure := by
  unfold check at accepted
  obtain ⟨_, _, report⟩ := Option.bind_eq_some_iff.mp accepted
  rw [← Option.some.inj report]
  exact allowed_preserves inside fits

private theorem list_preserves {domain : Band} {laws : List Law} {checks : List Check} {parameter : ℝ}
    (accepted : laws.mapM (check domain) = some checks) (inside : parameter ∈ realBand domain)
    (all : ∀ law ∈ laws, law.Agrees parameter) :
    ∃ bands, checks.mapM Check.permitted = some bands ∧ ∀ band ∈ bands, parameter ∈ realBand band := by
  induction laws generalizing checks with
  | nil =>
    have empty : ([] : List Check) = checks := Option.some.inj accepted
    subst checks
    exact ⟨[], rfl, by simp⟩
  | cons law rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨checked, verified, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, checkedRest, returned⟩ := Option.bind_eq_some_iff.mp remaining
    have listEq : checked :: tail = checks := Option.some.inj returned
    subst checks
    obtain ⟨headBand, made, contains⟩ := check_preserves verified inside (all law List.mem_cons_self)
    obtain ⟨restBands, mapped, includes⟩ := ih checkedRest (fun entry member => all entry (List.mem_cons_of_mem _ member))
    refine ⟨headBand :: restBands, by simp [List.mapM_cons, made, mapped], ?_⟩
    intro band present
    rcases List.mem_cons.mp present with rfl | later
    · exact contains
    · exact includes band later

/-- An accepted conditioning result retains every one real parameter meeting
    all the registered readings at that parameter. An empty result therefore
    excludes jointly compatible parameters under these premises. -/
theorem condition_preserves {domain : Band} {laws : List Law} {result : Conditioning} {parameter : ℝ}
    (accepted : condition (some domain) laws = some result)
    (inside : parameter ∈ realBand domain) (all : ∀ law ∈ laws, law.Agrees parameter) :
    ∃ band, result.domain = some band ∧ result.compatible = true ∧ parameter ∈ realBand band := by
  simp only [condition] at accepted
  obtain ⟨checks, verified, published⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bands, assembled, includes⟩ := list_preserves verified inside all
  have joint := commonBand_real_contains domain bands inside includes
  have kept : (checks.mapM Check.permitted).bind (fun bs => nonempty (commonBand domain bs)) =
      some (commonBand domain bands) := by
    simp [assembled, nonempty_of_contains joint]
  rw [← Option.some.inj published]
  exact ⟨commonBand domain bands, kept, by simp [kept], joint⟩

#print axioms response_compatibility_necessary
#print axioms affine_preimage_necessary
#print axioms condition_preserves
end SciCert.Statistics.ScientificChainDiscriminators
