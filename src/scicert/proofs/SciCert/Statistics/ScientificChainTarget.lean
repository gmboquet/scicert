import SciCert.Statistics.ScientificChainForcing
import SciCert.Statistics.ScientificChainContinuousAge
import SciCert.Statistics.ScientificChainDiscriminators
import SciCert.Statistics.AffineProjection

/-! Bounded original-input reconstruction of the propagated historical target. -/
namespace SciCert.Statistics.ScientificChainTarget

open Set SciCert.Wire SciCert.Wire.Fields
open ScientificChainObservations ScientificChainForcing
open SciCert.Dynamics.AffineMultirateSchedule (OriginalSchedule)
open SciCert.Dynamics.ForcedMultirateHistory (Point RealPoint)
open ScientificChainDiscriminators (Conditioning Law)

private def expand (band : Band) (radius : ℚ) : Band := (band.1 - radius, band.2 + radius)

private def affine (band : Band) (scale offset : ℚ) : Band :=
  let a := scale * band.1 + offset
  let b := scale * band.2 + offset
  (min a b, max a b)

private def overlap (a b : Band) : Bool := decide (a.1 ≤ b.2 ∧ b.1 ≤ a.2)

private def hull (a b : Band) : Band := (min a.1 b.1, max a.2 b.2)

private def bandHull : List Band → Option Band
  | [] => none
  | first :: rest => some (rest.foldl hull first)

private def declaredBand (value : Value) : Option Band := do
  let row ← object? ["lower", "upper"] value
  let lo ← rationalField row "lower"
  let hi ← rationalField row "upper"
  guard (lo ≤ hi)
  return (lo, hi)

private def nonnegative (row : Fields) (key : String) : Option ℚ := do
  let q ← rationalField row key
  guard (0 ≤ q)
  return q

private structure StateMode where
  name : String
  prior : ℚ
  likelihood : ℚ
  state : ℚ

private def stateMode (value : Value) : Option StateMode := do
  let row ← object? ["mode_id", "prior_weight", "likelihood_weight", "ages", "state"] value
  let prior ← rationalField row "prior_weight"
  let likelihood ← rationalField row "likelihood_weight"
  guard (0 < prior ∧ 0 < likelihood)
  return ⟨← textField row "mode_id", prior, likelihood, ← rationalField row "state"⟩

private def stateMoment (modes : List (ℚ × ℚ)) : Option (ℚ × ℚ) := do
  let normalizer := (modes.map Prod.fst).sum
  guard (0 < normalizer)
  return (normalizer, (modes.map fun (mass, state) => mass * state).sum / normalizer)

private def alternativeMoment (modes : List StateMode) (value : Value) : Option ℚ := do
  let row ← object? ["alternative_id", "premise_digest", "prior_weights"] value
  let weights ← object? (modes.map StateMode.name) (← field? row "prior_weights")
  let alternative ← modes.mapM fun mode => do
    let prior ← nonnegative weights mode.name
    return (prior * mode.likelihood, mode.state)
  return (← stateMoment alternative).2

private def stateAnalysis (history : Fields) : Option Band := do
  let chronology ← objectField history "chronology"
  literal? "scicert-chronology-inference/0.1" (← field? chronology "format")
  let modes ← array? stateMode (← field? chronology "modes")
  guard ((modes.map StateMode.name).Nodup ∧ 2 ≤ modes.length ∧ modes.length ≤ 128)
  let (normalizer, mean) ← stateMoment (modes.map fun r => (r.prior * r.likelihood, r.state))
  let error ← nonnegative (← objectField chronology "integration_error") "state"
  let claim ← objectField chronology "claim"
  let claimedNormalizer ← rationalField claim "normalizer"
  let claimedMean ← rationalField claim "state_mean"
  let claimedBand ← declaredBand (← field? claim "state_enclosure")
  guard (claimedNormalizer = normalizer ∧ claimedMean = mean ∧ claimedBand = expand (mean, mean) error)
  let alternatives ← array? (alternativeMoment modes) (← field? chronology "prior_alternatives")
  guard (0 < alternatives.length ∧ alternatives.length ≤ 64)
  let bounds := alternatives.foldl (fun band v => hull band (v, v)) (mean, mean)
  return expand bounds error

private structure History where
  name : String
  uplift : ℚ
  gain : ℚ
  preservation : ℚ
  stateCoefficient : ℚ
  approximation : ℚ
  discrepancy : ℚ

private def decodeHistory (value : Value) : Option History := do
  let row ← object? ["history_id", "uplift", "forcing_gain", "preservation", "state_coefficient",
    "forward_approximation_error", "structural_discrepancy", "model_premise_digest"] value
  return ⟨← textField row "history_id", ← rationalField row "uplift", ← rationalField row "forcing_gain",
    ← rationalField row "preservation", ← rationalField row "state_coefficient",
    ← nonnegative row "forward_approximation_error", ← nonnegative row "structural_discrepancy"⟩

private structure ObservationModel where
  inverseValue : ℚ
  inverseError : ℚ
  inverseForcing : ℚ
  heldForcing : ℚ
  heldObservation : Band

private def decodeObservationModel (history : Fields) : Option ObservationModel := do
  let inverse ← objectField history "inverse_observation"
  let held ← objectField history "held_out"
  let observed ← rationalField held "observed_value"
  let error ← nonnegative held "observation_error"
  return ⟨← rationalField inverse "observed_value", ← nonnegative inverse "observation_error",
    ← rationalField inverse "forcing", ← rationalField held "forcing", expand (observed, observed) error⟩

private def readingBand (chart : Band) (row : Fields) (valueKey errorKey : String) : Option Band := do
  let value ← rationalField row valueKey
  let error ← nonnegative row errorKey
  return mapBand chart.1 chart.2 (expand (value, value) error)

private def readDiscriminator (chart : Band) (value : Value) : Option (String × Band) := do
  let row ← fields? value
  literal? "independent-of-candidate/v1" (← field? row "dependence")
  return (← textField row "observation_id", ← readingBand chart row "observed_value" "observation_error")

private def nominalExclusions (chart : Band) (observations : List (String × Band)) (row : Fields) :
    Option (List String) := do
  let predictions ← object? (observations.map Prod.fst) (← field? row "predictions")
  let compatible ← observations.mapM fun (name, band) => do
    let predicted ← readingBand chart (← objectField predictions name) "predicted_value" "prediction_error"
    return (name, overlap band predicted)
  return (compatible.filterMap fun (name, fits) => if fits then none else some name).stableSort (· ≤ ·)

def sharedProxyBand (uplift : ℚ) (baseline observation : Band) : Band :=
  (uplift + observation.1 - baseline.2, uplift + observation.2 - baseline.1)

theorem sharedProxyBand_necessary (uplift parameter prediction : ℚ) (baseline observation : Band)
    (base : inBand baseline prediction)
    (observed : inBand observation (prediction + parameter - uplift)) :
    inBand (sharedProxyBand uplift baseline observation) parameter := by
  unfold inBand at base observed ⊢
  unfold sharedProxyBand
  constructor <;> linarith [base.1, base.2, observed.1, observed.2]

private def intersect (a b : Band) : Option Band :=
  let merged := (max a.1 b.1, min a.2 b.2)
  if merged.1 ≤ merged.2 then some merged else none

private def fittedSharedBand (state inverse : Band) : Band :=
  (inverse.1 + state.2, inverse.2 + state.1)

private def proxySharedBand (uplift : ℚ) (state baseline : Band) : Band :=
  (baseline.1 - uplift - state.1, baseline.2 - uplift - state.2)

private def jointReadout (uplift : ℚ) (state inverse baseline observed : Band) : Band × Option Band :=
  let fitted := fittedSharedBand state inverse
  let proxy := proxySharedBand uplift state baseline
  let permitted := intersect fitted (sharedProxyBand 0 proxy observed)
  let prediction := (fitted.1 + proxy.1, fitted.2 + proxy.2)
  let projection := permitted.map fun b => (b.1 - state.2, b.2 - state.1)
  (prediction, projection)

theorem shared_state_projection_necessary (parameter stateValue proxyValue : ℚ)
    (state fitted proxy observation : Band)
    (stateFits : inBand state stateValue)
    (fittedFits : inBand fitted (parameter + stateValue))
    (proxyFits : inBand proxy proxyValue)
    (observedFits : inBand observation (proxyValue + (parameter + stateValue))) :
    inBand (max fitted.1 (observation.1 - proxy.2) - state.2,
      min fitted.2 (observation.2 - proxy.1) - state.1) parameter := by
  have shared := sharedProxyBand_necessary 0 (parameter + stateValue) proxyValue
    proxy observation proxyFits (by simpa only [sub_zero] using observedFits)
  unfold inBand at stateFits fittedFits shared ⊢
  simp only [sharedProxyBand, zero_add] at shared
  constructor
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith [fittedFits.1, stateFits.2]) (by linarith [shared.1, stateFits.2])
  · apply le_sub_iff_add_le.mpr
    exact le_min (by linarith [fittedFits.2, stateFits.1]) (by linarith [shared.2, stateFits.1])

private theorem intersect_contains_real {a b : Band} {value : ℝ}
    (here : value ∈ realBand a) (there : value ∈ realBand b) :
    ∃ band, intersect a b = some band ∧ value ∈ realBand band := by
  let band : Band := (max a.1 b.1, min a.2 b.2)
  have lo : (band.1 : ℝ) ≤ value := by
    change ((max a.1 b.1 : ℚ) : ℝ) ≤ value
    rw [Rat.cast_max]
    exact max_le here.1 there.1
  have hi : value ≤ (band.2 : ℝ) := by
    change value ≤ ((min a.2 b.2 : ℚ) : ℝ)
    rw [Rat.cast_min]
    exact le_min here.2 there.2
  have ordered : band.1 ≤ band.2 := by exact_mod_cast lo.trans hi
  exact ⟨band, by simpa only [intersect, band] using
    (if_pos ordered : (if band.1 ≤ band.2 then some band else none) = some band), ⟨lo, hi⟩⟩

private theorem realProxyBand_necessary (proxy observed : Band) {combined baseline : ℝ}
    (within : baseline ∈ realBand proxy) (reading : baseline + combined ∈ realBand observed) :
    combined ∈ realBand (sharedProxyBand 0 proxy observed) := by
  have lo : (proxy.1 : ℝ) ≤ baseline := within.1
  have hi : baseline ≤ (proxy.2 : ℝ) := within.2
  have obsLo : (observed.1 : ℝ) ≤ baseline + combined := reading.1
  have obsHi : baseline + combined ≤ (observed.2 : ℝ) := reading.2
  change ((0 + observed.1 - proxy.2 : ℚ) : ℝ) ≤ combined ∧
    combined ≤ ((0 + observed.2 - proxy.1 : ℚ) : ℝ)
  simp only [zero_add, Rat.cast_sub]
  exact ⟨by linarith only [hi, obsLo], by linarith only [lo, obsHi]⟩

/-- A real shared state and inverse parameter satisfying both transformed
    readings survive the exact intersection and emitted projection. -/
theorem jointReadout_real_sound (uplift : ℚ) (state inverse baseline observed : Band)
    {parameter chronology proxyValue : ℝ}
    (stateFits : chronology ∈ realBand state)
    (fittedFits : parameter + chronology ∈ realBand (fittedSharedBand state inverse))
    (proxyFits : proxyValue ∈ realBand (proxySharedBand uplift state baseline))
    (readingFits : proxyValue + (parameter + chronology) ∈ realBand observed) :
    proxyValue + (parameter + chronology) ∈ realBand (jointReadout uplift state inverse baseline observed).1 ∧
    ∃ target, (jointReadout uplift state inverse baseline observed).2 = some target ∧
      parameter ∈ realBand target := by
  let fitted := fittedSharedBand state inverse
  let proxy := proxySharedBand uplift state baseline
  have measurement := realProxyBand_necessary proxy observed proxyFits readingFits
  obtain ⟨permitted, checked, combined⟩ := intersect_contains_real fittedFits measurement
  constructor
  · have fitLo : (fitted.1 : ℝ) ≤ parameter + chronology := fittedFits.1
    have fitHi : parameter + chronology ≤ (fitted.2 : ℝ) := fittedFits.2
    have proxyLo : (proxy.1 : ℝ) ≤ proxyValue := proxyFits.1
    have proxyHi : proxyValue ≤ (proxy.2 : ℝ) := proxyFits.2
    change ((fitted.1 + proxy.1 : ℚ) : ℝ) ≤ proxyValue + (parameter + chronology) ∧
      proxyValue + (parameter + chronology) ≤ ((fitted.2 + proxy.2 : ℚ) : ℝ)
    simp only [Rat.cast_add]
    exact ⟨by linarith only [fitLo, proxyLo], by linarith only [fitHi, proxyHi]⟩
  · refine ⟨(permitted.1 - state.2, permitted.2 - state.1), ?_, ?_⟩
    · change (intersect fitted (sharedProxyBand 0 proxy observed)).map
        (fun b => (b.1 - state.2, b.2 - state.1)) = _
      exact congrArg (Option.map (fun b : Band => (b.1 - state.2, b.2 - state.1))) checked
    · have lo : (permitted.1 : ℝ) ≤ parameter + chronology := combined.1
      have hi : parameter + chronology ≤ (permitted.2 : ℝ) := combined.2
      have stateLo : (state.1 : ℝ) ≤ chronology := stateFits.1
      have stateHi : chronology ≤ (state.2 : ℝ) := stateFits.2
      change ((permitted.1 - state.2 : ℚ) : ℝ) ≤ parameter ∧
        parameter ≤ ((permitted.2 - state.1 : ℚ) : ℝ)
      simp only [Rat.cast_sub]
      exact ⟨by linarith only [lo, stateHi], by linarith only [hi, stateLo]⟩

structure PropagatedBounds where
  inverse : Band
  prediction : Band
  shift : Band
  inverseForcingError : ℚ
  predictionForcingError : ℚ
  joint : Option Band
  deriving DecidableEq

structure WorldReadout where
  name : String
  history : String
  bounds : PropagatedBounds
  compatible : Bool
  target : Option Band
  nominalExclusions : List String
  targetIntervals : Option (List Band)
  conditioning : Option Conditioning
  deriving DecidableEq

private def WorldReadout.survives (world : WorldReadout) : Bool :=
  match world.conditioning with
  | none => world.compatible
  | some checked => checked.compatible

private structure WorldInput where
  name : String
  history : History
  exclusions : List String
  discriminators : Option (List Law)

private def condition (domain : Option Band) (discriminators : Option (List Law)) :
    Option (Option Conditioning) :=
  match discriminators with
  | none => some none
  | some laws => (ScientificChainDiscriminators.condition domain laws).map some

private def conditionedDomain (domain : Option Band) (checked : Option Conditioning) : Option Band :=
  match checked with
  | none => domain
  | some evidence => evidence.domain

private def projectTarget (domain : Option Band) (checked : Option Conditioning) (targetMap : Band) :
    Option Band :=
  (conditionedDomain domain checked).map fun band => affine band targetMap.1 targetMap.2

private def fittedCenter (model : ObservationModel) (history : History) : ℚ :=
  model.inverseValue - history.gain * model.inverseForcing - history.preservation

private def proxyCenter (model : ObservationModel) (history : History) : ℚ :=
  history.gain * model.heldForcing + history.preservation

private def fittedResidual (model : ObservationModel) (history : History) (integration : ℚ) : ℚ :=
  model.inverseError + (history.approximation + history.discrepancy) + integration

private def proxyResidual (history : History) (integration : ℚ) : ℚ :=
  history.approximation + history.discrepancy + integration

private def nominalBounds (state : Band) (model : ObservationModel) (history : History)
    (inverseIntegration predictionIntegration : ℚ) : Band × Band :=
  let shape := affine state history.stateCoefficient 0
  let fitted := fittedCenter model history
  let baseline := history.uplift + proxyCenter model history
  (expand (fitted - shape.2, fitted - shape.1) (fittedResidual model history inverseIntegration),
   expand (baseline + shape.1, baseline + shape.2) (proxyResidual history predictionIntegration))

private def heldOutBase (model : ObservationModel) (forcing : ForcingReport)
    (history : History) (nominal : Band) (error : ℚ) : Option Band :=
  match forcing.window with
  | none => some (expand nominal error)
  | some _ => do
    let forcingBand ← forcing.heldOut.enclosure
    let adjustment := affine forcingBand history.gain (-history.gain * model.heldForcing)
    return (nominal.1 + adjustment.1, nominal.2 + adjustment.2)

private def transportBounds (state : Band) (model : ObservationModel) (forcing : ForcingReport)
    (history : History) (nominal : Band × Band) (sharedState : Bool) : Option PropagatedBounds := do
  guard (forcing.inverse.mapped = model.inverseForcing ∧ forcing.heldOut.mapped = model.heldForcing)
  let inverseRadius ← forcing.inverse.error
  let predictionRadius ← forcing.heldOut.error
  let inverseError := |history.gain| * inverseRadius
  let predictionError := |history.gain| * predictionRadius
  let inverse := expand nominal.1 inverseError
  let basePrediction ← heldOutBase model forcing history nominal.2 predictionError
  let shift := (inverse.1 - history.uplift, inverse.2 - history.uplift)
  let readout := if sharedState then
    jointReadout history.uplift (affine state history.stateCoefficient 0) inverse basePrediction model.heldObservation
    else
      ((basePrediction.1 + shift.1, basePrediction.2 + shift.2),
        if forcing.window.isSome then
          intersect inverse (sharedProxyBand history.uplift basePrediction model.heldObservation)
        else none)
  return ⟨inverse, readout.1, shift, inverseError, predictionError, readout.2⟩

private theorem affine_contains_real (band : Band) (gain offset : ℚ) {value : ℝ}
    (within : value ∈ realBand band) :
    (gain : ℝ) * value + offset ∈ realBand (affine band gain offset) := by
  have lower : (band.1 : ℝ) ≤ value := within.1
  have upper : value ≤ (band.2 : ℝ) := within.2
  change _ ∈ Icc ((affine band gain offset).1 : ℝ) ((affine band gain offset).2 : ℝ)
  simp only [affine, mem_Icc, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_add]
  by_cases positive : 0 ≤ (gain : ℝ)
  · have lo := add_le_add_right (mul_le_mul_of_nonneg_left lower positive) (offset : ℝ)
    have hi := add_le_add_right (mul_le_mul_of_nonneg_left upper positive) (offset : ℝ)
    exact ⟨(min_le_left _ _).trans lo, hi.trans (le_max_right _ _)⟩
  · have nonpositive := le_of_not_ge positive
    have lo := add_le_add_right (mul_le_mul_of_nonpos_left upper nonpositive) (offset : ℝ)
    have hi := add_le_add_right (mul_le_mul_of_nonpos_left lower nonpositive) (offset : ℝ)
    exact ⟨(min_le_right _ _).trans lo, hi.trans (le_max_left _ _)⟩

private theorem subtract_error {nominal : Band} {radius : ℚ} {value delta : ℝ}
    (within : value + delta ∈ realBand nominal) (bounded : |delta| ≤ (radius : ℝ)) :
    value ∈ realBand (expand nominal radius) := by
  have lower : (nominal.1 : ℝ) ≤ value + delta := within.1
  have upper : value + delta ≤ (nominal.2 : ℝ) := within.2
  obtain ⟨shiftLo, shiftHi⟩ := abs_le.mp bounded
  change ((nominal.1 - radius : ℚ) : ℝ) ≤ value ∧ value ≤ ((nominal.2 + radius : ℚ) : ℝ)
  simp only [Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith only [lower, shiftHi], by linarith only [upper, shiftLo]⟩

private theorem add_interval {first second : Band} {value delta : ℝ}
    (within : value - delta ∈ realBand first) (shifted : delta ∈ realBand second) :
    value ∈ realBand (first.1 + second.1, first.2 + second.2) := by
  have lower : (first.1 : ℝ) ≤ value - delta := within.1
  have upper : value - delta ≤ (first.2 : ℝ) := within.2
  have shiftLo : (second.1 : ℝ) ≤ delta := shifted.1
  have shiftHi : delta ≤ (second.2 : ℝ) := shifted.2
  change ((first.1 + second.1 : ℚ) : ℝ) ≤ value ∧ value ≤ ((first.2 + second.2 : ℚ) : ℝ)
  simp only [Rat.cast_add]
  exact ⟨by linarith only [lower, shiftLo], by linarith only [upper, shiftHi]⟩

private theorem heldOutBase_contains {model : ObservationModel} {forcing : ForcingReport} {history : History}
    {nominal base : Band} {radius : ℚ}
    (accepted : heldOutBase model forcing history nominal (|history.gain| * radius) = some base)
    (center : forcing.heldOut.mapped = model.heldForcing)
    (recorded : forcing.heldOut.error = some radius)
    {forcingValue proxy : ℝ} (read : forcing.heldOut.Contains forcingValue)
    (within : proxy - (history.gain : ℝ) * (forcingValue - (model.heldForcing : ℝ)) ∈ realBand nominal) :
    proxy ∈ realBand base := by
  cases window : forcing.window with
  | none =>
    have published : expand nominal (|history.gain| * radius) = base :=
      Option.some.inj (by simpa only [heldOutBase, window] using accepted)
    rw [← published]
    have bounded := ForcingReadout.gain_error read recorded history.gain
    rw [center] at bounded
    apply subtract_error (delta := -((history.gain : ℝ) * (forcingValue - (model.heldForcing : ℝ))))
    · simpa only [sub_eq_add_neg] using within
    · simpa only [abs_neg] using bounded
  | some times =>
    obtain ⟨band, found, included⟩ := read.interval
    let adjustment := affine band history.gain (-history.gain * model.heldForcing)
    have published : (nominal.1 + adjustment.1, nominal.2 + adjustment.2) = base :=
      Option.some.inj (by simpa [heldOutBase, window, found, adjustment] using accepted)
    have adjusted := affine_contains_real band history.gain (-history.gain * model.heldForcing) included
    have actual : (history.gain : ℝ) * (forcingValue - (model.heldForcing : ℝ)) ∈ realBand adjustment := by
      rw [mul_sub, sub_eq_add_neg]
      simpa only [adjustment, Rat.cast_mul, Rat.cast_neg, neg_mul] using adjusted
    rw [← published]
    exact add_interval within actual

/-- The transport used by each world and age component keeps the fitted
    parameter inside its expanded interval and the withheld baseline inside
    its transported interval. Both reported numerical errors bound the true
    affine perturbations, including a signed gain and a non-centred window. -/
theorem transportBounds_numerical_sound {state : Band} {model : ObservationModel} {forcing : ForcingReport}
    {history : History} {nominal : Band × Band} {sharedState : Bool} {bounds : PropagatedBounds}
    (accepted : transportBounds state model forcing history nominal sharedState = some bounds)
    {fittedForcing withheldForcing : ℝ}
    (fitted : forcing.inverse.Contains fittedForcing) (withheld : forcing.heldOut.Contains withheldForcing) :
    let inverseShift := (history.gain : ℝ) * (fittedForcing - (model.inverseForcing : ℝ))
    let heldShift := (history.gain : ℝ) * (withheldForcing - (model.heldForcing : ℝ))
    |inverseShift| ≤ (bounds.inverseForcingError : ℝ) ∧ |heldShift| ≤ (bounds.predictionForcingError : ℝ) ∧
      (∀ p : ℝ, p + inverseShift ∈ realBand nominal.1 → p ∈ realBand bounds.inverse) ∧
      ∃ base, heldOutBase model forcing history nominal.2 bounds.predictionForcingError = some base ∧
        (∀ y : ℝ, y - heldShift ∈ realBand nominal.2 → y ∈ realBand base) ∧
        (sharedState = true →
          let joint := jointReadout history.uplift (affine state history.stateCoefficient 0)
            bounds.inverse base model.heldObservation
          bounds.prediction = joint.1 ∧ bounds.joint = joint.2) := by
  unfold transportBounds at accepted
  obtain ⟨passed, identity, rest⟩ := Option.bind_eq_some_iff.mp accepted
  have centered : forcing.inverse.mapped = model.inverseForcing ∧ forcing.heldOut.mapped = model.heldForcing := by
    by_contra different
    simp [guard, different] at identity
  obtain ⟨inverseRadius, inverseRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨heldRadius, heldRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨base, computed, output⟩ := Option.bind_eq_some_iff.mp rest
  have inverseError := ForcingReadout.gain_error fitted inverseRead history.gain
  have heldError := ForcingReadout.gain_error withheld heldRead history.gain
  rw [centered.1] at inverseError
  rw [centered.2] at heldError
  have published := Option.some.inj output
  rw [← published]
  refine ⟨inverseError, heldError, ?_, base, computed, ?_, ?_⟩
  · intro p within
    exact subtract_error within inverseError
  · intro y within
    exact heldOutBase_contains computed centered.2 heldRead withheld within
  · intro shared
    subst sharedState
    exact ⟨rfl, rfl⟩

structure ReadingResiduals (model : ObservationModel) (history : History)
    (inverseIntegration predictionIntegration : ℚ)
    (fittedForcing withheldForcing parameter ageState reading : ℝ) : Prop where
  fitted :
    |parameter + (history.stateCoefficient : ℝ) * ageState +
      (history.gain : ℝ) * (fittedForcing - (model.inverseForcing : ℝ)) - (fittedCenter model history : ℝ)| ≤
      (fittedResidual model history inverseIntegration : ℝ)
  withheld :
    |reading - (parameter + (history.stateCoefficient : ℝ) * ageState) -
      (history.gain : ℝ) * (withheldForcing - (model.heldForcing : ℝ)) - (proxyCenter model history : ℝ)| ≤
      (proxyResidual history predictionIntegration : ℝ)
  observed : reading ∈ realBand model.heldObservation

/-- A single real chronology state and a single real inverse parameter
    satisfy the registered affine readings and their declared residuals. -/
structure ReadingAgreement (state : Band) (model : ObservationModel) (history : History)
    (inverseIntegration predictionIntegration : ℚ)
    (fittedForcing withheldForcing parameter ageState reading : ℝ) : Prop extends
    ReadingResiduals model history inverseIntegration predictionIntegration
      fittedForcing withheldForcing parameter ageState reading where
  chronology : ageState ∈ realBand state

/-- A history satisfying both real readings at one state and inverse parameter
    cannot be discarded by the emitted shared-state projection. -/
theorem transportBounds_shared_sound {state : Band} {model : ObservationModel} {forcing : ForcingReport}
    {history : History} {invInt predInt : ℚ} {bounds : PropagatedBounds}
    (accepted : transportBounds state model forcing history (nominalBounds state model history invInt predInt)
      true = some bounds)
    {actualFit actualHeld parameter ageState reading : ℝ}
    (fitted : forcing.inverse.Contains actualFit) (held : forcing.heldOut.Contains actualHeld)
    (agreement : ReadingAgreement state model history invInt predInt actualFit actualHeld parameter ageState reading) :
    parameter ∈ realBand bounds.inverse ∧ reading ∈ realBand bounds.prediction ∧
      ∃ joint, bounds.joint = some joint ∧ parameter ∈ realBand joint := by
  obtain ⟨_, _, toInverse, base, _, toBase, projected⟩ := transportBounds_numerical_sound accepted fitted held
  let shape := affine state history.stateCoefficient 0
  let chronology : ℝ := (history.stateCoefficient : ℝ) * ageState
  let proxy : ℝ := reading - (parameter + chronology)
  let inverseShift := (history.gain : ℝ) * (actualFit - (model.inverseForcing : ℝ))
  let heldShift := (history.gain : ℝ) * (actualHeld - (model.heldForcing : ℝ))
  have chronologyFits : chronology ∈ realBand shape := by
    simpa only [chronology, shape, Rat.cast_zero, add_zero] using
      affine_contains_real state history.stateCoefficient 0 agreement.chronology
  have ordered : (shape.1 : ℝ) ≤ (shape.2 : ℝ) := chronologyFits.1.trans chronologyFits.2
  have left : (shape.1 : ℝ) ∈ realBand shape := ⟨le_rfl, ordered⟩
  have right : (shape.2 : ℝ) ∈ realBand shape := ⟨ordered, le_rfl⟩
  have fittedLower := (abs_le.mp agreement.fitted).1
  have fittedUpper := (abs_le.mp agreement.fitted).2
  have heldLower := (abs_le.mp agreement.withheld).1
  have heldUpper := (abs_le.mp agreement.withheld).2
  have fitAt (x : ℝ) (inside : x ∈ realBand shape) :
      (parameter + chronology - x) + inverseShift ∈ realBand
        (nominalBounds state model history invInt predInt).1 := by
    have lo : (shape.1 : ℝ) ≤ x := inside.1
    have hi : x ≤ (shape.2 : ℝ) := inside.2
    change (((fittedCenter model history - shape.2 - fittedResidual model history invInt : ℚ) : ℝ) ≤
      (parameter + chronology - x) + inverseShift) ∧
      ((parameter + chronology - x) + inverseShift ≤
        ((fittedCenter model history - shape.1 + fittedResidual model history invInt : ℚ) : ℝ))
    simp only [Rat.cast_sub, Rat.cast_add]
    change -(fittedResidual model history invInt : ℝ) ≤
      parameter + chronology + inverseShift - (fittedCenter model history : ℝ) at fittedLower
    change parameter + chronology + inverseShift - (fittedCenter model history : ℝ) ≤
      (fittedResidual model history invInt : ℝ) at fittedUpper
    exact ⟨by linarith only [fittedLower, hi], by linarith only [fittedUpper, lo]⟩
  have proxyAt (x : ℝ) (inside : x ∈ realBand shape) :
      (proxy + (history.uplift : ℝ) + x) - heldShift ∈ realBand
        (nominalBounds state model history invInt predInt).2 := by
    have lo : (shape.1 : ℝ) ≤ x := inside.1
    have hi : x ≤ (shape.2 : ℝ) := inside.2
    change (((history.uplift + proxyCenter model history + shape.1 - proxyResidual history predInt : ℚ) : ℝ) ≤
      (proxy + (history.uplift : ℝ) + x) - heldShift) ∧
      ((proxy + (history.uplift : ℝ) + x) - heldShift ≤
        ((history.uplift + proxyCenter model history + shape.2 + proxyResidual history predInt : ℚ) : ℝ))
    simp only [Rat.cast_sub, Rat.cast_add]
    change -(proxyResidual history predInt : ℝ) ≤ proxy - heldShift - (proxyCenter model history : ℝ) at heldLower
    change proxy - heldShift - (proxyCenter model history : ℝ) ≤ (proxyResidual history predInt : ℝ) at heldUpper
    exact ⟨by linarith only [heldLower, lo], by linarith only [heldUpper, hi]⟩
  have parameterFits : parameter ∈ realBand bounds.inverse := by
    apply toInverse
    have atState := fitAt chronology chronologyFits
    rwa [show parameter + chronology - chronology = parameter by ring] at atState
  have leftFitted := (toInverse _ (fitAt _ right)).1
  have rightFitted := (toInverse _ (fitAt _ left)).2
  have fitShared : parameter + chronology ∈ realBand (fittedSharedBand shape bounds.inverse) := by
    change (bounds.inverse.1 : ℝ) ≤ parameter + chronology - (shape.2 : ℝ) at leftFitted
    change parameter + chronology - (shape.1 : ℝ) ≤ (bounds.inverse.2 : ℝ) at rightFitted
    change ((bounds.inverse.1 + shape.2 : ℚ) : ℝ) ≤ parameter + chronology ∧
      parameter + chronology ≤ ((bounds.inverse.2 + shape.1 : ℚ) : ℝ)
    simp only [Rat.cast_add]
    exact ⟨by linarith only [leftFitted], by linarith only [rightFitted]⟩
  have leftProxy := (toBase _ (proxyAt _ left)).1
  have rightProxy := (toBase _ (proxyAt _ right)).2
  have proxyShared : proxy ∈ realBand (proxySharedBand history.uplift shape base) := by
    change (base.1 : ℝ) ≤ proxy + (history.uplift : ℝ) + (shape.1 : ℝ) at leftProxy
    change proxy + (history.uplift : ℝ) + (shape.2 : ℝ) ≤ (base.2 : ℝ) at rightProxy
    change ((base.1 - history.uplift - shape.1 : ℚ) : ℝ) ≤ proxy ∧
      proxy ≤ ((base.2 - history.uplift - shape.2 : ℚ) : ℝ)
    simp only [Rat.cast_sub]
    exact ⟨by linarith only [leftProxy], by linarith only [rightProxy]⟩
  have readBack : proxy + (parameter + chronology) = reading := by
    simp only [proxy, sub_add_cancel]
  have readingFits : proxy + (parameter + chronology) ∈ realBand model.heldObservation := by
    rw [readBack]
    exact agreement.observed
  obtain ⟨prediction, joint, survived, contains⟩ := jointReadout_real_sound
    history.uplift shape bounds.inverse base model.heldObservation chronologyFits fitShared proxyShared readingFits
  obtain ⟨predictionResult, jointResult⟩ := projected rfl
  rw [readBack] at prediction
  exact ⟨parameterFits, by simpa only [predictionResult] using prediction,
    joint, jointResult.trans survived, contains⟩

private theorem condition_preserves_real {domain : Band} {laws : Option (List Law)}
    {checked : Option Conditioning} {parameter : ℝ}
    (accepted : condition (some domain) laws = some checked) (inside : parameter ∈ realBand domain)
    (agreement : ∀ law ∈ laws.getD [], law.Agrees parameter) :
    (∀ result, checked = some result → result.compatible = true) ∧
      ∃ band, conditionedDomain (some domain) checked = some band ∧ parameter ∈ realBand band := by
  cases laws with
  | none =>
    have output : (none : Option Conditioning) = checked := Option.some.inj accepted
    subst checked
    exact ⟨by simp, domain, rfl, inside⟩
  | some roster =>
    change (ScientificChainDiscriminators.condition (some domain) roster).map some = some checked at accepted
    obtain ⟨result, calculated, output⟩ := Option.map_eq_some_iff.mp accepted
    subst checked
    obtain ⟨band, kept, compatible, included⟩ :=
      ScientificChainDiscriminators.condition_preserves calculated inside agreement
    refine ⟨?_, band, kept, included⟩
    intro other same
    have eq := Option.some.inj same
    simpa only [← eq] using compatible

/-- The published map preserves every real parameter that survives the
    registered readings, with either sign of the unit conversion. -/
theorem conditionedTarget_preserves {domain : Band} {laws : Option (List Law)}
    {checked : Option Conditioning} {parameter : ℝ} (targetMap : Band)
    (accepted : condition (some domain) laws = some checked) (inside : parameter ∈ realBand domain)
    (agreement : ∀ law ∈ laws.getD [], law.Agrees parameter) :
    (∀ result, checked = some result → result.compatible = true) ∧
      ∃ target, projectTarget (some domain) checked targetMap = some target ∧
        (targetMap.1 : ℝ) * parameter + targetMap.2 ∈ realBand target := by
  obtain ⟨compatible, band, kept, included⟩ := condition_preserves_real accepted inside agreement
  refine ⟨compatible, affine band targetMap.1 targetMap.2, ?_, affine_contains_real band _ _ included⟩
  simp [projectTarget, kept]

private def publishWorld (world : WorldInput) (targetMap : Band) (bounds : PropagatedBounds)
    (domain : Option Band) (compatible : Bool) : Option WorldReadout := do
  let checked ← condition (if compatible then domain else none) world.discriminators
  return ⟨world.name, world.history.name, bounds, compatible, projectTarget domain checked targetMap,
    world.exclusions, none, checked⟩

private def worldReadout (state : Band) (model : ObservationModel) (forcing : ForcingReport)
    (world : WorldInput) (targetMap : Band) (sharedState : Bool) :
    Option WorldReadout := do
  let history := world.history
  let bounds ← transportBounds state model forcing history (nominalBounds state model history 0 0) sharedState
  let jointlyConditioned := sharedState || forcing.window.isSome
  let domain := if jointlyConditioned then bounds.joint else some bounds.inverse
  let compatible := if jointlyConditioned then bounds.joint.isSome else overlap bounds.prediction model.heldObservation
  publishWorld world targetMap bounds domain compatible

theorem worldReadout_shared_sound {state : Band} {model : ObservationModel} {forcing : ForcingReport}
    {world : WorldInput} {targetMap : Band} {report : WorldReadout}
    (accepted : worldReadout state model forcing world targetMap true = some report)
    {actualFit actualHeld parameter ageState reading : ℝ}
    (fit : forcing.inverse.Contains actualFit) (held : forcing.heldOut.Contains actualHeld)
    (agreement : ReadingAgreement state model world.history 0 0 actualFit actualHeld parameter ageState reading)
    (discriminators : ∀ law ∈ world.discriminators.getD [], law.Agrees parameter) :
    report.survives = true ∧
      ∃ target, report.target = some target ∧ (targetMap.1 : ℝ) * parameter + targetMap.2 ∈ realBand target := by
  unfold worldReadout at accepted
  obtain ⟨bounds, transported, result⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, joint, compatible, survives⟩ := transportBounds_shared_sound transported fit held agreement
  have published : publishWorld world targetMap bounds (some joint) true = some report := by
    simpa [compatible] using result
  unfold publishWorld at published
  obtain ⟨checked, conditioned, output⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨retained, target, projected, inside⟩ := conditionedTarget_preserves targetMap conditioned survives discriminators
  rw [← Option.some.inj output]
  refine ⟨?_, target, projected, inside⟩
  cases checked with
  | none => rfl
  | some row => exact retained row rfl

structure ComponentProjection where
  ageMode : String
  ageSupport : Band
  stateSupport : Band
  posteriorWeight : ℚ
  target : Option Band
  deriving DecidableEq

structure ComponentReadout where
  name : String
  history : String
  ageMeanEnclosure : Band
  mass : ℚ
  bounds : PropagatedBounds
  projection : Option ComponentProjection
  conditioning : Option Conditioning
  deriving DecidableEq

private def componentState (component : ScientificChainContinuousAge.UQComponent) : Band :=
  ScientificChainContinuousAge.asBand (SciCert.UQ.HistoricalUQ.stateEnclosure component)

private theorem componentState_contains (component : ScientificChainContinuousAge.UQComponent) {age : ℝ}
    (inside : age ∈ realBand (ScientificChainContinuousAge.asBand component.ageInterval)) :
    (component.state.slope : ℝ) * age + component.state.intercept ∈ realBand (componentState component) := by
  simpa [componentState, ScientificChainContinuousAge.asBand, SciCert.UQ.HistoricalUQ.stateEnclosure,
    SciCert.UQ.HistoricalUQ.affineEnclosure, affine] using
    affine_contains_real (ScientificChainContinuousAge.asBand component.ageInterval)
      component.state.slope component.state.intercept inside

private def componentReadout (law : ScientificChainContinuousAge.Law)
    (component : ScientificChainContinuousAge.UQComponent) (world : WorldInput)
    (model : ObservationModel) (forcing : ForcingReport) (targetMap : Band)
    (expectedInverse expectedPrediction : Band) (sharedState continuousTarget : Bool) : Option ComponentReadout := do
  let state := componentState component
  let nominal := nominalBounds state model world.history law.integration.inverse law.integration.prediction
  guard (world.history.name = component.historyId ∧ expectedInverse = nominal.1 ∧ expectedPrediction = nominal.2)
  let bounds ← transportBounds state model forcing world.history nominal sharedState
  let checked ← condition bounds.joint (if continuousTarget then world.discriminators else none)
  let mass := SciCert.UQ.HistoricalUQ.unnormalizedMass component
  let ageMean := SciCert.UQ.HistoricalUQ.ageNumerator component / mass
  let projection : Option ComponentProjection := if continuousTarget then
    some ⟨component.ageModeId, ScientificChainContinuousAge.asBand component.ageInterval, state,
      mass / law.totalMass, projectTarget bounds.joint checked targetMap⟩
    else none
  return ⟨component.componentId, world.history.name, expand (ageMean, ageMean) law.integration.age,
    mass, bounds, projection, checked⟩

/-- At any real age in the original component, the same affine chronology
    state feeds both readings and all discriminator responses constrain one parameter. -/
theorem componentReadout_shared_sound {law : ScientificChainContinuousAge.Law}
    {component : ScientificChainContinuousAge.UQComponent} {world : WorldInput}
    {model : ObservationModel} {forcing : ForcingReport} {targetMap expectedInverse expectedPrediction : Band}
    {report : ComponentReadout}
    (accepted : componentReadout law component world model forcing targetMap expectedInverse expectedPrediction
      true true = some report)
    {actualFit actualHeld parameter age reading : ℝ}
    (atAge : age ∈ realBand (ScientificChainContinuousAge.asBand component.ageInterval))
    (fit : forcing.inverse.Contains actualFit) (held : forcing.heldOut.Contains actualHeld)
    (residuals : ReadingResiduals model world.history law.integration.inverse law.integration.prediction
      actualFit actualHeld parameter ((component.state.slope : ℝ) * age + component.state.intercept) reading)
    (discriminators : ∀ law ∈ world.discriminators.getD [], law.Agrees parameter) :
    report.history = world.history.name ∧
      ∃ joint target, report.bounds.joint = some joint ∧
        report.projection.bind ComponentProjection.target = some target ∧
        (targetMap.1 : ℝ) * parameter + targetMap.2 ∈ realBand target := by
  unfold componentReadout at accepted
  obtain ⟨_, _, transportedResult⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, transported, conditionedResult⟩ := Option.bind_eq_some_iff.mp transportedResult
  obtain ⟨checked, conditioned, output⟩ := Option.bind_eq_some_iff.mp conditionedResult
  have agreement : ReadingAgreement (componentState component) model world.history law.integration.inverse
      law.integration.prediction actualFit actualHeld parameter
      ((component.state.slope : ℝ) * age + component.state.intercept) reading :=
    { toReadingResiduals := residuals
      chronology := componentState_contains component atAge }
  obtain ⟨_, _, joint, within, survives⟩ := transportBounds_shared_sound transported fit held agreement
  have applied : condition (some joint) world.discriminators = some checked := by
    simpa [within] using conditioned
  obtain ⟨_, target, projected, included⟩ := conditionedTarget_preserves targetMap applied survives discriminators
  rw [← Option.some.inj output]
  refine ⟨rfl, joint, target, within, ?_, included⟩
  change projectTarget bounds.joint checked targetMap = some target
  simpa only [within] using projected

private structure ComponentInput where
  component : ScientificChainContinuousAge.UQComponent
  world : WorldInput
  inverse : Band
  prediction : Band

private structure ContinuousInputs where
  law : ScientificChainContinuousAge.Law
  rows : List ComponentInput
  claimedCoverage : ℚ

private def readContinuousInputs (source : Fields) (worlds : List WorldInput) : Option (Option ContinuousInputs) := do
  let some reference := field? source "continuous_reference" | return none
  let law ← ScientificChainContinuousAge.readLaw (worlds.map (fun world => world.history.name)) reference
  let ids := law.components.map SciCert.UQ.HistoricalUQ.Component.componentId
  let claim ← objectField source "continuous_claim"
  let retained ← array? text? (← field? claim "retained_components")
  guard (retained = ids.stableSort (· ≤ ·))
  let inverseClaims ← object? ids (← field? claim "inverse_enclosures")
  let predictionClaims ← object? ids (← field? claim "prediction_enclosures")
  let rows ← law.components.mapM fun component => do
    let world ← worlds.find? (fun world => world.history.name == component.historyId)
    let inverse ← declaredBand (← field? inverseClaims component.componentId)
    let prediction ← declaredBand (← field? predictionClaims component.componentId)
    return (⟨component, world, inverse, prediction⟩ : ComponentInput)
  let coverage ← rationalField claim "model_conditional_coverage"
  return some ⟨law, rows, coverage⟩

private def ComponentInput.evaluate (input : ComponentInput) (law : ScientificChainContinuousAge.Law)
    (model : ObservationModel) (forcing : ForcingReport) (targetMap : Band) (sharedState continuousTarget : Bool) :
    Option (ComponentReadout × ℚ) :=
  (componentReadout law input.component input.world model forcing targetMap input.inverse input.prediction
    sharedState continuousTarget).map fun row =>
      let mass := if input.inverse.1 ≤ input.world.history.uplift ∧ input.world.history.uplift ≤ input.inverse.2
        then row.mass else 0
      (row, mass)

private def computeComponents (inputs : Option ContinuousInputs) (model : ObservationModel) (forcing : ForcingReport)
    (targetMap : Band) (sharedState continuousTarget : Bool) : Option (List ComponentReadout) := do
  let some age := inputs | return []
  let rows ← age.rows.mapM fun row => row.evaluate age.law model forcing targetMap sharedState continuousTarget
  if age.claimedCoverage = (rows.map Prod.snd).sum / age.law.totalMass then
    return (rows.map Prod.fst).stableSort (fun a b => a.name ≤ b.name)
  else none

private theorem computeComponents_member {input : ContinuousInputs} {model : ObservationModel}
    {forcing : ForcingReport} {targetMap : Band} {sharedState continuousTarget : Bool}
    {report : List ComponentReadout}
    (accepted : computeComponents (some input) model forcing targetMap sharedState continuousTarget = some report)
    {row : ComponentInput} (registered : row ∈ input.rows) :
    ∃ found ∈ report,
      componentReadout input.law row.component row.world model forcing targetMap row.inverse row.prediction
        sharedState continuousTarget = some found := by
  unfold computeComponents at accepted
  obtain ⟨rows, checked, published⟩ := Option.bind_eq_some_iff.mp accepted
  split at published
  · have exactRows := Option.some.inj published
    obtain ⟨piece, included, produced⟩ := mapM_contains checked registered
    unfold ComponentInput.evaluate at produced
    obtain ⟨found, evaluated, same⟩ := Option.map_eq_some_iff.mp produced
    refine ⟨found, ?_, evaluated⟩
    rw [← exactRows, List.stableSort_eq_mergeSort, List.mem_mergeSort]
    exact List.mem_map.mpr ⟨piece, included, congrArg Prod.fst same.symm⟩
  · simp at published

private def componentWorld (world : WorldInput) (components : List ComponentReadout) : Option WorldReadout := do
  let matching := components.filter fun row => row.history == world.history.name
  let rows := matching.map ComponentReadout.bounds
  let first ← rows.head?
  let inverse ← bandHull (rows.map PropagatedBounds.inverse)
  let prediction ← bandHull (rows.map PropagatedBounds.prediction)
  let shift ← bandHull (rows.map PropagatedBounds.shift)
  let targets := matching.filterMap fun row => row.projection.bind ComponentProjection.target
  let intervals := AffineProjection.normalize targets
  let joint := bandHull (rows.filterMap PropagatedBounds.joint)
  let bounds : PropagatedBounds := ⟨inverse, prediction, shift, first.inverseForcingError,
    first.predictionForcingError, joint⟩
  let checked : Option Conditioning := if world.discriminators.isSome then
    some ⟨[], bandHull (matching.filterMap fun row => row.conditioning.bind Conditioning.domain), !intervals.isEmpty⟩
    else none
  return ⟨world.name, world.history.name, bounds, joint.isSome, bandHull intervals,
    world.exclusions, some intervals, checked⟩

private theorem bandHull_isSome_of_member {bounds : List Band} {band : Band} (present : band ∈ bounds) :
    (bandHull bounds).isSome = true := by
  cases bounds with
  | nil => simp at present
  | cons first rest => rfl

/-- A projected continuous component contributes to its world's exact union
    and makes the world eligible for the final union. -/
theorem componentWorld_preserves {world : WorldInput} {components : List ComponentReadout} {reported : WorldReadout}
    (accepted : componentWorld world components = some reported)
    {component : ComponentReadout} (registered : component ∈ components) (sameHistory : component.history = world.history.name)
    {joint target : Band} (fitted : component.bounds.joint = some joint)
    (projected : component.projection.bind ComponentProjection.target = some target)
    {value : ℝ} (inside : value ∈ realBand target) :
    reported.survives = true ∧ AffineProjection.covers value (reported.targetIntervals.getD []) := by
  unfold componentWorld at accepted
  obtain ⟨first, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨inverse, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨prediction, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨shift, _, output⟩ := Option.bind_eq_some_iff.mp checked
  rw [← Option.some.inj output]
  let matching := components.filter fun row => row.history == world.history.name
  let targets := matching.filterMap fun row => row.projection.bind ComponentProjection.target
  let intervals := AffineProjection.normalize targets
  have present : component ∈ matching :=
    List.mem_filter.mpr ⟨registered, by simp [sameHistory]⟩
  have collected : target ∈ targets := List.mem_filterMap.mpr ⟨component, present, projected⟩
  have covers : AffineProjection.covers value intervals :=
    (AffineProjection.covers_normalize value targets).mpr
      ((AffineProjection.covers_iff_member value targets).mpr ⟨target, collected, inside⟩)
  have jointPresent : joint ∈ (matching.map ComponentReadout.bounds).filterMap PropagatedBounds.joint :=
    List.mem_filterMap.mpr ⟨component.bounds, List.mem_map.mpr ⟨component, present, rfl⟩, fitted⟩
  have openJoint := bandHull_isSome_of_member jointPresent
  have nonempty : intervals.isEmpty = false := by
    cases equation : intervals with
    | nil => simp [equation, AffineProjection.covers] at covers
    | cons first rest => rfl
  refine ⟨?_, covers⟩
  cases selected : world.discriminators with
  | none => simpa [WorldReadout.survives, selected, matching] using openJoint
  | some laws =>
    have supported : (!intervals.isEmpty) = true := by simp [nonempty]
    simpa [WorldReadout.survives, selected, intervals, targets, matching] using supported

private def dimension (row : Fields) : Option (List Int) := do
  let parts ← array? (fun | .integer n => some n | _ => none) (← field? row "dimension")
  guard (parts.length = 7)
  return parts

structure TargetReadout where
  targetId : String
  method : String
  worlds : List WorldReadout
  components : List ComponentReadout
  retained : List String
  intervals : List Band
  enclosure : Option Band
  useful : Bool
  unresolvedDiscriminators : List String
  discriminatorMethod : Option String
  deriving DecidableEq

private def inputTargetBands (continuousTarget : Bool) (retained : List WorldReadout) : List Band :=
  if continuousTarget then retained.flatMap (fun world => world.targetIntervals.getD [])
  else retained.filterMap WorldReadout.target

private def retainedTargets (continuousTarget : Bool) (worlds : List WorldReadout) : List Band :=
  AffineProjection.normalize (inputTargetBands continuousTarget (worlds.filter WorldReadout.survives))

/-- Merging closed intervals preserves the target union of the retained
    finite worlds or the retained continuous age components. -/
theorem retainedTargets_preserves (continuousTarget : Bool) (worlds : List WorldReadout)
    {world : WorldReadout} {target : ℝ}
    (registered : world ∈ worlds) (retained : world.survives = true)
    (source : AffineProjection.covers target (inputTargetBands continuousTarget [world])) :
    AffineProjection.covers target (retainedTargets continuousTarget worlds) := by
  have used : world ∈ worlds.filter WorldReadout.survives := List.mem_filter.mpr ⟨registered, retained⟩
  have contributes : ∀ band ∈ inputTargetBands continuousTarget [world],
      band ∈ inputTargetBands continuousTarget (worlds.filter WorldReadout.survives) := by
    intro band present
    cases continuousTarget
    · unfold inputTargetBands at present ⊢
      obtain ⟨row, member, found⟩ := List.mem_filterMap.mp present
      have same : row = world := by simpa using member
      subst row
      exact List.mem_filterMap.mpr ⟨world, used, found⟩
    · unfold inputTargetBands at present ⊢
      obtain ⟨row, member, found⟩ := List.mem_flatMap.mp present
      have same : row = world := by simpa using member
      subst row
      exact List.mem_flatMap.mpr ⟨world, used, found⟩
  obtain ⟨band, member, inside⟩ := (AffineProjection.covers_iff_member target _).mp source
  unfold retainedTargets
  rw [AffineProjection.covers_normalize, AffineProjection.covers_iff_member]
  exact ⟨band, contributes band member, inside⟩

theorem continuousTarget_union_preserves {world : WorldInput} {components : List ComponentReadout}
    {reported : WorldReadout} {worlds : List WorldReadout}
    (accepted : componentWorld world components = some reported) (published : reported ∈ worlds)
    {component : ComponentReadout} (registered : component ∈ components) (sameHistory : component.history = world.history.name)
    {joint target : Band} (fitted : component.bounds.joint = some joint)
    (projected : component.projection.bind ComponentProjection.target = some target)
    {value : ℝ} (inside : value ∈ realBand target) :
    AffineProjection.covers value (retainedTargets true worlds) := by
  obtain ⟨survives, localCover⟩ := componentWorld_preserves accepted registered sameHistory fitted projected inside
  apply retainedTargets_preserves true worlds published survives
  simpa [inputTargetBands] using localCover

private structure TargetInputs where
  targetId : String
  method : String
  maximumWidth : ℚ
  targetMap : Band
  state : Band
  model : ObservationModel
  worlds : List WorldInput
  selected : Bool
  continuous : Option ContinuousInputs

private def TargetInputs.isContinuous (inputs : TargetInputs) : Bool :=
  inputs.method == continuousForcingMethod

private def TargetInputs.usesSharedState (inputs : TargetInputs) : Bool :=
  inputs.isContinuous || inputs.method == sharedForcingMethod

private def readTargetInputs (source : Fields) : Option TargetInputs := do
  let request ← objectField source "request"
  let method ← forcingMethod (← field? request "forcing_propagation")
  let targetId ← textField request "target_id"
  let maximumWidth ← nonnegative request "maximum_useful_width"
  let maps ← objectField source "scale_maps"
  let targetMap ← objectField maps "inverse_target"
  literal? targetId (← field? targetMap "target_id")
  let scale ← rationalField targetMap "scale"
  let offset ← rationalField targetMap "offset"
  guard (scale ≠ 0)
  let identification ← objectField source "historical_identification"
  let target ← objectField (← objectField identification "model") "target"
  literal? targetId (← field? target "target_id")
  let mapDimension ← dimension targetMap
  let targetDimension ← dimension target
  guard (mapDimension = targetDimension)
  let chartScale ← rationalField target "unit_scale"
  let chartOffset ← rationalField target "unit_offset"
  guard (0 < chartScale)
  let chart := (chartScale, chartOffset)
  let history ← objectField identification "historical_uq"
  literal? "scicert-historical-uq/0.1" (← field? history "format")
  let state ← stateAnalysis history
  let model ← decodeObservationModel history
  let histories ← array? decodeHistory (← field? history "histories")
  let names := histories.map History.name
  guard (names.Nodup ∧ 2 ≤ names.length ∧ names.length ≤ 64)
  let observations ← array? (readDiscriminator chart) (← field? identification "discriminating_observations")
  guard ((observations.map Prod.fst).Nodup ∧ 0 < observations.length ∧ observations.length ≤ 64)
  let worldRows ← array? fields? (← field? identification "worlds")
  guard (worldRows.length = histories.length)
  let worldNames ← worldRows.mapM (fun row => textField row "world_id")
  guard worldNames.Nodup
  let selected ← ScientificChainDiscriminators.select request maps worldNames
  let worldInputs ← worldRows.mapM fun row => do
    let name ← textField row "world_id"
    let historyId ← textField row "history_id"
    let law ← histories.find? (fun entry => entry.name == historyId)
    let displayTarget ← rationalField row "target_value"
    guard (chartScale * displayTarget + chartOffset = scale * law.uplift + offset)
    let exclusions ← nominalExclusions chart observations row
    let discriminators : Option (List Law) ← match selected with
      | none => some none
      | some roster => do
        let raw ← field? roster name
        let laws ← ScientificChainDiscriminators.readLaws raw row observations chart law.uplift
        pure (some laws)
    return (⟨name, law, exclusions, discriminators⟩ : WorldInput)
  guard (List.Perm (worldInputs.map (fun world => world.history.name)) names)
  let continuous ← readContinuousInputs history worldInputs
  return ⟨targetId, method, maximumWidth, (scale, offset), state, model, worldInputs, selected.isSome, continuous⟩

private def assembleTarget (inputs : TargetInputs) (components : List ComponentReadout)
    (worlds : List WorldReadout) : TargetReadout :=
  let ordered := worlds.stableSort (fun a b => a.name ≤ b.name)
  let retained := ordered.filter WorldReadout.survives
  let intervals := retainedTargets inputs.isContinuous ordered
  let enclosure := bandHull intervals
  let useful := match enclosure with
    | none => false
    | some band => decide (band.2 - band.1 ≤ inputs.maximumWidth)
  let obligations := if inputs.selected then [] else
    ((retained.flatMap WorldReadout.nominalExclusions).eraseDups).stableSort (· ≤ ·)
  let discriminatorMethod := if inputs.selected then some ScientificChainDiscriminators.method else none
  ⟨inputs.targetId, inputs.method, ordered, components, retained.map WorldReadout.name, intervals, enclosure, useful,
    obligations, discriminatorMethod⟩

private def TargetInputs.runWorld (inputs : TargetInputs) (forcing : ForcingReport)
    (components : List ComponentReadout) (world : WorldInput) : Option WorldReadout :=
  if inputs.isContinuous then componentWorld world components
  else worldReadout inputs.state inputs.model forcing world inputs.targetMap inputs.usesSharedState

private def runTarget (inputs : TargetInputs) (forcing : ForcingReport) : Option TargetReadout := do
  let components ← computeComponents inputs.continuous inputs.model forcing inputs.targetMap
    inputs.usesSharedState inputs.isContinuous
  let worlds ← inputs.worlds.mapM (inputs.runWorld forcing components)
  return assembleTarget inputs components worlds

private def reconstructTarget (source : Fields) (forcing : ForcingReport) : Option TargetReadout := do
  let inputs ← readTargetInputs source
  runTarget inputs forcing

private def TargetInputs.Admits (inputs : TargetInputs) (fitted held parameter : ℝ) : Prop :=
  if inputs.isContinuous then
    ∃ ageInputs, inputs.continuous = some ageInputs ∧
      ∃ row ∈ ageInputs.rows, row.world ∈ inputs.worlds ∧
        ∃ age reading : ℝ, age ∈ realBand (ScientificChainContinuousAge.asBand row.component.ageInterval) ∧
          ReadingResiduals inputs.model row.world.history ageInputs.law.integration.inverse
            ageInputs.law.integration.prediction fitted held parameter
            ((row.component.state.slope : ℝ) * age + row.component.state.intercept) reading ∧
          ∀ law ∈ row.world.discriminators.getD [], law.Agrees parameter
  else
    ∃ world ∈ inputs.worlds, ∃ chronology reading : ℝ,
      ReadingAgreement inputs.state inputs.model world.history 0 0 fitted held parameter chronology reading ∧
        ∀ law ∈ world.discriminators.getD [], law.Agrees parameter

/-- The value of the original target map on a compatible shared-state or
    continuous history. Admissibility uses the original model's residual
    premises and a single inverse parameter for all readings. -/
def SharedTargetRealizes (source : Fields) (fitted held target : ℝ) : Prop :=
  ∃ inputs, readTargetInputs source = some inputs ∧ inputs.usesSharedState = true ∧
    ∃ parameter : ℝ, inputs.Admits fitted held parameter ∧
      target = (inputs.targetMap.1 : ℝ) * parameter + inputs.targetMap.2

private theorem runTarget_shared_sound {inputs : TargetInputs} {forcing : ForcingReport} {report : TargetReadout}
    (accepted : runTarget inputs forcing = some report) (shared : inputs.usesSharedState = true)
    {fitted held parameter : ℝ} (fit : forcing.inverse.Contains fitted) (confirm : forcing.heldOut.Contains held)
    (admitted : inputs.Admits fitted held parameter) :
    AffineProjection.covers ((inputs.targetMap.1 : ℝ) * parameter + inputs.targetMap.2) report.intervals := by
  unfold runTarget at accepted
  obtain ⟨components, replayedComponents, reportedWorlds⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨worlds, replayedWorlds, published⟩ := Option.bind_eq_some_iff.mp reportedWorlds
  rw [← Option.some.inj published]
  let ordered := worlds.stableSort (fun a b => a.name ≤ b.name)
  let target : ℝ := (inputs.targetMap.1 : ℝ) * parameter + inputs.targetMap.2
  change AffineProjection.covers target (retainedTargets inputs.isContinuous ordered)
  cases method : inputs.isContinuous with
  | false =>
    have registered : ∃ world ∈ inputs.worlds, ∃ chronology reading : ℝ,
        ReadingAgreement inputs.state inputs.model world.history 0 0 fitted held parameter chronology reading ∧
          ∀ law ∈ world.discriminators.getD [], law.Agrees parameter := by
      simpa [TargetInputs.Admits, method] using admitted
    obtain ⟨world, member, chronology, reading, agrees, laws⟩ := registered
    obtain ⟨found, emitted, checked⟩ := mapM_contains replayedWorlds member
    have checkedShared : worldReadout inputs.state inputs.model forcing world inputs.targetMap true = some found := by
      simpa [TargetInputs.runWorld, method, shared] using checked
    obtain ⟨survives, interval, projected, inside⟩ :=
      worldReadout_shared_sound checkedShared fit confirm agrees laws
    have orderedMember : found ∈ ordered := by
      simpa only [ordered, List.stableSort_eq_mergeSort, List.mem_mergeSort] using emitted
    have component : AffineProjection.covers target (inputTargetBands false [found]) := by
      refine (AffineProjection.covers_iff_member target _).mpr ⟨interval, ?_, inside⟩
      change interval ∈ [found].filterMap WorldReadout.target
      exact List.mem_filterMap.mpr ⟨found, by simp, projected⟩
    simpa only [method] using retainedTargets_preserves false ordered orderedMember survives component
  | true =>
    have registered : ∃ ageInputs, inputs.continuous = some ageInputs ∧
        ∃ row ∈ ageInputs.rows, row.world ∈ inputs.worlds ∧
          ∃ age reading : ℝ, age ∈ realBand (ScientificChainContinuousAge.asBand row.component.ageInterval) ∧
            ReadingResiduals inputs.model row.world.history ageInputs.law.integration.inverse
              ageInputs.law.integration.prediction fitted held parameter
              ((row.component.state.slope : ℝ) * age + row.component.state.intercept) reading ∧
            ∀ law ∈ row.world.discriminators.getD [], law.Agrees parameter := by
      simpa [TargetInputs.Admits, method] using admitted
    obtain ⟨ageInputs, selected, row, registeredRow, worldMember, age, reading, atAge, agrees, laws⟩ := registered
    have compiled : computeComponents (some ageInputs) inputs.model forcing inputs.targetMap
        true true = some components := by
      simpa only [selected, shared, method] using replayedComponents
    obtain ⟨component, member, calculated⟩ := computeComponents_member compiled registeredRow
    obtain ⟨sameHistory, joint, interval, compatible, projected, inside⟩ :=
      componentReadout_shared_sound calculated atAge fit confirm agrees laws
    obtain ⟨found, emitted, checked⟩ := mapM_contains replayedWorlds worldMember
    have included : componentWorld row.world components = some found := by
      simpa [TargetInputs.runWorld, method] using checked
    have orderedMember : found ∈ ordered := by
      simpa only [ordered, List.stableSort_eq_mergeSort, List.mem_mergeSort] using emitted
    simpa only [method] using
      continuousTarget_union_preserves included orderedMember member sameHistory compatible projected inside

theorem reconstructTarget_shared_sound {source : Fields} {forcing : ForcingReport} {report : TargetReadout}
    (accepted : reconstructTarget source forcing = some report) {fitted held target : ℝ}
    (fit : forcing.inverse.Contains fitted) (confirm : forcing.heldOut.Contains held)
    (admitted : SharedTargetRealizes source fitted held target) :
    AffineProjection.covers target report.intervals := by
  unfold reconstructTarget at accepted
  obtain ⟨inputs, decoded, ran⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨original, parsed, shared, parameter, world, rfl⟩ := admitted
  have same := Option.some.inj (parsed.symm.trans decoded)
  subst original
  exact runTarget_shared_sound ran shared fit confirm world

def OriginalTargetMethod (source : Fields) (method : String) : Prop :=
  ∃ inputs, readTargetInputs source = some inputs ∧ inputs.method = method

private theorem reconstructTarget_method {source : Fields} {forcing : ForcingReport} {report : TargetReadout}
    (accepted : reconstructTarget source forcing = some report) : OriginalTargetMethod source report.method := by
  unfold reconstructTarget at accepted
  obtain ⟨inputs, decoded, ran⟩ := Option.bind_eq_some_iff.mp accepted
  unfold runTarget at ran
  obtain ⟨components, _, pending⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨worlds, _, published⟩ := Option.bind_eq_some_iff.mp pending
  exact ⟨inputs, decoded, congrArg TargetReadout.method (Option.some.inj published)⟩

structure Report where
  input : ScientificChainForcing.Report
  target : Option TargetReadout
  deriving DecidableEq

private def allowUnpropagatedTarget (value : Value) : Option Unit := do
  let source ← fields? value
  let request ← objectField source "request"
  let maps ← objectField source "scale_maps"
  guard ((field? request "discriminator_propagation").isNone ∧ (field? maps "discriminators").isNone)

private def targetReadout (value : Value) (input : ScientificChainForcing.Report) : Option (Option TargetReadout) :=
  if input.forcing.inverse.error.isSome then
    if input.forcing.heldOut.error.isSome then
      (fields? value).bind fun source => (reconstructTarget source input.forcing).map some
    else none
  else (allowUnpropagatedTarget value).map fun _ => none

def reconstruct (value : Value) (materials : Materials) (limits : Limits) : Option Report := do
  let input ← ScientificChainForcing.reconstruct value materials limits
  let target ← targetReadout value input
  return ⟨input, target⟩

def replay (source : List UInt8) (materials : Materials) (limits : Limits) : Option Report :=
  decodeBytes (fun value => reconstruct value materials limits) source limits

theorem source_decoded {source materials limits report} (checked : replay source materials limits = some report) :
    ∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
      reconstruct value materials limits = some report :=
  decodeBytes_sound checked

def OriginalTrajectoryEvidence (source : List UInt8) (limits : Limits) (report : Report) : Prop :=
  ∃ value fields, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
    fields? value = some fields ∧ OriginalTrajectory fields report.input.forcing

theorem reconstruct_trajectory_sound {source materials limits report value}
    (decoded : Grammar.ByteDocument source value) (bounded : Grammar.Admissible limits source value)
    (reconstructed : reconstruct value materials limits = some report) :
    OriginalTrajectoryEvidence source limits report := by
  unfold reconstruct at reconstructed
  obtain ⟨input, accepted, readout⟩ := Option.bind_eq_some_iff.mp reconstructed
  obtain ⟨target, _, result⟩ := Option.bind_eq_some_iff.mp readout
  have same := congrArg Report.input (Option.some.inj result)
  obtain ⟨fields, parsed, enclosed⟩ := ScientificChainForcing.reconstruct_trajectory accepted
  exact ⟨value, fields, decoded, bounded, parsed, same ▸ enclosed⟩

theorem replay_trajectory_sound {source materials limits report} (checked : replay source materials limits = some report) :
    OriginalTrajectoryEvidence source limits report := by
  obtain ⟨_, decoded, bounded, reconstructed⟩ := source_decoded checked
  exact reconstruct_trajectory_sound decoded bounded reconstructed

/-- The byte-bound outer target claim uses only actual values of one
    trajectory and the original registered histories and residuals. -/
def OriginalTargetEvidence (source : List UInt8) (limits : Limits) (report : Report) : Prop :=
  ∃ value fields, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
    fields? value = some fields ∧
    ∀ target, report.target = some target → OriginalTargetMethod fields target.method ∧
      ∃ original scale offset, OriginalForcingLaw fields original scale offset ∧
        ∀ (solution : ℝ → RealPoint), original.Follows solution →
          dist original.initialPoint.real (solution (original.initialTime : ℝ)) ≤ (original.initialError : ℝ) →
          ∀ fitted held value, report.input.forcing.Reads scale offset solution fitted held →
            SharedTargetRealizes fields fitted held value → AffineProjection.covers value target.intervals

theorem reconstruct_target_sound {source materials limits report value}
    (decoded : Grammar.ByteDocument source value) (bounded : Grammar.Admissible limits source value)
    (replayed : reconstruct value materials limits = some report) :
    OriginalTargetEvidence source limits report := by
  unfold reconstruct at replayed
  obtain ⟨input, reconstructed, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨computed, shown, published⟩ := Option.bind_eq_some_iff.mp remaining
  rw [← Option.some.inj published]
  obtain ⟨fields, recorded, trajectory⟩ := ScientificChainForcing.reconstruct_trajectory reconstructed
  refine ⟨value, fields, decoded, bounded, recorded, ?_⟩
  intro target selected
  change computed = some target at selected
  subst computed
  unfold targetReadout at shown
  split at shown <;> rename_i fittedRecorded
  · split at shown <;> rename_i heldRecorded
    · obtain ⟨targetFields, named, mapped⟩ := Option.bind_eq_some_iff.mp shown
      have same := Option.some.inj (named.symm.trans recorded)
      subst targetFields
      obtain ⟨computed, emitted, equation⟩ := Option.map_eq_some_iff.mp mapped
      have exactTarget := Option.some.inj equation
      subst computed
      obtain ⟨original, scale, offset, registered, read⟩ :=
        OriginalTrajectory.contains_readings trajectory fittedRecorded heldRecorded
      refine ⟨reconstructTarget_method emitted, original, scale, offset, registered, ?_⟩
      intro solution follows initial fitted held output chosen admitted
      obtain ⟨fit, confirm⟩ := read solution follows initial fitted held chosen
      exact reconstructTarget_shared_sound emitted fit confirm admitted
    · simp at shown
  · obtain ⟨_, _, contradiction⟩ := Option.map_eq_some_iff.mp shown
    simp at contradiction

theorem replay_target_sound {source materials limits report} (checked : replay source materials limits = some report) :
    OriginalTargetEvidence source limits report := by
  obtain ⟨_, decoded, bounded, reconstructed⟩ := source_decoded checked
  exact reconstruct_target_sound decoded bounded reconstructed

#print axioms sharedProxyBand_necessary
#print axioms shared_state_projection_necessary
#print axioms source_decoded
#print axioms jointReadout_real_sound
#print axioms transportBounds_numerical_sound
#print axioms transportBounds_shared_sound
#print axioms conditionedTarget_preserves
#print axioms worldReadout_shared_sound
#print axioms componentReadout_shared_sound
#print axioms retainedTargets_preserves
#print axioms continuousTarget_union_preserves
#print axioms replay_trajectory_sound
#print axioms reconstruct_trajectory_sound
#print axioms reconstructTarget_shared_sound
#print axioms replay_target_sound
#print axioms reconstruct_target_sound
end SciCert.Statistics.ScientificChainTarget
