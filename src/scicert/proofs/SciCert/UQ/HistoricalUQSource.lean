import SciCert.UQ.HistoricalUQ

/-! Strict original-byte decoding for the bounded canonical base two-history
and continuous two-history/four-component historical-UQ certificates. Every
source field is consumed. Other host-valid historical certificates and arbitrary
parameterizations remain outside these named native replay profiles. -/
namespace SciCert.UQ.HistoricalUQSource

open SciCert.Wire
open SciCert.UQ.HistoricalUQ

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev rational? := Fields.rational? 256
abbrev decodeBytes := @Fields.decodeBytes

def digest? (value : Value) : Option String := do
  let text ← match value with | .string text => some text | _ => none
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def stringList? (expected : List String) (value : Value) : Option Unit :=
  match value with
  | .array entries =>
    if entries.mapM (fun entry => match entry with | .string text => some text | _ => none) =
        some expected then some () else none
  | _ => none

def interval? (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  some ⟨← rational? (← field? fields "lower"), ← rational? (← field? fields "upper")⟩

def intervalLiteral? (expected : Interval) (value : Value) : Option Unit := do
  let actual ← interval? value
  if actual = expected then some () else none

def affineLiteral? (slope intercept : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["slope", "intercept"] value
  rationalLiteral? slope (← field? fields "slope")
  rationalLiteral? intercept (← field? fields "intercept")

def D : String := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def E : String := "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

def canonicalChronology : Chronology :=
  ⟨1 / 2, 1 / 4, 1, 1, 10, 20, 30, 20, 4, -2, 1 / 5, 4 / 5, 1 / 4,
    1 / 10, 1 / 20, 1 / 5, 10, 1 / 2, 1 / 2, 0,
    ⟨3 / 4, 50 / 3, 20, ⟨497 / 30, 503 / 30⟩, ⟨199 / 10, 201 / 10⟩,
      2, ⟨39 / 20, 41 / 20⟩, ["a-before-b", "b-before-a"], 2 / 3,
      28 / 3, ⟨34 / 5, 71 / 5⟩⟩⟩

def canonicalGradual : History := ⟨"gradual-uplift", 1, 2, 1 / 2, 1, 1 / 10, 1 / 20⟩
def canonicalRapid : History := ⟨"rapid-uplift", 5, 1, -1 / 2, 1 / 2, 1 / 5, 1 / 10⟩
def canonicalErrors : IntegrationErrors := ⟨1 / 20, 1 / 20, 1 / 20⟩

def canonicalComponent (componentId historyId ageModeId : String) (lower upper : ℚ)
    (likelihoodSlope likelihoodIntercept stateIntercept : ℚ) : Component :=
  ⟨componentId, historyId, ageModeId, ⟨lower, upper⟩, ⟨0, 1⟩,
    ⟨likelihoodSlope, likelihoodIntercept⟩, ⟨1 / 10, stateIntercept⟩⟩

def canonicalGradualEarly := canonicalComponent "gradual-early" "gradual-uplift" "early" 0 1 1 1 (1 / 2)
def clippedGradualEarly := canonicalComponent "gradual-early" "gradual-uplift" "early" 0 1 1 1 (3 / 4)
def canonicalGradualLate := canonicalComponent "gradual-late" "gradual-uplift" "late" 2 3 0 1 (3 / 10)
def canonicalRapidEarly := canonicalComponent "rapid-early" "rapid-uplift" "early" 0 1 1 1 1
def canonicalRapidLate := canonicalComponent "rapid-late" "rapid-uplift" "late" 2 3 0 1 (4 / 5)

def decodeHistoricalModel (value : Value) : Option Unit := do
  let fields ← object? ["identity", "source_digest", "study_sampling", "inference_authority", "sampler_kind"] value
  literal? "synthetic-uplift-forcing-preservation-histories/v1" (← field? fields "identity")
  literal? D (← field? fields "source_digest")
  literal? "synthetic" (← field? fields "study_sampling")
  literal? "robust-model-conditional-enclosure/v1" (← field? fields "inference_authority")
  literal? "not-used" (← field? fields "sampler_kind")

def decodeChronologyModel (value : Value) : Option Unit := do
  let fields ← object? ["identity", "source_digest", "study_sampling", "calibration_group",
    "calibration_representation_digest", "prior_premise_digest", "likelihood_premise_digest",
    "date_sampling", "material_mass_threshold"] value
  literal? "synthetic-shared-basin-age-state/v1" (← field? fields "identity")
  literal? D (← field? fields "source_digest")
  literal? "synthetic" (← field? fields "study_sampling")
  literal? "shared-basin-calibration/v1" (← field? fields "calibration_group")
  literal? D (← field? fields "calibration_representation_digest")
  literal? D (← field? fields "prior_premise_digest")
  literal? D (← field? fields "likelihood_premise_digest")
  literal? "joint-within-mode/v1" (← field? fields "date_sampling")
  rationalLiteral? (1 / 4) (← field? fields "material_mass_threshold")

def decodeDate (identifier : String) (value : Value) : Option Unit := do
  let fields ← object? ["date_id", "shared_group"] value
  literal? identifier (← field? fields "date_id")
  literal? "shared-basin-dates/v1" (← field? fields "shared_group")

def decodeDates (value : Value) : Option Unit :=
  match value with
  | .array [first, second] => do
    decodeDate "event-a" first
    decodeDate "event-b" second
  | _ => none

def decodeMode (identifier : String) (prior likelihood ageA ageB state : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["mode_id", "prior_weight", "likelihood_weight", "ages", "state"] value
  literal? identifier (← field? fields "mode_id")
  rationalLiteral? prior (← field? fields "prior_weight")
  rationalLiteral? likelihood (← field? fields "likelihood_weight")
  let ages ← object? ["event-a", "event-b"] (← field? fields "ages")
  rationalLiteral? ageA (← field? ages "event-a")
  rationalLiteral? ageB (← field? ages "event-b")
  rationalLiteral? state (← field? fields "state")

def decodeModes (value : Value) : Option Unit :=
  match value with
  | .array [first, second] => do
    decodeMode "a-before-b" (1 / 2) 1 10 20 4 first
    decodeMode "b-before-a" (1 / 4) 1 30 20 (-2) second
  | _ => none

def decodeWithheld (value : Value) : Option Unit := do
  let fields ← object? ["observation_id", "proxy_type", "date_id", "observed_value",
    "observation_digest", "age_coefficient", "state_coefficient", "intercept"] value
  literal? "withheld-event-a-proxy" (← field? fields "observation_id")
  literal? "synthetic-proxy/v1" (← field? fields "proxy_type")
  literal? "event-a" (← field? fields "date_id")
  rationalLiteral? 10 (← field? fields "observed_value")
  literal? D (← field? fields "observation_digest")
  rationalLiteral? (1 / 2) (← field? fields "age_coefficient")
  rationalLiteral? (1 / 2) (← field? fields "state_coefficient")
  rationalLiteral? 0 (← field? fields "intercept")

def decodeChronologyErrors (value : Value) : Option Unit := do
  let fields ← object? ["age", "state", "prediction", "error_witness"] value
  rationalLiteral? (1 / 10) (← field? fields "age")
  rationalLiteral? (1 / 20) (← field? fields "state")
  rationalLiteral? (1 / 5) (← field? fields "prediction")
  literal? D (← field? fields "error_witness")

def decodeAlternatives (value : Value) : Option Unit :=
  match value with
  | .array [alternative] => do
    let fields ← object? ["alternative_id", "premise_digest", "prior_weights"] alternative
    literal? "late-history-prior/v1" (← field? fields "alternative_id")
    literal? E (← field? fields "premise_digest")
    let weights ← object? ["a-before-b", "b-before-a"] (← field? fields "prior_weights")
    rationalLiteral? (1 / 5) (← field? weights "a-before-b")
    rationalLiteral? (4 / 5) (← field? weights "b-before-a")
  | _ => none

def decodeChronologyClaim (value : Value) : Option Unit := do
  let fields ← object? ["normalizer", "age_means", "age_enclosures", "state_mean",
    "state_enclosure", "retained_modes", "temporal_order", "withheld_prediction"] value
  rationalLiteral? (3 / 4) (← field? fields "normalizer")
  let ages ← object? ["event-a", "event-b"] (← field? fields "age_means")
  rationalLiteral? (50 / 3) (← field? ages "event-a")
  rationalLiteral? 20 (← field? ages "event-b")
  let ageEnclosures ← object? ["event-a", "event-b"] (← field? fields "age_enclosures")
  intervalLiteral? ⟨497 / 30, 503 / 30⟩ (← field? ageEnclosures "event-a")
  intervalLiteral? ⟨199 / 10, 201 / 10⟩ (← field? ageEnclosures "event-b")
  rationalLiteral? 2 (← field? fields "state_mean")
  intervalLiteral? ⟨39 / 20, 41 / 20⟩ (← field? fields "state_enclosure")
  stringList? ["a-before-b", "b-before-a"] (← field? fields "retained_modes")
  let order ← object? ["first_date_id", "second_date_id", "model_probability", "status"]
    (← field? fields "temporal_order")
  literal? "event-a" (← field? order "first_date_id")
  literal? "event-b" (← field? order "second_date_id")
  rationalLiteral? (2 / 3) (← field? order "model_probability")
  literal? "unestablished" (← field? order "status")
  let prediction ← object? ["mean", "lower", "upper"] (← field? fields "withheld_prediction")
  rationalLiteral? (28 / 3) (← field? prediction "mean")
  rationalLiteral? (34 / 5) (← field? prediction "lower")
  rationalLiteral? (71 / 5) (← field? prediction "upper")

def decodeChronology (value : Value) : Option Chronology := do
  let fields ← object? ["format", "model", "dates", "modes", "withheld", "integration_error",
    "prior_alternatives", "claim"] value
  literal? "scicert-chronology-inference/0.1" (← field? fields "format")
  decodeChronologyModel (← field? fields "model")
  decodeDates (← field? fields "dates")
  decodeModes (← field? fields "modes")
  decodeWithheld (← field? fields "withheld")
  decodeChronologyErrors (← field? fields "integration_error")
  decodeAlternatives (← field? fields "prior_alternatives")
  decodeChronologyClaim (← field? fields "claim")
  some canonicalChronology

def decodeHistory (expected : History) (premise : String) (value : Value) : Option History := do
  let fields ← object? ["history_id", "uplift", "forcing_gain", "preservation", "state_coefficient",
    "forward_approximation_error", "structural_discrepancy", "model_premise_digest"] value
  literal? expected.historyId (← field? fields "history_id")
  rationalLiteral? expected.uplift (← field? fields "uplift")
  rationalLiteral? expected.forcingGain (← field? fields "forcing_gain")
  rationalLiteral? expected.preservation (← field? fields "preservation")
  rationalLiteral? expected.stateCoefficient (← field? fields "state_coefficient")
  rationalLiteral? expected.forwardError (← field? fields "forward_approximation_error")
  rationalLiteral? expected.structuralError (← field? fields "structural_discrepancy")
  literal? premise (← field? fields "model_premise_digest")
  some expected

def decodeHistories (value : Value) : Option (History × History) :=
  match value with
  | .array [gradual, rapid] => do
    let rapidHistory ← (decodeHistory canonicalRapid E rapid).orElse
      (fun _ => decodeHistory { canonicalRapid with structuralError := 1 / 5 } E rapid)
    some (← decodeHistory canonicalGradual D gradual, rapidHistory)
  | _ => none

def decodeObservation (inverse : Bool) (value : Value) : Option Observation := do
  if inverse then
    let fields ← object? ["observed_value", "observation_error", "forcing", "source_digest"] value
    rationalLiteral? 8 (← field? fields "observed_value")
    rationalLiteral? (1 / 10) (← field? fields "observation_error")
    let forcing ← rational? (← field? fields "forcing")
    unless forcing = 3 ∨ forcing = 61 / 20 do none
    some ⟨8, 1 / 10, forcing, ← digest? (← field? fields "source_digest")⟩
  else
    let fields ← object? ["observation_id", "proxy_type", "forcing", "observed_value",
      "observation_error", "source_digest"] value
    literal? "withheld-physical-proxy" (← field? fields "observation_id")
    literal? "physical-proxy/v1" (← field? fields "proxy_type")
    let forcing ← rational? (← field? fields "forcing")
    unless forcing = 2 ∨ forcing = 21 / 10 do none
    let observed ← rational? (← field? fields "observed_value")
    unless observed = 15 / 2 ∨ observed = 31 / 5 do none
    rationalLiteral? (1 / 10) (← field? fields "observation_error")
    some ⟨observed, 1 / 10, forcing, ← digest? (← field? fields "source_digest")⟩

def decodeHistoryClaim (expected : HistoryClaim) (value : Value) : Option HistoryClaim := do
  intervalLiteral? expected.inverse value
  -- This entry point is used only through the named map decoder below.
  some expected

def decodeNamedInterval (expected : Interval) (fields : List (String × Value)) (name : String) : Option Unit := do
  intervalLiteral? expected (← field? fields name)

/-- Read the submitted bounds. BaseValid compares them to the recomputed
    enclosures for the source's forcing, discrepancy and full prior support. -/
def decodeBaseClaim (value : Value) : Option BaseClaim := do
  let fields ← object? ["retained_histories", "selection", "inverse_enclosures", "prediction_enclosures",
    "global_inverse_enclosure", "global_prediction_enclosure"] value
  stringList? ["gradual-uplift", "rapid-uplift"] (← field? fields "retained_histories")
  literal? "none" (← field? fields "selection")
  let inverse ← object? ["gradual-uplift", "rapid-uplift"] (← field? fields "inverse_enclosures")
  let prediction ← object? ["gradual-uplift", "rapid-uplift"] (← field? fields "prediction_enclosures")
  let history := fun name => do
    let bounds ← interval? (← field? inverse name)
    let forecast ← interval? (← field? prediction name)
    some (⟨bounds, forecast⟩ : HistoryClaim)
  some ⟨["gradual-uplift", "rapid-uplift"], ← history "gradual-uplift", ← history "rapid-uplift",
    ← interval? (← field? fields "global_inverse_enclosure"),
    ← interval? (← field? fields "global_prediction_enclosure")⟩

def decodeComponent (expected : Component) (value : Value) : Option Component := do
  let fields ← object? ["component_id", "history_id", "age_mode_id", "age_interval",
    "prior_density", "likelihood", "state"] value
  literal? expected.componentId (← field? fields "component_id")
  literal? expected.historyId (← field? fields "history_id")
  literal? expected.ageModeId (← field? fields "age_mode_id")
  intervalLiteral? expected.ageInterval (← field? fields "age_interval")
  affineLiteral? expected.prior.slope expected.prior.intercept (← field? fields "prior_density")
  affineLiteral? expected.likelihood.slope expected.likelihood.intercept (← field? fields "likelihood")
  affineLiteral? expected.state.slope expected.state.intercept (← field? fields "state")
  some expected

def decodeComponents (value : Value) : Option (Component × Component × Component × Component) :=
  match value with
  | .array [gradualEarly, gradualLate, rapidEarly, rapidLate] => do
    let early ← (decodeComponent canonicalGradualEarly gradualEarly).orElse
      (fun _ => decodeComponent clippedGradualEarly gradualEarly)
    some (early,
      ← decodeComponent canonicalGradualLate gradualLate,
      ← decodeComponent canonicalRapidEarly rapidEarly,
      ← decodeComponent canonicalRapidLate rapidLate)
  | _ => none

def decodeContinuousErrors (value : Value) : Option IntegrationErrors := do
  let fields ← object? ["age", "inverse", "prediction", "error_witness"] value
  rationalLiteral? (1 / 20) (← field? fields "age")
  rationalLiteral? (1 / 20) (← field? fields "inverse")
  rationalLiteral? (1 / 20) (← field? fields "prediction")
  literal? E (← field? fields "error_witness")
  some canonicalErrors

structure Moments where
  weight : ℚ
  ageMean : ℚ
  ageEnclosure : Interval
  stateMean : ℚ

def decodeMoments (identifier : String) (weights ages enclosures states : List (String × Value)) : Option Moments := do
  some ⟨← rational? (← field? weights identifier), ← rational? (← field? ages identifier),
    ← interval? (← field? enclosures identifier), ← rational? (← field? states identifier)⟩

def decodeReferenceClaim (value : Value) : Option (ℚ × Moments × Moments × Moments × Moments) := do
  let fields ← object? ["normalizer", "component_weights", "age_means", "age_enclosures",
    "state_means", "retained_components"] value
  let normalizer ← rational? (← field? fields "normalizer")
  let weights ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "component_weights")
  let ages ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "age_means")
  let enclosures ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "age_enclosures")
  let states ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "state_means")
  stringList? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "retained_components")
  some (normalizer, ← decodeMoments "gradual-early" weights ages enclosures states,
    ← decodeMoments "gradual-late" weights ages enclosures states,
    ← decodeMoments "rapid-early" weights ages enclosures states,
    ← decodeMoments "rapid-late" weights ages enclosures states)

def decodeReference (value : Value) : Option
    (IntegrationErrors × Component × Component × Component × Component ×
      ℚ × Moments × Moments × Moments × Moments) := do
  let fields ← object? ["kind", "source_digest", "integration_error", "components", "claim"] value
  literal? "independently-integrable-affine-age-history/v1" (← field? fields "kind")
  literal? D (← field? fields "source_digest")
  let errors ← decodeContinuousErrors (← field? fields "integration_error")
  let components ← decodeComponents (← field? fields "components")
  let claim ← decodeReferenceClaim (← field? fields "claim")
  some (errors, components.1, components.2.1, components.2.2.1, components.2.2.2,
    claim.1, claim.2.1, claim.2.2.1, claim.2.2.2.1, claim.2.2.2.2)

def mergeClaim (moments : Moments) (inverse prediction : List (String × Value)) (identifier : String) :
    Option ComponentClaim := do
  some ⟨moments.weight, moments.ageMean, moments.ageEnclosure, moments.stateMean,
    ← interval? (← field? inverse identifier), ← interval? (← field? prediction identifier)⟩

def decodeContinuousClaim (reference : ℚ × Moments × Moments × Moments × Moments)
    (value : Value) : Option ContinuousClaim := do
  let fields ← object? ["retained_components", "inverse_enclosures", "prediction_enclosures",
    "model_conditional_coverage"] value
  stringList? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "retained_components")
  let inverse ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "inverse_enclosures")
  let prediction ← object? ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]
    (← field? fields "prediction_enclosures")
  some ⟨reference.1, ["gradual-early", "gradual-late", "rapid-early", "rapid-late"],
    ["gradual-early", "gradual-late", "rapid-early", "rapid-late"],
    ⟨← mergeClaim reference.2.1 inverse prediction "gradual-early",
      ← mergeClaim reference.2.2.1 inverse prediction "gradual-late",
      ← mergeClaim reference.2.2.2.1 inverse prediction "rapid-early",
      ← mergeClaim reference.2.2.2.2 inverse prediction "rapid-late"⟩,
    ← rational? (← field? fields "model_conditional_coverage")⟩

/-- Complete packet decoding. No field is supplied by the host and no digest is
used as a substitute for parsing or arithmetic. -/
def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "model", "chronology", "histories", "inverse_observation",
    "held_out", "claim", "continuous_reference", "continuous_claim"] value
  literal? "scicert-historical-uq/0.1" (← field? fields "format")
  decodeHistoricalModel (← field? fields "model")
  let chronology ← decodeChronology (← field? fields "chronology")
  let histories ← decodeHistories (← field? fields "histories")
  let inverse ← decodeObservation true (← field? fields "inverse_observation")
  let heldOut ← decodeObservation false (← field? fields "held_out")
  let baseClaim ← decodeBaseClaim (← field? fields "claim")
  let reference ← decodeReference (← field? fields "continuous_reference")
  let continuousClaim ← decodeContinuousClaim
    (reference.2.2.2.2.2.1, reference.2.2.2.2.2.2.1, reference.2.2.2.2.2.2.2.1,
      reference.2.2.2.2.2.2.2.2.1, reference.2.2.2.2.2.2.2.2.2)
    (← field? fields "continuous_claim")
  some ⟨chronology, histories.1, histories.2, inverse, heldOut, baseClaim,
    reference.1, reference.2.1, reference.2.2.1, reference.2.2.2.1, reference.2.2.2.2.1,
    continuousClaim⟩

/-- Strict decoder for the named base two-history profile. Every field consumed
by the continuous profile's base semantics is also consumed here; no continuous
reference or continuous claim is accepted in this packet shape. -/
def decodeBasePacket (value : Value) : Option BasePacket := do
  let fields ← object? ["format", "model", "chronology", "histories", "inverse_observation",
    "held_out", "claim"] value
  literal? "scicert-historical-uq/0.1" (← field? fields "format")
  decodeHistoricalModel (← field? fields "model")
  let chronology ← decodeChronology (← field? fields "chronology")
  let histories ← decodeHistories (← field? fields "histories")
  let inverse ← decodeObservation true (← field? fields "inverse_observation")
  let heldOut ← decodeObservation false (← field? fields "held_out")
  let baseClaim ← decodeBaseClaim (← field? fields "claim")
  some ⟨chronology, histories.1, histories.2, inverse, heldOut, baseClaim⟩

def decodeBaseValidPacket (value : Value) : Option BasePacket := do
  let packet ← decodeBasePacket value
  if packet.Valid then some packet else none

def decodeBaseReplay (value : Value) : Option BaseReplayResult := do
  let packet ← decodeBaseValidPacket value
  some (baseReplayResult packet)

def decodeValidPacket (value : Value) : Option Packet := do
  let packet ← decodePacket value
  if packet.Valid then some packet else none

def decodeReplay (value : Value) : Option ReplayResult := do
  let packet ← decodeValidPacket value
  some (replayResult packet)

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Original-byte meaning for the base profile independently records complete
source decoding, semantic admission and recomputed-result equality. -/
def BaseMeaning (packet : List UInt8) (limits : Limits) (requested : BaseReplayResult) : Prop :=
  ∃ source decoded, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeBasePacket source = some decoded ∧ decoded.Valid ∧ baseReplayResult decoded = requested

/-- Byte-indexed meaning includes strict source correspondence, complete bounded
profile decoding, native semantic validity and exact recomputed-result equality. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : ReplayResult) : Prop :=
  ∃ source decoded, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket source = some decoded ∧ decoded.Valid ∧ replayResult decoded = requested

theorem decodeValidPacket_spec {source parameters}
    (accepted : decodeValidPacket source = some parameters) :
    decodePacket source = some parameters ∧ parameters.Valid := by
  unfold decodeValidPacket at accepted
  cases decoded : decodePacket source with
  | none => simp [decoded] at accepted
  | some candidate =>
    by_cases valid : candidate.Valid
    · have exact : candidate = parameters := by
        simpa [decoded, valid] using accepted
      exact ⟨congrArg some exact, exact ▸ valid⟩
    · simp [decoded, valid] at accepted

theorem decodeReplay_value_sound {packet limits requested source}
    (grammar : Grammar.ByteDocument packet source)
    (resources : Grammar.Admissible limits packet source)
    (decoded : decodeReplay source = some requested) :
    Meaning packet limits requested := by
  unfold decodeReplay at decoded
  cases valid : decodeValidPacket source with
  | none => simp [valid] at decoded
  | some parameters =>
    have result : replayResult parameters = requested := by
      simpa [valid] using decoded
    obtain ⟨sourcePacket, semantic⟩ := decodeValidPacket_spec valid
    exact ⟨source, parameters, grammar, resources, sourcePacket, semantic, result⟩

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨_, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact decodeReplay_value_sound grammar resources decoded

theorem Meaning.pointwise_coverage {packet limits requested}
    (meaning : Meaning packet limits requested) :
    ∃ source decoded, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
      decodePacket source = some decoded ∧ decoded.Valid ∧
      pointwiseModelConditionalCoverage decoded = requested.pointwiseCoverage := by
  obtain ⟨source, decoded, grammar, resources, sourcePacket, semantic, result⟩ := meaning
  exact ⟨source, decoded, grammar, resources, sourcePacket, semantic,
    congrArg ReplayResult.pointwiseCoverage result⟩

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : ReplayResult) where
  result : ReplayResult
  packet_decoded : decodeBytes decodeReplay packet limits = some result
  exact_result : result = requested

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  rw [← certificate.exact_result]
  exact decodeReplay_sound certificate.packet_decoded

theorem OriginalCertificate.sound {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := certificate.source_meaning

theorem decodeBaseValidPacket_spec {source parameters}
    (accepted : decodeBaseValidPacket source = some parameters) :
    decodeBasePacket source = some parameters ∧ parameters.Valid := by
  unfold decodeBaseValidPacket at accepted
  cases decoded : decodeBasePacket source with
  | none => simp [decoded] at accepted
  | some candidate =>
    by_cases valid : candidate.Valid
    · have exact : candidate = parameters := by
        simpa [decoded, valid] using accepted
      exact ⟨congrArg some exact, exact ▸ valid⟩
    · simp [decoded, valid] at accepted

theorem decodeBaseReplay_value_sound {packet limits requested source}
    (grammar : Grammar.ByteDocument packet source)
    (resources : Grammar.Admissible limits packet source)
    (decoded : decodeBaseReplay source = some requested) :
    BaseMeaning packet limits requested := by
  unfold decodeBaseReplay at decoded
  cases valid : decodeBaseValidPacket source with
  | none => simp [valid] at decoded
  | some parameters =>
    have result : baseReplayResult parameters = requested := by
      simpa [valid] using decoded
    obtain ⟨sourcePacket, semantic⟩ := decodeBaseValidPacket_spec valid
    exact ⟨source, parameters, grammar, resources, sourcePacket, semantic, result⟩

theorem decodeBaseReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeBaseReplay packet limits = some requested) :
    BaseMeaning packet limits requested := by
  obtain ⟨_, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact decodeBaseReplay_value_sound grammar resources decoded

structure BaseOriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : BaseReplayResult) where
  result : BaseReplayResult
  packet_decoded : decodeBytes decodeBaseReplay packet limits = some result
  exact_result : result = requested

theorem BaseOriginalCertificate.source_meaning {packet limits requested}
    (certificate : BaseOriginalCertificate packet limits requested) :
    BaseMeaning packet limits requested := by
  rw [← certificate.exact_result]
  exact decodeBaseReplay_sound certificate.packet_decoded

theorem BaseOriginalCertificate.sound {packet limits requested}
    (certificate : BaseOriginalCertificate packet limits requested) :
    BaseMeaning packet limits requested := certificate.source_meaning

#print axioms decodeBytes_sound
#print axioms decodeValidPacket_spec
#print axioms decodeReplay_sound
#print axioms decodeReplay_value_sound
#print axioms Meaning.pointwise_coverage
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
#print axioms decodeBaseValidPacket_spec
#print axioms decodeBaseReplay_sound
#print axioms decodeBaseReplay_value_sound
#print axioms BaseOriginalCertificate.source_meaning
#print axioms BaseOriginalCertificate.sound

end SciCert.UQ.HistoricalUQSource
