import SciCert.UQ.HistoricalUQSource

/-! Original-byte replay for the bounded two-world historical-identification
reference. Identification arithmetic and source bindings are recomputed natively.
The nested certificate is either the named base two-history historical-UQ profile
or the continuous two-history/four-component profile. Both are decoded and
recomputed from the same outer bytes; the nested result records the exact branch. -/
namespace SciCert.Historical.IdentificationSource
open SciCert.Wire
open SciCert.Wire.Fields

abbrev rational? := Fields.rational? 256

def generalDigest : String :=
  "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def preservationDigest : String :=
  "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def temperatureDigest : String :=
  "sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
def biologicalDigest : String :=
  "sha256:dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd"

def climateId : String := "climate-forcing"
def preservationId : String := "preservation-shift"
def gradualId : String := "gradual-uplift"
def rapidId : String := "rapid-uplift"
def climateMechanism : String := "climate-forcing/v1"
def preservationMechanism : String := "preservation-sampling/v1"
def temperatureId : String := "independent-common-temperature"
def biologicalId : String := "independent-biological-marker"

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Observation where
  id : String
  sourceDigest : String
  exclusionAssumptionDigest : String
  observed : Interval
  deriving DecidableEq

structure World where
  id : String
  historyId : String
  mechanismId : String
  target : ℚ
  baselineLikelihood : ℚ
  temperaturePrediction : Interval
  biologicalPrediction : Interval
  deriving DecidableEq

inductive NestedReplayResult where
  | base : SciCert.UQ.HistoricalUQ.BaseReplayResult → NestedReplayResult
  | continuous : SciCert.UQ.HistoricalUQ.ReplayResult → NestedReplayResult
  deriving DecidableEq

structure Historical where
  baselineSources : List String
  heldOutObservation : Interval
  gradualPrediction : Interval
  rapidPrediction : Interval
  nested : NestedReplayResult
  deriving DecidableEq

inductive MechanismSelection where
  | emptyWorldClass
  | modelConditional
  | abstain
  deriving DecidableEq

inductive TargetIdentification where
  | emptyWorldClass
  | pointModelConditional
  | setModelConditional
  deriving DecidableEq

inductive Resolution where
  | sourcePremisesRequired
  | worldClassEmpty
  deriving DecidableEq

structure Claim where
  baselineWorlds : List String
  retainedWorlds : List String
  targetEnclosure : Option Interval
  mechanismSelection : MechanismSelection
  targetIdentification : TargetIdentification
  deriving DecidableEq

structure Packet where
  scale : ℚ
  offset : ℚ
  historical : Historical
  climate : World
  preservation : World
  temperature : Observation
  biological : Observation
  claim : Claim
  deriving DecidableEq

structure WorldResult where
  id : String
  target : ℚ
  baselineCompatible : Bool
  temperatureCompatible : Bool
  biologicalCompatible : Bool
  excludedBy : List String
  retained : Bool
  deriving DecidableEq

structure ReplayResult where
  scale : ℚ
  offset : ℚ
  baselineSources : List String
  observations : List Observation
  worlds : List WorldResult
  claim : Claim
  resolution : Resolution
  nestedHistoricalUq : NestedReplayResult
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def nonEmptyString? (value : Value) : Option String := do
  let text ← string? value
  if text.isEmpty then none else some text

def digest? (value : Value) : Option String := do
  let text ← string? value
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text
  else none

def probability? (value : Value) : Option ℚ := do
  let q ← rational? value
  if 0 ≤ q ∧ q ≤ 1 then some q else none

def nonnegative? (value : Value) : Option ℚ := do
  let q ← rational? value
  if 0 ≤ q then some q else none

def decodeInterval (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← rational? (← field? fields "lower")
  let upper ← rational? (← field? fields "upper")
  if lower ≤ upper then some ⟨lower, upper⟩ else none

def convertedInterval (scale offset center error : ℚ) : Interval :=
  ⟨center * scale + offset - error * scale, center * scale + offset + error * scale⟩

def overlap (first second : Interval) : Bool :=
  first.lower ≤ second.upper && second.lower ≤ first.upper

def decodeTarget (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["target_id", "canonical_meaning", "display_unit", "unit_scale",
    "unit_offset", "source_digest"] value
  literal? "diversity-change" (← field? fields "target_id")
  literal? "diversity-index/v1" (← field? fields "canonical_meaning")
  literal? "centi-index" (← field? fields "display_unit")
  let scale ← rational? (← field? fields "unit_scale")
  let offset ← rational? (← field? fields "unit_offset")
  literal? preservationDigest (← field? fields "source_digest")
  if 0 < scale then some (scale, offset) else none

def decodeModel (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["identity", "source_digest", "study_sampling", "target"] value
  literal? "synthetic-climate-preservation-identification/v1" (← field? fields "identity")
  literal? generalDigest (← field? fields "source_digest")
  literal? "synthetic" (← field? fields "study_sampling")
  decodeTarget (← field? fields "target")

def fromBaseInterval (value : SciCert.UQ.HistoricalUQ.Interval) : Interval :=
  ⟨value.lower, value.upper⟩

/-- Both nested branches share native base-history compatibility at the
identification interface. The sum retains the complete profile-specific result. -/
def historicalFromBase (packet : SciCert.UQ.HistoricalUQ.BasePacket)
    (nested : NestedReplayResult) : Option Historical :=
  let base := SciCert.UQ.HistoricalUQ.baseReplayResult packet
  match base.histories with
  | [gradual, rapid] =>
    -- Both strict decoders pin the chronology withheld source to generalDigest.
    some ⟨[packet.inverse.sourceDigest, packet.heldOut.sourceDigest, generalDigest],
      fromBaseInterval base.heldOutObservation, fromBaseInterval gradual.prediction,
      fromBaseInterval rapid.prediction, nested⟩
  | _ => none

def decodeHistorical (value : Value) : Option Historical :=
  match SciCert.UQ.HistoricalUQSource.decodeBasePacket value with
  | some packet =>
    if packet.Valid then
      historicalFromBase packet
        (.base (SciCert.UQ.HistoricalUQ.baseReplayResult packet))
    else none
  | none =>
    match SciCert.UQ.HistoricalUQSource.decodePacket value with
    | some packet =>
      if packet.Valid then
        historicalFromBase packet.base
          (.continuous (SciCert.UQ.HistoricalUQ.replayResult packet))
      else none
    | none => none

def decodePrediction (scale offset : ℚ) (value : Value) : Option Interval := do
  let fields ← object? ["predicted_value", "prediction_error", "source_digest"] value
  let center ← rational? (← field? fields "predicted_value")
  let error ← nonnegative? (← field? fields "prediction_error")
  let _ ← digest? (← field? fields "source_digest")
  some (convertedInterval scale offset center error)

def decodePredictions (scale offset : ℚ) (expectedSource : String) (value : Value) :
    Option (Interval × Interval) := do
  let fields ← object? [temperatureId, biologicalId] value
  let temperatureFields ← object? ["predicted_value", "prediction_error", "source_digest"]
    (← field? fields temperatureId)
  let biologicalFields ← object? ["predicted_value", "prediction_error", "source_digest"]
    (← field? fields biologicalId)
  literal? expectedSource (← field? temperatureFields "source_digest")
  literal? expectedSource (← field? biologicalFields "source_digest")
  some (← decodePrediction scale offset (.object temperatureFields),
    ← decodePrediction scale offset (.object biologicalFields))

def decodeAssumptions (value : Value) : Option Unit := do
  let fields ← object? ["chronology_digest", "physics_digest", "observation_digest",
    "sampling_digest"] value
  literal? generalDigest (← field? fields "chronology_digest")
  literal? preservationDigest (← field? fields "physics_digest")
  literal? generalDigest (← field? fields "observation_digest")
  literal? preservationDigest (← field? fields "sampling_digest")

def decodeWorld (scale offset : ℚ) (expectedId expectedHistory expectedMechanism expectedSource : String)
    (value : Value) : Option World := do
  let fields ← object? ["world_id", "history_id", "mechanism_id", "target_value",
    "baseline_likelihood", "assumptions", "predictions"] value
  literal? expectedId (← field? fields "world_id")
  literal? expectedHistory (← field? fields "history_id")
  literal? expectedMechanism (← field? fields "mechanism_id")
  let target ← rational? (← field? fields "target_value")
  let likelihood ← probability? (← field? fields "baseline_likelihood")
  decodeAssumptions (← field? fields "assumptions")
  let (temperature, biological) ← decodePredictions scale offset expectedSource
    (← field? fields "predictions")
  some ⟨expectedId, expectedHistory, expectedMechanism, target * scale + offset, likelihood,
    temperature, biological⟩

def decodeObservation (scale offset : ℚ) (expectedId expectedSource expectedExclusion : String)
    (baselineSources : List String) (value : Value) : Option Observation := do
  let fields ← object? ["observation_id", "observed_value", "observation_error", "dependence",
    "source_digest", "exclusion_assumption_digest"] value
  literal? expectedId (← field? fields "observation_id")
  let center ← rational? (← field? fields "observed_value")
  let error ← nonnegative? (← field? fields "observation_error")
  literal? "independent-of-candidate/v1" (← field? fields "dependence")
  let source ← digest? (← field? fields "source_digest")
  literal? expectedSource (.string source)
  let exclusion ← digest? (← field? fields "exclusion_assumption_digest")
  literal? expectedExclusion (.string exclusion)
  if baselineSources.contains source then none
  else some ⟨expectedId, source, exclusion, convertedInterval scale offset center error⟩

def decodeCausal (value : Value) : Option Unit := do
  let fields ← object? ["argument", "excluded_confounders", "source_digest"] value
  literal? "none/v1" (← field? fields "argument")
  match (← field? fields "excluded_confounders") with
  | .array [] => literal? generalDigest (← field? fields "source_digest")
  | _ => none

def decodeMechanismSelection : Value → Option MechanismSelection
  | .string "empty-world-class" => some .emptyWorldClass
  | .string "model-conditional-mechanism/v1" => some .modelConditional
  | .string "abstain" => some .abstain
  | _ => none

def decodeTargetIdentification : Value → Option TargetIdentification
  | .string "empty-world-class" => some .emptyWorldClass
  | .string "point-model-conditional/v1" => some .pointModelConditional
  | .string "set-model-conditional/v1" => some .setModelConditional
  | _ => none

def decodeStringList (value : Value) : Option (List String) := array? string? value

def decodeOptionalInterval : Value → Option (Option Interval)
  | .null => some none
  | value => do some (some (← decodeInterval value))

def decodeClaim (value : Value) : Option Claim := do
  let fields ← object? ["baseline_compatible_worlds", "retained_worlds",
    "identified_target_enclosure", "mechanism_selection", "target_identification",
    "causal_authority"] value
  let baseline ← decodeStringList (← field? fields "baseline_compatible_worlds")
  let retained ← decodeStringList (← field? fields "retained_worlds")
  let enclosure ← decodeOptionalInterval (← field? fields "identified_target_enclosure")
  let mechanism ← decodeMechanismSelection (← field? fields "mechanism_selection")
  let target ← decodeTargetIdentification (← field? fields "target_identification")
  literal? "not-established" (← field? fields "causal_authority")
  some ⟨baseline, retained, enclosure, mechanism, target⟩

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "model", "historical_uq", "worlds",
    "discriminating_observations", "causal_identification", "claim"] value
  literal? "scicert-historical-identification/0.1" (← field? fields "format")
  let (scale, offset) ← decodeModel (← field? fields "model")
  let historical ← decodeHistorical (← field? fields "historical_uq")
  match (← field? fields "worlds"), (← field? fields "discriminating_observations") with
  | .array [climate, preservation], .array [temperature, biological] =>
    let climateWorld ← decodeWorld scale offset climateId gradualId climateMechanism generalDigest climate
    let preservationWorld ← decodeWorld scale offset preservationId rapidId preservationMechanism
      preservationDigest preservation
    let temperatureObservation ← decodeObservation scale offset temperatureId temperatureDigest
      preservationDigest historical.baselineSources temperature
    let biologicalObservation ← decodeObservation scale offset biologicalId biologicalDigest
      generalDigest historical.baselineSources biological
    decodeCausal (← field? fields "causal_identification")
    some ⟨scale, offset, historical, climateWorld, preservationWorld,
      temperatureObservation, biologicalObservation, ← decodeClaim (← field? fields "claim")⟩
  | _, _ => none

def baselineCompatible (historical : Historical) (world : World) : Bool :=
  let prediction := if world.historyId = gradualId then historical.gradualPrediction
    else historical.rapidPrediction
  overlap prediction historical.heldOutObservation

def World.result (historical : Historical) (temperature biological : Observation) (world : World) :
    WorldResult :=
  let baseline := baselineCompatible historical world
  let temperatureCheck := overlap world.temperaturePrediction temperature.observed
  let biologicalCheck := overlap world.biologicalPrediction biological.observed
  let excluded := (if biologicalCheck then [] else [biological.id]) ++
    (if temperatureCheck then [] else [temperature.id])
  ⟨world.id, world.target, baseline, temperatureCheck, biologicalCheck, excluded,
    baseline && temperatureCheck && biologicalCheck⟩

def retainedIds (climate preservation : WorldResult) : List String :=
  (if climate.retained then [climate.id] else []) ++
    (if preservation.retained then [preservation.id] else [])

def retainedMechanisms (packet : Packet) (climate preservation : WorldResult) : List String :=
  (if climate.retained then [packet.climate.mechanismId] else []) ++
    (if preservation.retained then [packet.preservation.mechanismId] else [])

def targetEnclosure (climate preservation : WorldResult) : Option Interval :=
  if climate.retained then
    if preservation.retained then
      some ⟨min climate.target preservation.target, max climate.target preservation.target⟩
    else some ⟨climate.target, climate.target⟩
  else if preservation.retained then some ⟨preservation.target, preservation.target⟩
  else none

def computedClaim (packet : Packet) (climate preservation : WorldResult) : Claim :=
  let retained := retainedIds climate preservation
  let mechanisms := retainedMechanisms packet climate preservation
  let enclosure := targetEnclosure climate preservation
  let mechanism := if retained.isEmpty then MechanismSelection.emptyWorldClass
    else if mechanisms.length = 1 then MechanismSelection.modelConditional
    else MechanismSelection.abstain
  let target := match enclosure with
    | none => TargetIdentification.emptyWorldClass
    | some interval => if interval.lower = interval.upper then
        TargetIdentification.pointModelConditional else TargetIdentification.setModelConditional
  let baseline := (if climate.baselineCompatible then [climate.id] else []) ++
    (if preservation.baselineCompatible then [preservation.id] else [])
  ⟨baseline, retained, enclosure, mechanism, target⟩

def replayResult (packet : Packet) : ReplayResult :=
  let climate := packet.climate.result packet.historical packet.temperature packet.biological
  let preservation := packet.preservation.result packet.historical packet.temperature packet.biological
  let claim := computedClaim packet climate preservation
  ⟨packet.scale, packet.offset, packet.historical.baselineSources,
    [packet.temperature, packet.biological], [climate, preservation], claim,
    if claim.retainedWorlds.isEmpty then .worldClassEmpty else .sourcePremisesRequired,
    packet.historical.nested⟩

def Packet.Valid (packet : Packet) : Prop :=
  packet.climate.baselineLikelihood > 0 ∧ packet.preservation.baselineLikelihood > 0 ∧
    packet.climate.baselineLikelihood = packet.preservation.baselineLikelihood ∧
    packet.climate.mechanismId ≠ packet.preservation.mechanismId ∧
    (replayResult packet).worlds.all (fun world => world.baselineCompatible) = true ∧
    packet.claim = (replayResult packet).claim

instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance

def decodeValidPacket (value : Value) : Option Packet := do
  let packet ← decodePacket value
  if packet.Valid then some packet else none

def decodeReplay (value : Value) : Option ReplayResult := do
  let packet ← decodeValidPacket value
  some (replayResult packet)

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

def Meaning (packet : List UInt8) (limits : Limits) (requested : ReplayResult) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeReplay source = some requested

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded⟩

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

#print axioms decodeBytes_sound
#print axioms decodeReplay_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.Historical.IdentificationSource
