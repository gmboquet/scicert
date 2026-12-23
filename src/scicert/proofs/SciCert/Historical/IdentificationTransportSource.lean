import SciCert.Historical.IdentificationSource
import SciCert.Transport.Target

/-! Original-byte replay for the bounded public, nonidentity target-transport
composition. Target-set and correspondence attachments are decoded independently;
raw SHA-256 identity and public program/request semantics are composed by the host
with the owned common model-graph checker, never accepted as digest-only success. -/
namespace SciCert.Historical.IdentificationTransportSource
open SciCert.Wire
open SciCert.Wire.Fields
open SciCert.Historical.IdentificationSource

abbrev rational? := Fields.rational? 256

def integer? : Value → Option Int
  | .integer value => some value
  | _ => none

def bool? : Value → Option Bool
  | .bool value => some value
  | _ => none

def null? : Value → Option Unit
  | .null => some ()
  | _ => none

def dimension? (value : Value) : Option (List Int) := do
  let entries ← array? integer? value
  if entries.length = 7 then some entries else none

def zeroDimension? (value : Value) : Option Unit := do
  let entries ← dimension? value
  if entries = [0, 0, 0, 0, 0, 0, 0] then some () else none

def temperatureDimension? (value : Value) : Option Unit := do
  let entries ← dimension? value
  if entries = [0, 0, 0, 0, 1, 0, 0] then some () else none

structure Model where
  root : String
  conductivity : ℚ
  deriving DecidableEq

structure Regime where
  transient : Bool
  forcing : ℚ
  deriving DecidableEq

structure Instrument where
  calibration : String
  gain : ℚ
  deriving DecidableEq

structure Target where
  deriving DecidableEq

structure Domain where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Description where
  model : Model
  regime : Regime
  instrument : Instrument
  domain : Domain
  target : Target
  deriving DecidableEq

structure ContextMap where
  scale : ℚ
  offset : ℚ
  evidence : String
  deriving DecidableEq

structure AffineMap where
  scale : ℚ
  offset : ℚ
  deriving DecidableEq

structure Correspondence where
  model : ContextMap
  regime : ContextMap
  instrument : ContextMap
  domain : AffineMap
  output : AffineMap
  deriving DecidableEq

inductive AuthorityLevel where
  | operational | review | empirical | mathematical
  deriving DecidableEq

def AuthorityLevel.rank : AuthorityLevel → Nat
  | .operational => 0
  | .review => 1
  | .empirical => 2
  | .mathematical => 3

def AuthorityLevel.text : AuthorityLevel → String
  | .operational => "operational"
  | .review => "review"
  | .empirical => "empirical"
  | .mathematical => "mathematical"

def authority? : Value → Option AuthorityLevel
  | .string "operational" => some .operational
  | .string "review" => some .review
  | .string "empirical" => some .empirical
  | .string "mathematical" => some .mathematical
  | _ => none

structure Authority where
  sourceWorld : String
  sourceConditioning : String
  destinationWorld : String
  destinationConditioning : String
  sourceAuthority : AuthorityLevel
  destinationAuthority : AuthorityLevel
  sourceFailure : ℚ
  destinationFailure : ℚ
  modelMap : Option String
  discrepancy : ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Request where
  source : Description
  destination : Description
  correspondence : Correspondence
  sourceTargetRoot : String
  destinationTargetRoot : String
  sourceEstimate : ℚ
  sourceError : ℚ
  correspondenceError : ℚ
  destinationEstimate : ℚ
  authority : Authority
  deriving DecidableEq

structure TargetSet where
  modelRoot : String
  values : List ℚ
  membershipWarrant : String
  programDigest : String
  requestDigest : String
  deriving DecidableEq

structure CommonBinding where
  programDigest : String
  requestDigest : String
  modelRoot : String
  deriving DecidableEq

structure ContextMapResult where
  coordinate : String
  scale : ℚ
  offset : ℚ
  evidence : String
  deriving DecidableEq

structure TransportReplayResult where
  sourceModelRoot : String
  destinationModelRoot : String
  sourceTargetRoot : String
  destinationTargetRoot : String
  sourceValues : List ℚ
  destinationValues : List ℚ
  destinationMemberValues : List ℚ
  destinationEstimate : ℚ
  correspondenceError : ℚ
  destinationError : ℚ
  identifiedMode : String
  authority : String
  failureBudget : ℚ
  contextMaps : List ContextMapResult
  common : List CommonBinding
  deriving DecidableEq

structure Outer where
  base : IdentificationSource.Packet
  modelRoot : String
  transport : Request
  deriving DecidableEq

structure TransportedPacket where
  outer : Outer
  sourceSet : TargetSet
  destinationSet : TargetSet
  deriving DecidableEq

structure TransportedReplayResult where
  base : IdentificationSource.ReplayResult
  transport : TransportReplayResult
  deriving DecidableEq

def decodeModel (value : Value) : Option Model := do
  let fields ← object? ["law", "state", "parameters", "root"] value
  literal? "fourier/v1" (← field? fields "law")
  literal? "temperature" (← field? fields "state")
  let parameters ← object? ["conductivity"] (← field? fields "parameters")
  let conductivity ← rational? (← field? parameters "conductivity")
  let root ← IdentificationSource.digest? (← field? fields "root")
  some ⟨root, conductivity⟩

def decodeRegime (value : Value) : Option Regime := do
  let fields ← object? ["kind", "conditions"] value
  literal? "steady" (← field? fields "kind")
  let conditions ← object? ["transient", "forcing"] (← field? fields "conditions")
  let transient ← bool? (← field? conditions "transient")
  let forcing ← rational? (← field? conditions "forcing")
  some ⟨transient, forcing⟩

def decodeInstrument (value : Value) : Option Instrument := do
  let fields ← object? ["observable", "unit", "calibration", "gain"] value
  literal? "temperature" (← field? fields "observable")
  temperatureDimension? (← field? fields "unit")
  let calibration ← IdentificationSource.digest? (← field? fields "calibration")
  let gain ← rational? (← field? fields "gain")
  some ⟨calibration, gain⟩

def decodeDomain (value : Value) : Option Domain := do
  let fields ← object? ["frame", "lower", "upper"] value
  literal? "chart/v1" (← field? fields "frame")
  let lower ← rational? (← field? fields "lower")
  let upper ← rational? (← field? fields "upper")
  if lower ≤ upper then some ⟨lower, upper⟩ else none

def decodeTarget (value : Value) : Option Target := do
  let fields ← object? ["quantity", "unit", "mode"] value
  literal? "diversity-index/v1" (← field? fields "quantity")
  zeroDimension? (← field? fields "unit")
  literal? "set-valued" (← field? fields "mode")
  some ⟨⟩

def decodeDescription (value : Value) : Option Description := do
  let fields ← object? ["model", "regime", "instrument", "domain", "target"] value
  some ⟨← decodeModel (← field? fields "model"),
    ← decodeRegime (← field? fields "regime"),
    ← decodeInstrument (← field? fields "instrument"),
    ← decodeDomain (← field? fields "domain"),
    ← decodeTarget (← field? fields "target")⟩

def decodeContextMap (coordinate : String) (value : Value) : Option ContextMap := do
  let fields ← object? ["kind", "coordinate", "scale", "offset", "evidence"] value
  literal? "affine" (← field? fields "kind")
  literal? coordinate (← field? fields "coordinate")
  let scale ← rational? (← field? fields "scale")
  let offset ← rational? (← field? fields "offset")
  let evidence ← IdentificationSource.digest? (← field? fields "evidence")
  if scale ≠ 0 then some ⟨scale, offset, evidence⟩ else none

def decodeAffine (value : Value) : Option AffineMap := do
  let fields ← object? ["kind", "scale", "offset"] value
  literal? "affine" (← field? fields "kind")
  let scale ← rational? (← field? fields "scale")
  let offset ← rational? (← field? fields "offset")
  some ⟨scale, offset⟩

def decodeCorrespondence (value : Value) : Option Correspondence := do
  let fields ← object? ["model", "regime", "instrument", "domain", "output"] value
  some ⟨← decodeContextMap "conductivity" (← field? fields "model"),
    ← decodeContextMap "forcing" (← field? fields "regime"),
    ← decodeContextMap "gain" (← field? fields "instrument"),
    ← decodeAffine (← field? fields "domain"),
    ← decodeAffine (← field? fields "output")⟩

def decodeEffect (fields : List (String × Value)) (name : String) : Option Unit := do
  let effect ← object? ["status", "witness_digest"] (← field? fields name)
  match (← field? effect "status") with
  | .string "invariant" | .string "weakened" =>
    let _ ← IdentificationSource.digest? (← field? effect "witness_digest")
    some ()
  | _ => none

def decodeEndpoint (description : Description) (targetRoot : String) (expectedError : ℚ)
    (value : Value) : Option (String × String × AuthorityLevel × ℚ) := do
  let fields ← object? ["unit", "model", "target", "law", "world", "conditioning",
    "authority", "failure_budget", "numerical_error", "nonempty_witness"] value
  zeroDimension? (← field? fields "unit")
  literal? description.model.root (← field? fields "model")
  literal? targetRoot (← field? fields "target")
  literal? "fourier/v1" (← field? fields "law")
  let world ← IdentificationSource.nonEmptyString? (← field? fields "world")
  let conditioning ← IdentificationSource.nonEmptyString? (← field? fields "conditioning")
  let authority ← authority? (← field? fields "authority")
  let failure ← IdentificationSource.probability? (← field? fields "failure_budget")
  let error ← rational? (← field? fields "numerical_error")
  let _ ← IdentificationSource.digest? (← field? fields "nonempty_witness")
  if error = expectedError then some (world, conditioning, authority, failure) else none

def optionalDigest? : Value → Option (Option String)
  | .null => some none
  | value => do some (some (← IdentificationSource.digest? value))

def decodeAuthority (requestSource requestDestination : Description)
    (sourceTargetRoot destinationTargetRoot : String) (sourceError destinationError : ℚ)
    (value : Value) : Option Authority := do
  let fields ← object? ["format", "source", "destination", "effects", "maps",
    "discrepancy", "identification"] value
  literal? "scicert-scientific-transport/0.1" (← field? fields "format")
  let (sourceWorld, sourceConditioning, sourceAuthority, sourceFailure) ←
    decodeEndpoint requestSource sourceTargetRoot sourceError (← field? fields "source")
  let (destinationWorld, destinationConditioning, destinationAuthority, destinationFailure) ←
    decodeEndpoint requestDestination destinationTargetRoot destinationError
      (← field? fields "destination")
  let effects ← object? ["logical", "numerical", "statistical", "report", "physical"]
    (← field? fields "effects")
  decodeEffect effects "logical"
  decodeEffect effects "numerical"
  decodeEffect effects "statistical"
  decodeEffect effects "report"
  decodeEffect effects "physical"
  let maps ← object? ["model", "target", "domain"] (← field? fields "maps")
  let modelMap ← optionalDigest? (← field? maps "model")
  let _ ← IdentificationSource.digest? (← field? maps "target")
  let _ ← IdentificationSource.digest? (← field? maps "domain")
  let discrepancy ← IdentificationSource.nonnegative? (← field? fields "discrepancy")
  let identification ← object? ["design", "mode", "lower", "upper", "theorem_warrant",
    "intervention_warrant"] (← field? fields "identification")
  literal? "observational" (← field? identification "design")
  literal? "set-valued" (← field? identification "mode")
  let lower ← rational? (← field? identification "lower")
  let upper ← rational? (← field? identification "upper")
  null? (← field? identification "theorem_warrant")
  null? (← field? identification "intervention_warrant")
  some ⟨sourceWorld, sourceConditioning, destinationWorld, destinationConditioning,
    sourceAuthority, destinationAuthority, sourceFailure, destinationFailure,
    modelMap, discrepancy, lower, upper⟩

def destinationError (request : Request) : ℚ :=
  |request.correspondence.output.scale| * request.sourceError + request.correspondenceError

def decodeRequest (value : Value) : Option Request := do
  let fields ← object? ["format", "source", "destination", "correspondence",
    "source_target_set", "destination_target_set", "source_estimate", "source_error",
    "correspondence_error", "destination_estimate", "authority_transport"] value
  literal? "scicert-public-affine-target-set-transport/0.1" (← field? fields "format")
  let source ← decodeDescription (← field? fields "source")
  let destination ← decodeDescription (← field? fields "destination")
  let correspondence ← decodeCorrespondence (← field? fields "correspondence")
  let sourceTargetRoot ← IdentificationSource.digest? (← field? fields "source_target_set")
  let destinationTargetRoot ← IdentificationSource.digest?
    (← field? fields "destination_target_set")
  let sourceEstimate ← rational? (← field? fields "source_estimate")
  let sourceError ← IdentificationSource.nonnegative? (← field? fields "source_error")
  let correspondenceError ← IdentificationSource.nonnegative?
    (← field? fields "correspondence_error")
  let destinationEstimate ← rational? (← field? fields "destination_estimate")
  let initial : Request := ⟨source, destination, correspondence, sourceTargetRoot,
    destinationTargetRoot, sourceEstimate, sourceError, correspondenceError,
    destinationEstimate, ⟨"", "", "", "", .operational, .operational, 0, 0, none, 0, 0, 0⟩⟩
  let authority ← decodeAuthority source destination sourceTargetRoot destinationTargetRoot
    sourceError (destinationError initial) (← field? fields "authority_transport")
  some { initial with authority := authority }

def decodeTargetSet (description : Description) (value : Value) : Option TargetSet := do
  let fields ← object? ["format", "model_root", "target", "values", "membership_warrant",
    "program_digest", "request_digest"] value
  literal? "scicert-public-model-target-set/0.1" (← field? fields "format")
  let modelRoot ← IdentificationSource.digest? (← field? fields "model_root")
  let _ ← if modelRoot = description.model.root then some () else none
  let _ ← decodeTarget (← field? fields "target")
  let values ← match (← field? fields "values") with
    | .array [first, second] =>
      let first ← rational? first
      let second ← rational? second
      if first < second then some [first, second] else none
    | _ => none
  let membershipWarrant ← IdentificationSource.digest? (← field? fields "membership_warrant")
  let programDigest ← IdentificationSource.digest? (← field? fields "program_digest")
  let requestDigest ← IdentificationSource.digest? (← field? fields "request_digest")
  some ⟨modelRoot, values, membershipWarrant, programDigest, requestDigest⟩

def decodeEvidence (context coordinate : String) (map : ContextMap) (value : Value) :
    Option (Value × Value) := do
  let fields ← object? ["format", "context", "source", "destination", "coordinate",
    "scale", "offset", "authorization", "authorization_digest"] value
  literal? "scicert-affine-context-correspondence/0.1" (← field? fields "format")
  literal? context (← field? fields "context")
  let source ← field? fields "source"
  let destination ← field? fields "destination"
  literal? coordinate (← field? fields "coordinate")
  let scale ← rational? (← field? fields "scale")
  let offset ← rational? (← field? fields "offset")
  let _ ← if scale = map.scale ∧ offset = map.offset then some () else none
  literal? "authorized-affine-context/v1" (← field? fields "authorization")
  let _ ← IdentificationSource.digest? (← field? fields "authorization_digest")
  some (source, destination)

def decodeModelEvidence (source destination : Model) (map : ContextMap) (value : Value) :
    Option Unit := do
  let (sourceValue, destinationValue) ← decodeEvidence "model" "conductivity" map value
  let actualSource ← decodeModel sourceValue
  let actualDestination ← decodeModel destinationValue
  if actualSource = source ∧ actualDestination = destination then some () else none

def decodeRegimeEvidence (source destination : Regime) (map : ContextMap) (value : Value) :
    Option Unit := do
  let (sourceValue, destinationValue) ← decodeEvidence "regime" "forcing" map value
  let actualSource ← decodeRegime sourceValue
  let actualDestination ← decodeRegime destinationValue
  if actualSource = source ∧ actualDestination = destination then some () else none

def decodeInstrumentEvidence (source destination : Instrument) (map : ContextMap) (value : Value) :
    Option Unit := do
  let (sourceValue, destinationValue) ← decodeEvidence "instrument" "gain" map value
  let actualSource ← decodeInstrument sourceValue
  let actualDestination ← decodeInstrument destinationValue
  if actualSource = source ∧ actualDestination = destination then some () else none

def transportedValues (request : Request) (sourceSet : TargetSet) : List ℚ :=
  sourceSet.values.map (fun value =>
    request.correspondence.output.scale * value + request.correspondence.output.offset)

def Request.validBool (request : Request) (sourceSet destinationSet : TargetSet) : Bool :=
  decide (request.source.model.root ≠ request.destination.model.root) &&
  decide (request.destination.model.conductivity = request.correspondence.model.scale *
    request.source.model.conductivity + request.correspondence.model.offset) &&
  decide (request.source.regime.transient = request.destination.regime.transient) &&
  decide (request.destination.regime.forcing = request.correspondence.regime.scale *
    request.source.regime.forcing + request.correspondence.regime.offset) &&
  decide (request.source.instrument.calibration = request.destination.instrument.calibration) &&
  decide (request.destination.instrument.gain = request.correspondence.instrument.scale *
    request.source.instrument.gain + request.correspondence.instrument.offset) &&
  decide (request.source.target = request.destination.target) &&
  decide (request.correspondence.domain.scale > 0) &&
  decide (request.destination.domain.lower = request.correspondence.domain.scale *
    request.source.domain.lower + request.correspondence.domain.offset) &&
  decide (request.destination.domain.upper = request.correspondence.domain.scale *
    request.source.domain.upper + request.correspondence.domain.offset) &&
  decide (request.correspondence.output.scale > 0) &&
  sourceSet.values.all (fun value =>
    request.correspondence.output.scale * value + request.correspondence.output.offset ∈
      destinationSet.values) &&
  decide (request.destinationEstimate = request.correspondence.output.scale *
    request.sourceEstimate + request.correspondence.output.offset) &&
  sourceSet.values.all (fun value =>
    |request.sourceEstimate - value| ≤ request.sourceError) &&
  decide (request.authority.destinationAuthority.rank ≤ request.authority.sourceAuthority.rank) &&
  decide (request.authority.destinationFailure ≥ request.authority.sourceFailure) &&
  decide (request.authority.sourceWorld = request.authority.destinationWorld) &&
  decide (request.authority.sourceConditioning = request.authority.destinationConditioning) &&
  decide (request.authority.modelMap = some request.correspondence.model.evidence) &&
  decide (request.authority.discrepancy = request.correspondenceError) &&
  match transportedValues request sourceSet with
  | [first, second] => decide (request.authority.lower ≤ first ∧ second ≤ request.authority.upper)
  | _ => false

def Request.Valid (request : Request) (sourceSet destinationSet : TargetSet) : Bool :=
  request.validBool sourceSet destinationSet

def decodeOuterModel (value : Value) : Option (ℚ × ℚ × String) := do
  let fields ← object? ["identity", "source_digest", "study_sampling", "target"] value
  literal? "synthetic-climate-preservation-identification/v1" (← field? fields "identity")
  let root ← IdentificationSource.digest? (← field? fields "source_digest")
  literal? "synthetic" (← field? fields "study_sampling")
  let target ← object? ["target_id", "canonical_meaning", "display_unit", "unit_scale",
    "unit_offset", "source_digest", "dimension"] (← field? fields "target")
  literal? "diversity-change" (← field? target "target_id")
  literal? "diversity-index/v1" (← field? target "canonical_meaning")
  literal? "centi-index" (← field? target "display_unit")
  let scale ← rational? (← field? target "unit_scale")
  let offset ← rational? (← field? target "unit_offset")
  literal? preservationDigest (← field? target "source_digest")
  zeroDimension? (← field? target "dimension")
  if 0 < scale then some (scale, offset, root) else none

def decodeOuter (value : Value) : Option Outer := do
  let fields ← object? ["format", "model", "historical_uq", "worlds",
    "discriminating_observations", "causal_identification", "claim", "target_transport"] value
  literal? "scicert-historical-identification/0.1" (← field? fields "format")
  let (scale, offset, modelRoot) ← decodeOuterModel (← field? fields "model")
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
    let base : IdentificationSource.Packet := ⟨scale, offset, historical, climateWorld,
      preservationWorld, temperatureObservation, biologicalObservation,
      ← decodeClaim (← field? fields "claim")⟩
    some ⟨base, modelRoot, ← decodeRequest (← field? fields "target_transport")⟩
  | _, _ => none

def TransportedPacket.Valid (packet : TransportedPacket) : Bool :=
  decide packet.outer.base.Valid &&
  packet.outer.transport.Valid packet.sourceSet packet.destinationSet &&
  decide (packet.outer.modelRoot = packet.outer.transport.destination.model.root) &&
  decide (packet.outer.base.preservation.target < packet.outer.base.climate.target) &&
  decide (packet.destinationSet.values =
    [packet.outer.base.preservation.target, packet.outer.base.climate.target])

def transportResult (request : Request) (sourceSet destinationSet : TargetSet) :
    TransportReplayResult :=
  ⟨request.source.model.root, request.destination.model.root,
    request.sourceTargetRoot, request.destinationTargetRoot, sourceSet.values,
    transportedValues request sourceSet, destinationSet.values, request.destinationEstimate,
    request.correspondenceError, destinationError request, "set-valued",
    request.authority.destinationAuthority.text, request.authority.destinationFailure,
    [⟨"conductivity", request.correspondence.model.scale, request.correspondence.model.offset,
      request.correspondence.model.evidence⟩,
     ⟨"forcing", request.correspondence.regime.scale, request.correspondence.regime.offset,
      request.correspondence.regime.evidence⟩,
     ⟨"gain", request.correspondence.instrument.scale, request.correspondence.instrument.offset,
      request.correspondence.instrument.evidence⟩],
    [⟨sourceSet.programDigest, sourceSet.requestDigest, sourceSet.modelRoot⟩,
     ⟨destinationSet.programDigest, destinationSet.requestDigest, destinationSet.modelRoot⟩]⟩

def replayResult (packet : TransportedPacket) : TransportedReplayResult :=
  ⟨IdentificationSource.replayResult packet.outer.base,
    transportResult packet.outer.transport packet.sourceSet packet.destinationSet⟩

def decodeReplay (sourceSetValue destinationSetValue modelEvidence regimeEvidence
    instrumentEvidence outerValue : Value) : Option TransportedReplayResult := do
  let outer ← decodeOuter outerValue
  let sourceSet ← decodeTargetSet outer.transport.source sourceSetValue
  let destinationSet ← decodeTargetSet outer.transport.destination destinationSetValue
  decodeModelEvidence outer.transport.source.model outer.transport.destination.model
    outer.transport.correspondence.model modelEvidence
  decodeRegimeEvidence outer.transport.source.regime outer.transport.destination.regime
    outer.transport.correspondence.regime regimeEvidence
  decodeInstrumentEvidence outer.transport.source.instrument outer.transport.destination.instrument
    outer.transport.correspondence.instrument instrumentEvidence
  let packet : TransportedPacket := ⟨outer, sourceSet, destinationSet⟩
  if packet.Valid then some (replayResult packet) else none

def decodeValueBytes (bytes : List UInt8) (limits : Limits) : Option Value :=
  Fields.decodeBytes (fun value => some value) bytes limits

def decodeBytes (outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
    regimeEvidenceBytes instrumentEvidenceBytes : List UInt8) (limits : Limits) :
    Option TransportedReplayResult := do
  let sourceSet ← decodeValueBytes sourceSetBytes limits
  let destinationSet ← decodeValueBytes destinationSetBytes limits
  let modelEvidence ← decodeValueBytes modelEvidenceBytes limits
  let regimeEvidence ← decodeValueBytes regimeEvidenceBytes limits
  let instrumentEvidence ← decodeValueBytes instrumentEvidenceBytes limits
  Fields.decodeBytes
    (decodeReplay sourceSet destinationSet modelEvidence regimeEvidence instrumentEvidence)
    outerBytes limits

def Meaning (outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
    regimeEvidenceBytes instrumentEvidenceBytes : List UInt8) (limits : Limits)
    (requested : TransportedReplayResult) : Prop :=
  ∃ outer sourceSet destinationSet modelEvidence regimeEvidence instrumentEvidence,
    Grammar.ByteDocument outerBytes outer ∧ Grammar.Admissible limits outerBytes outer ∧
    Grammar.ByteDocument sourceSetBytes sourceSet ∧
      Grammar.Admissible limits sourceSetBytes sourceSet ∧
    Grammar.ByteDocument destinationSetBytes destinationSet ∧
      Grammar.Admissible limits destinationSetBytes destinationSet ∧
    Grammar.ByteDocument modelEvidenceBytes modelEvidence ∧
      Grammar.Admissible limits modelEvidenceBytes modelEvidence ∧
    Grammar.ByteDocument regimeEvidenceBytes regimeEvidence ∧
      Grammar.Admissible limits regimeEvidenceBytes regimeEvidence ∧
    Grammar.ByteDocument instrumentEvidenceBytes instrumentEvidence ∧
      Grammar.Admissible limits instrumentEvidenceBytes instrumentEvidence ∧
    decodeReplay sourceSet destinationSet modelEvidence regimeEvidence instrumentEvidence outer =
      some requested

theorem decodeValueBytes_sound {bytes limits value}
    (accepted : decodeValueBytes bytes limits = some value) :
    Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value := by
  obtain ⟨decoded, grammar, resources, meaning⟩ := Fields.decodeBytes_sound accepted
  cases meaning
  exact ⟨grammar, resources⟩

theorem decodeBytes_sound {outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
    regimeEvidenceBytes instrumentEvidenceBytes limits requested}
    (accepted : decodeBytes outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
      regimeEvidenceBytes instrumentEvidenceBytes limits = some requested) :
    Meaning outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
      regimeEvidenceBytes instrumentEvidenceBytes limits requested := by
  unfold decodeBytes at accepted
  cases sourceDecoded : decodeValueBytes sourceSetBytes limits with
  | none => simp [sourceDecoded] at accepted
  | some sourceSet =>
    cases destinationDecoded : decodeValueBytes destinationSetBytes limits with
    | none => simp [sourceDecoded, destinationDecoded] at accepted
    | some destinationSet =>
      cases modelDecoded : decodeValueBytes modelEvidenceBytes limits with
      | none => simp [sourceDecoded, destinationDecoded, modelDecoded] at accepted
      | some modelEvidence =>
        cases regimeDecoded : decodeValueBytes regimeEvidenceBytes limits with
        | none => simp [sourceDecoded, destinationDecoded, modelDecoded, regimeDecoded] at accepted
        | some regimeEvidence =>
          cases instrumentDecoded : decodeValueBytes instrumentEvidenceBytes limits with
          | none => simp [sourceDecoded, destinationDecoded, modelDecoded, regimeDecoded,
              instrumentDecoded] at accepted
          | some instrumentEvidence =>
            simp only [sourceDecoded, destinationDecoded, modelDecoded, regimeDecoded,
              instrumentDecoded] at accepted
            obtain ⟨outer, outerGrammar, outerResources, decoded⟩ :=
              Fields.decodeBytes_sound accepted
            exact ⟨outer, sourceSet, destinationSet, modelEvidence, regimeEvidence,
              instrumentEvidence, outerGrammar, outerResources,
              (decodeValueBytes_sound sourceDecoded).1, (decodeValueBytes_sound sourceDecoded).2,
              (decodeValueBytes_sound destinationDecoded).1,
              (decodeValueBytes_sound destinationDecoded).2,
              (decodeValueBytes_sound modelDecoded).1, (decodeValueBytes_sound modelDecoded).2,
              (decodeValueBytes_sound regimeDecoded).1, (decodeValueBytes_sound regimeDecoded).2,
              (decodeValueBytes_sound instrumentDecoded).1,
              (decodeValueBytes_sound instrumentDecoded).2, decoded⟩

structure OriginalCertificate (outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
    regimeEvidenceBytes instrumentEvidenceBytes : List UInt8) (limits : Limits)
    (requested : TransportedReplayResult) where
  result : TransportedReplayResult
  packet_decoded : decodeBytes outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
    regimeEvidenceBytes instrumentEvidenceBytes limits = some result
  exact_result : result = requested

theorem OriginalCertificate.source_meaning {outerBytes sourceSetBytes destinationSetBytes
    modelEvidenceBytes regimeEvidenceBytes instrumentEvidenceBytes limits requested}
    (certificate : OriginalCertificate outerBytes sourceSetBytes destinationSetBytes
      modelEvidenceBytes regimeEvidenceBytes instrumentEvidenceBytes limits requested) :
    Meaning outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
      regimeEvidenceBytes instrumentEvidenceBytes limits requested := by
  rw [← certificate.exact_result]
  exact decodeBytes_sound certificate.packet_decoded

theorem OriginalCertificate.sound {outerBytes sourceSetBytes destinationSetBytes
    modelEvidenceBytes regimeEvidenceBytes instrumentEvidenceBytes limits requested}
    (certificate : OriginalCertificate outerBytes sourceSetBytes destinationSetBytes
      modelEvidenceBytes regimeEvidenceBytes instrumentEvidenceBytes limits requested) :
    Meaning outerBytes sourceSetBytes destinationSetBytes modelEvidenceBytes
      regimeEvidenceBytes instrumentEvidenceBytes limits requested := certificate.source_meaning

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.Historical.IdentificationTransportSource
