import SciCert.Dynamics.ForcedMultirate
import SciCert.Wire.Fields

/-! Strict original-byte decoder for the retained one-stage forced history.
Every source, producer, witness, enclosure and tolerance field is checked. -/
namespace SciCert.Dynamics.ForcedMultirateSource

open SciCert.Wire
open SciCert.Dynamics.ForcedMultirate

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256
abbrev decodeBytes := @Fields.decodeBytes

def naturalLiteral? (expected : Nat) (value : Value) : Option Unit := do
  let actual ← natural? 256 value
  if actual = expected then some () else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def rationalPair? (first second : ℚ) (value : Value) : Option Unit := do
  match value with
  | .array [left, right] =>
    rationalLiteral? first left
    rationalLiteral? second right
  | _ => none

def observationTimes? (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    rationalLiteral? 0 initial
    rationalLiteral? (1 / 4) middle
    rationalLiteral? (1 / 2) final
  | _ => none

def decodeObservation (value : Value) : Option Unit := do
  let fields ← object? ["linear", "offset"] value
  match (← field? fields "linear") with
  | .array [first, second] =>
    rationalPair? 1 (1 / 2) first
    rationalPair? (-1 / 4) 1 second
    rationalPair? (1 / 10) (-1 / 5) (← field? fields "offset")
  | _ => none

def decodeInitialState (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  rationalLiteral? 0 (← field? fields "slow")
  rationalLiteral? 0 (← field? fields "fast")

/-- The external source and nested affine witness share exact model/domain data. -/
def decodeSource (value : Value) : Option Unit := do
  let fields ← object? ["format", "case_id", "model", "initial_time", "initial_state",
    "final_time", "macro_steps", "micro_steps", "observation_times", "observation",
    "domain", "gronwall", "reference_series_degree"] value
  literal? "scicert-e2e-affine-source/0.1" (← field? fields "format")
  literal? "forced-multirate-native/affine-one-stage-v1" (← field? fields "case_id")
  AffineMultirateSource.decodeModels (← field? fields "model")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  rationalLiteral? (1 / 2) (← field? fields "final_time")
  naturalLiteral? 1 (← field? fields "macro_steps")
  naturalLiteral? 2 (← field? fields "micro_steps")
  observationTimes? (← field? fields "observation_times")
  decodeObservation (← field? fields "observation")
  AffineMultirateSource.decodeDomain (← field? fields "domain")
  AffineMultirateSource.decodeGronwall (← field? fields "gronwall")
  naturalLiteral? 64 (← field? fields "reference_series_degree")

def decodeField (time slow fast : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["time", "slow", "fast"] value
  rationalLiteral? time (← field? fields "time")
  rationalLiteral? slow (← field? fields "slow")
  rationalLiteral? fast (← field? fields "fast")

def decodeCandidateField (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    decodeField 0 0 0 initial
    decodeField (1 / 4) (35 / 128) (1 / 8) middle
    decodeField (1 / 2) (35 / 64) (3 / 16) final
  | _ => none

def decodeTrajectory (value : Value) : Option Unit := do
  match value with
  | .array [initial, final] =>
    decodeField 0 0 0 initial
    decodeField (1 / 2) (35 / 64) (3 / 16) final
  | _ => none

def decodeObservationRow (time first second : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["time", "values"] value
  rationalLiteral? time (← field? fields "time")
  rationalPair? first second (← field? fields "values")

def decodeRawObservations (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    decodeObservationRow 0 (1 / 10) (-1 / 5) initial
    decodeObservationRow (1 / 4) (279 / 640) (-367 / 2560) middle
    decodeObservationRow (1 / 2) (237 / 320) (-191 / 1280) final
  | _ => none

def decodeExecution (value : Value) : Option Unit := do
  let fields ← object? ["status"] value
  literal? "COMPLETED" (← field? fields "status")

/-- This is the host-bound exact decimal rendering of the affine recurrence. -/
def trajectoryErrorText : String :=
  "10054581140656114670142612792255642518083533863938641227512595273093676651944237390508273785107187209582918627151412500894656156411969843/2175043200735817703584782847602530818673102018750523888773137414650245597001963474967646633791347034321596478318475581849600000000000000"

def decodeVerification (value : Value) : Option Unit := do
  let fields ← object? ["status", "final_time", "trajectory_error"] value
  literal? "BOUND_VERIFIED" (← field? fields "status")
  rationalLiteral? (1 / 2) (← field? fields "final_time")
  literal? trajectoryErrorText (← field? fields "trajectory_error")

def decodeNotEstablished (value : Value) : Option Unit := do
  match value with
  | .array [real, physical, pipeline, production] =>
    literal? "real_observation_validation" real
    literal? "physical_model_qualification" physical
    literal? "complete_e2e_pipeline" pipeline
    literal? "production_admission" production
  | _ => none

def sourceDigest : String :=
  "sha256:e0efdc9d3e1d468cc563e626455f1cb77e378e35b0803037cac8044fa57e2a89"
def forcingSourceDigest : String :=
  "sha256:84cbbc12254a5f4aa860bcc64a199ce86e9af2f32fda461ae8d5ba6b4ff8e9c9"
def historyDigest : String :=
  "sha256:6ea50d545fcd5d9a2720d436934b6bbd8aa283f93ee2f0faf6c201eac1c887c6"

/-- Reuse the existing affine decoder and certificate claim for the nested stage. -/
def decodeProducer (value : Value) : Option AffineMultirateSource.Claim := do
  let fields ← object? ["format", "case_id", "source_digest", "implementation", "execution",
    "raw_observations", "candidate_field", "trajectory", "dynamics_witness", "verification",
    "not_established"] value
  literal? "scicert-e2e-producer-output/0.1" (← field? fields "format")
  literal? "forced-multirate-native/affine-one-stage-v1" (← field? fields "case_id")
  literal? sourceDigest (← field? fields "source_digest")
  literal? "explicit-euler-frozen-slow-fast-micro-slow-macro/v1"
    (← field? fields "implementation")
  decodeExecution (← field? fields "execution")
  decodeRawObservations (← field? fields "raw_observations")
  decodeCandidateField (← field? fields "candidate_field")
  decodeTrajectory (← field? fields "trajectory")
  let dynamics ← AffineMultirateSource.decodePacket (← field? fields "dynamics_witness")
  decodeVerification (← field? fields "verification")
  decodeNotEstablished (← field? fields "not_established")
  some dynamics

def decodeForcingStage (value : Value) : Option Unit := do
  let fields ← object? ["stage_digest", "exchange_lag", "lower", "upper"] value
  literal? AffineMultirateSource.firstStageDigest (← field? fields "stage_digest")
  rationalLiteral? (1 / 2) (← field? fields "exchange_lag")
  rationalLiteral? (999 / 1000) (← field? fields "lower")
  rationalLiteral? (1001 / 1000) (← field? fields "upper")

def decodeForcing (value : Value) : Option Unit := do
  let fields ← object? ["format", "source_digest", "component", "stages"] value
  literal? "scicert-e2e-forcing-enclosure/0.1" (← field? fields "format")
  literal? forcingSourceDigest (← field? fields "source_digest")
  literal? "slow" (← field? fields "component")
  match (← field? fields "stages") with
  | .array [stage] => decodeForcingStage stage
  | _ => none

/-- Complete outer envelope decoding; no host-decoded parameter is trusted. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "history_digest", "source", "producer_output",
    "forcing_enclosure", "output_tolerance"] value
  literal? "scicert-forced-multirate-history/0.1" (← field? fields "format")
  literal? historyDigest (← field? fields "history_digest")
  decodeSource (← field? fields "source")
  let dynamics ← decodeProducer (← field? fields "producer_output")
  decodeForcing (← field? fields "forcing_enclosure")
  rationalLiteral? 10 (← field? fields "output_tolerance")
  some (expectedClaim dynamics)

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

def Meaning (packet : List UInt8) (limits : Limits) (claimed : Claim) : Prop :=
  ∃ source parameters,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket source = some parameters ∧ parameters = claimed ∧ Valid parameters

structure OriginalCertificate (packet : List UInt8) (limits : Limits) (claimed : Claim) where
  parameters : Claim
  packet_decoded : decodeBytes decodePacket packet limits = some parameters
  exact_claim : parameters = claimed
  valid : Valid parameters

theorem OriginalCertificate.source_meaning {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  exact ⟨source, certificate.parameters, grammar, resources, decoded,
    certificate.exact_claim, certificate.valid⟩

theorem meaning_correct {packet limits claimed}
    (meaning : Meaning packet limits claimed) : claimed.correct := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim]
  exact valid_correct valid

theorem OriginalCertificate.sound {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed ∧ claimed.correct :=
  ⟨certificate.source_meaning, meaning_correct certificate.source_meaning⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.ForcedMultirateSource
