import SciCert.Dynamics.ForcedMultirateSource

set_option maxHeartbeats 4000000

/-! Strict original-byte decoding for the retained variable-ratio two-stage
forced history. The outer packet reuses the one-stage field decoders and the
existing two-stage affine certificate; only the changed schedule, realized
observations, identities and second forcing stage are added here. -/
namespace SciCert.Dynamics.ForcedMultirateTwoStepSource

open SciCert.Wire
open SciCert.Dynamics.ForcedMultirate

abbrev Claim := TwoStepClaim
abbrev Valid := TwoStepValid
abbrev expectedClaim := expectedTwoStepClaim
abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev naturalLiteral? := ForcedMultirateSource.naturalLiteral?
abbrev rationalLiteral? := ForcedMultirateSource.rationalLiteral?
abbrev rationalPair? := ForcedMultirateSource.rationalPair?
abbrev decodeObservation := ForcedMultirateSource.decodeObservation
abbrev decodeInitialState := ForcedMultirateSource.decodeInitialState
abbrev decodeField := ForcedMultirateSource.decodeField
abbrev decodeObservationRow := ForcedMultirateSource.decodeObservationRow
abbrev decodeExecution := ForcedMultirateSource.decodeExecution
abbrev decodeNotEstablished := ForcedMultirateSource.decodeNotEstablished
abbrev decodeBytes := @Fields.decodeBytes

def decodeObservationTimes (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    rationalLiteral? 0 initial
    rationalLiteral? (1 / 2) middle
    rationalLiteral? (3 / 4) final
  | _ => none

def decodeStageDurations (value : Value) : Option Unit := do
  match value with
  | .array [first, second] =>
    rationalLiteral? (1 / 2) first
    rationalLiteral? (1 / 4) second
  | _ => none

def decodeMicroStepRatios (value : Value) : Option Unit := do
  match value with
  | .array [first, second] =>
    naturalLiteral? 2 first
    naturalLiteral? 1 second
  | _ => none

/-- The staged source form is disjoint from the legacy scalar source form. -/
def decodeSource (value : Value) : Option Unit := do
  let fields ← object? ["format", "case_id", "model", "initial_time", "initial_state",
    "final_time", "macro_steps", "stage_durations", "micro_step_ratios",
    "observation_times", "observation", "domain", "gronwall", "reference_series_degree"] value
  literal? "scicert-e2e-affine-source/0.1" (← field? fields "format")
  literal? "forced-multirate-native/affine-variable-ratio-two-stage-v1"
    (← field? fields "case_id")
  AffineMultirateSource.decodeModels (← field? fields "model")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  rationalLiteral? (3 / 4) (← field? fields "final_time")
  naturalLiteral? 2 (← field? fields "macro_steps")
  decodeStageDurations (← field? fields "stage_durations")
  decodeMicroStepRatios (← field? fields "micro_step_ratios")
  decodeObservationTimes (← field? fields "observation_times")
  decodeObservation (← field? fields "observation")
  AffineMultirateSource.decodeDomain (← field? fields "domain")
  AffineMultirateSource.decodeGronwall (← field? fields "gronwall")
  naturalLiteral? 64 (← field? fields "reference_series_degree")

def decodeCandidateField (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    decodeField 0 0 0 initial
    decodeField (1 / 2) (35 / 64) (3 / 16) middle
    decodeField (3 / 4) (5597 / 8192) (189 / 1024) final
  | _ => none

abbrev decodeTrajectory := decodeCandidateField

def decodeRawObservations (value : Value) : Option Unit := do
  match value with
  | .array [initial, middle, final] =>
    decodeObservationRow 0 (1 / 10) (-1 / 5) initial
    decodeObservationRow (1 / 2) (237 / 320) (-191 / 1280) middle
    decodeObservationRow (3 / 4) (35861 / 40960) (-30513 / 163840) final
  | _ => none

/-- Exact host rendering of the rational two-stage trajectory recurrence. -/
def trajectoryErrorText : String :=
  "3134000606131364150055737593920280661572660843119717613574127097966250862578574943274287079460175754875910012729366515798012469328346885553581806000624452932713104157135289273075862449577300845644775040964673711074798151654729940149028548225872580961839214970446252075063234760627746347593891/320090018454748131132489131714928180087118044537242235293569836891588117170802134812986518612740523443603917053852429893130364934685771080827178929576000137260094267806772138291576570284827202033166706076644492718326368986341836304174898154093843107944647465369600000000000000000000000000000"

def decodeVerification (value : Value) : Option Unit := do
  let fields ← object? ["status", "final_time", "trajectory_error"] value
  literal? "BOUND_VERIFIED" (← field? fields "status")
  rationalLiteral? (3 / 4) (← field? fields "final_time")
  literal? trajectoryErrorText (← field? fields "trajectory_error")

def sourceDigest : String :=
  "sha256:6ff47b2a7a223506d5d5f1dcb57483ec4d725c62108f841c1afc830eff5c0e42"
def forcingSourceDigest : String :=
  "sha256:96b7fdd4a081ab41260d80a058fb92dc595f56829597730f7333e1cfe0402e39"
def historyDigest : String :=
  "sha256:fa1ed6bcb7cad73fd43bf1467d07d680afedc855c60082c4834eefc1bdc0a959"

/-- Reuse the existing variable-ratio affine decoder for the nested witness. -/
def decodeProducer (value : Value) : Option AffineMultirateTwoStepSource.Claim := do
  let fields ← object? ["format", "case_id", "source_digest", "implementation", "execution",
    "raw_observations", "candidate_field", "trajectory", "dynamics_witness", "verification",
    "not_established"] value
  literal? "scicert-e2e-producer-output/0.1" (← field? fields "format")
  literal? "forced-multirate-native/affine-variable-ratio-two-stage-v1"
    (← field? fields "case_id")
  literal? sourceDigest (← field? fields "source_digest")
  literal? "explicit-euler-frozen-slow-fast-micro-slow-macro/v1"
    (← field? fields "implementation")
  decodeExecution (← field? fields "execution")
  decodeRawObservations (← field? fields "raw_observations")
  decodeCandidateField (← field? fields "candidate_field")
  decodeTrajectory (← field? fields "trajectory")
  let dynamics ← AffineMultirateTwoStepSource.decodePacket (← field? fields "dynamics_witness")
  decodeVerification (← field? fields "verification")
  decodeNotEstablished (← field? fields "not_established")
  some dynamics

def decodeSecondForcingStage (value : Value) : Option Unit := do
  let fields ← object? ["stage_digest", "exchange_lag", "lower", "upper"] value
  literal? AffineMultirateTwoStepSource.secondStageDigest (← field? fields "stage_digest")
  rationalLiteral? (1 / 4) (← field? fields "exchange_lag")
  rationalLiteral? (999 / 1000) (← field? fields "lower")
  rationalLiteral? (1001 / 1000) (← field? fields "upper")

def decodeForcing (value : Value) : Option Unit := do
  let fields ← object? ["format", "source_digest", "component", "stages"] value
  literal? "scicert-e2e-forcing-enclosure/0.1" (← field? fields "format")
  literal? forcingSourceDigest (← field? fields "source_digest")
  literal? "slow" (← field? fields "component")
  match (← field? fields "stages") with
  | .array [first, second] =>
    ForcedMultirateSource.decodeForcingStage first
    decodeSecondForcingStage second
  | _ => none

/-- Complete original-byte envelope decoding with no trusted host parameters. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "history_digest", "source", "producer_output",
    "forcing_enclosure", "output_tolerance"] value
  literal? "scicert-forced-multirate-history/0.1" (← field? fields "format")
  literal? historyDigest (← field? fields "history_digest")
  decodeSource (← field? fields "source")
  let dynamics ← decodeProducer (← field? fields "producer_output")
  decodeForcing (← field? fields "forcing_enclosure")
  rationalLiteral? 20 (← field? fields "output_tolerance")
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
  exact two_step_valid_correct valid

theorem OriginalCertificate.sound {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed ∧ claimed.correct :=
  ⟨certificate.source_meaning, meaning_correct certificate.source_meaning⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.ForcedMultirateTwoStepSource
