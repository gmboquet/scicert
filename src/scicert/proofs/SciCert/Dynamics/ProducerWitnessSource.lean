import SciCert.Dynamics.ProducerWitness
import SciCert.Wire.Fields

/-! Strict original-byte decoding for the bounded independent-producer family.
Every field of the source, producer output and reference output is consumed.
The fast affine offset is decoded once and shared by all three documents.  SHA-256
strings are explicit host-bound parameters; numerical interpretation remains in
Lean.  The native scope is the retained one-macro/two-micro affine family only. -/
namespace SciCert.Dynamics.ProducerWitnessSource

open SciCert.Wire
open SciCert.Dynamics.ProducerWitness

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 4096
abbrev array? := @Fields.array?

/-- Host-recomputed content identities, bound to the original decoded documents. -/
structure DigestBinding where
  source : String
  producerModel : String
  referenceModel : String
  producerStage : String
  producerState : String
  initialReferenceState : String
  finalReferenceState : String

def rationals? (expected : List ℚ) (value : Value) : Option Unit := do
  let actual ← array? rational? value
  if actual = expected then some () else none

def naturalLiteral? (expected : Nat) (value : Value) : Option Unit := do
  let actual ← natural? 256 value
  if actual = expected then some () else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def literals? : List String → Value → Option Unit
  | [], .array [] => some ()
  | expected :: rest, .array (value :: values) => do
      literal? expected value
      literals? rest (.array values)
  | _, _ => none

def emptyArray? : Value → Option Unit
  | .array [] => some ()
  | _ => none

def decodeSlowModel (value : Value) : Option Unit := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  rationalLiteral? (-1) (← field? fields "self_rate")
  rationalLiteral? (1 / 2) (← field? fields "other_rate")
  rationalLiteral? 1 (← field? fields "offset")

/-- Decode the only parametric model coefficient; no baseline value is assigned. -/
def decodeFastModel (value : Value) : Option ℚ := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  rationalLiteral? (-2) (← field? fields "self_rate")
  rationalLiteral? (-1 / 4) (← field? fields "other_rate")
  rational? (← field? fields "offset")

def decodeModels (value : Value) : Option ℚ := do
  let fields ← object? ["slow", "fast"] value
  decodeSlowModel (← field? fields "slow")
  decodeFastModel (← field? fields "fast")

def decodeModelsAt (fastOffset : ℚ) (value : Value) : Option Unit := do
  let actual ← decodeModels value
  if actual = fastOffset then some () else none

def decodeInitialState (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  rationalLiteral? 0 (← field? fields "slow")
  rationalLiteral? 0 (← field? fields "fast")

def decodeInterval (value : Value) : Option Unit := do
  let fields ← object? ["lower", "upper"] value
  rationalLiteral? (-2) (← field? fields "lower")
  rationalLiteral? 2 (← field? fields "upper")

def decodeDomain (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  decodeInterval (← field? fields "slow")
  decodeInterval (← field? fields "fast")

def decodeGronwall (value : Value) : Option Unit := do
  let fields ← object? ["series_degree", "growth_bound", "accuracy_bound"] value
  naturalLiteral? 64 (← field? fields "series_degree")
  rationalLiteral? 100 (← field? fields "growth_bound")
  rationalLiteral? 100 (← field? fields "accuracy_bound")

def decodeObservation (value : Value) : Option Unit := do
  let fields ← object? ["linear", "offset"] value
  let actual ← array? (array? rational?) (← field? fields "linear")
  if actual ≠ [[1, 1 / 2], [-1 / 4, 1]] then none
  rationals? [1 / 10, -1 / 5] (← field? fields "offset")

/-- Complete bounded source decoding, returning its shared fast affine offset. -/
def decodeSource (value : Value) : Option ℚ := do
  let fields ← object? ["format", "case_id", "model", "initial_time", "initial_state",
    "final_time", "macro_steps", "micro_steps", "observation_times", "observation",
    "domain", "gronwall", "reference_series_degree"] value
  literal? "scicert-e2e-affine-source/0.1" (← field? fields "format")
  literal? "e2e-geoscience/native-producer-witness-v1" (← field? fields "case_id")
  let fastOffset ← decodeModels (← field? fields "model")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  rationalLiteral? (1 / 8) (← field? fields "final_time")
  naturalLiteral? 1 (← field? fields "macro_steps")
  naturalLiteral? 2 (← field? fields "micro_steps")
  rationals? [0, 1 / 8] (← field? fields "observation_times")
  decodeObservation (← field? fields "observation")
  decodeDomain (← field? fields "domain")
  decodeGronwall (← field? fields "gronwall")
  naturalLiteral? 8 (← field? fields "reference_series_degree")
  some fastOffset

def decodeExecution (value : Value) : Option Unit := do
  let fields ← object? ["status"] value
  literal? "COMPLETED" (← field? fields "status")

def decodeNotEstablished (value : Value) : Option Unit :=
  literals? ["real_observation_validation", "physical_model_qualification",
    "complete_e2e_pipeline", "production_admission"] value

def decodeProducerField (time slow fast : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["time", "slow", "fast"] value
  rationalLiteral? time (← field? fields "time")
  rationalLiteral? slow (← field? fields "slow")
  rationalLiteral? fast (← field? fields "fast")

def decodeProducerFields (data : ProducerData) (value : Value) : Option Unit := do
  match value with
  | .array [initial, final] =>
      decodeProducerField 0 0 0 initial
      decodeProducerField (1 / 8) data.slowNext data.fastFinal final
  | _ => none

def decodeObservationRow (time first second : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["time", "values"] value
  rationalLiteral? time (← field? fields "time")
  rationals? [first, second] (← field? fields "values")

def decodeObservations (time first0 second0 first1 second1 : ℚ) (value : Value) : Option Unit := do
  match value with
  | .array [initial, final] =>
      decodeObservationRow 0 first0 second0 initial
      decodeObservationRow time first1 second1 final
  | _ => none

def decodeProducerObservations (data : ProducerData) (value : Value) : Option Unit :=
  decodeObservations (1 / 8) (observeSlow 0 0) (observeFast 0 0)
    (observeSlow data.slowNext data.fastFinal) (observeFast data.slowNext data.fastFinal) value

def decodeProducerVerification (value : Value) : Option ℚ := do
  let fields ← object? ["status", "final_time", "trajectory_error"] value
  literal? "BOUND_VERIFIED" (← field? fields "status")
  rationalLiteral? (1 / 8) (← field? fields "final_time")
  rational? (← field? fields "trajectory_error")

def decodeProducerStage (digests : DigestBinding) (trajectoryError : ℚ)
    (value : Value) : Option ProducerData := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "micro_steps",
    "slow_state", "fast_states", "defect_bound", "roundoff_bound"] value
  literal? digests.producerStage (← field? fields "stage_digest")
  literal? digests.producerState (← field? fields "state_digest")
  rationalLiteral? 0 (← field? fields "start")
  rationalLiteral? (1 / 8) (← field? fields "end")
  naturalLiteral? 2 (← field? fields "micro_steps")
  rationalLiteral? 0 (← field? fields "roundoff_bound")
  match (← field? fields "fast_states") with
  | .array [fast0, fast1, fast2] =>
      rationalLiteral? 0 fast0
      some ⟨← rational? fast1, ← rational? fast2,
        ← rational? (← field? fields "slow_state"),
        ← rational? (← field? fields "defect_bound"), trajectoryError⟩
  | _ => none

def decodeProducerDynamics (digests : DigestBinding) (fastOffset trajectoryError : ℚ)
    (value : Value) : Option ProducerData := do
  let fields ← object? ["format", "model_digest", "scheme", "models", "domain",
    "initial_time", "initial_slow", "initial_fast", "initial_error", "stages", "events",
    "gronwall"] value
  literal? "scicert-multirate-coupling/0.1" (← field? fields "format")
  literal? digests.producerModel (← field? fields "model_digest")
  literal? "frozen-slow-fast-micro-slow-macro/v1" (← field? fields "scheme")
  decodeModelsAt fastOffset (← field? fields "models")
  decodeDomain (← field? fields "domain")
  rationalLiteral? 0 (← field? fields "initial_time")
  rationalLiteral? 0 (← field? fields "initial_slow")
  rationalLiteral? 0 (← field? fields "initial_fast")
  rationalLiteral? 0 (← field? fields "initial_error")
  let data ← match (← field? fields "stages") with
    | .array [stage] => decodeProducerStage digests trajectoryError stage
    | _ => none
  emptyArray? (← field? fields "events")
  decodeGronwall (← field? fields "gronwall")
  some data

/-- Complete producer result decoding, including all derived output fields. -/
def decodeProducer (digests : DigestBinding) (fastOffset : ℚ)
    (value : Value) : Option ProducerData := do
  let fields ← object? ["format", "case_id", "source_digest", "implementation", "execution",
    "raw_observations", "candidate_field", "trajectory", "dynamics_witness", "verification",
    "not_established"] value
  literal? "scicert-e2e-producer-output/0.1" (← field? fields "format")
  literal? "e2e-geoscience/native-producer-witness-v1" (← field? fields "case_id")
  literal? digests.source (← field? fields "source_digest")
  literal? "explicit-euler-frozen-slow-fast-micro-slow-macro/v1" (← field? fields "implementation")
  decodeExecution (← field? fields "execution")
  let error ← decodeProducerVerification (← field? fields "verification")
  let data ← decodeProducerDynamics digests fastOffset error (← field? fields "dynamics_witness")
  decodeProducerObservations data (← field? fields "raw_observations")
  decodeProducerFields data (← field? fields "candidate_field")
  decodeProducerFields data (← field? fields "trajectory")
  decodeNotEstablished (← field? fields "not_established")
  some data

def decodeReferenceField (time slow fast : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["time", "state"] value
  rationalLiteral? time (← field? fields "time")
  rationals? [slow, fast] (← field? fields "state")

def decodeReferenceFields (data : ReferenceData) (value : Value) : Option Unit := do
  match value with
  | .array [initial, final] =>
      decodeReferenceField 0 0 0 initial
      decodeReferenceField (1 / 8) data.slow data.fast final
  | _ => none

def decodeReferenceObservations (data : ReferenceData) (value : Value) : Option Unit :=
  decodeObservations (1 / 8) (observeSlow 0 0) (observeFast 0 0)
    (observeSlow data.slow data.fast) (observeFast data.slow data.fast) value

def decodeInitialReferenceState (digests : DigestBinding) (value : Value) : Option Unit := do
  let fields ← object? ["time", "state", "truncation_bound", "state_digest"] value
  rationalLiteral? 0 (← field? fields "time")
  rationals? [0, 0] (← field? fields "state")
  rationals? [0, 0] (← field? fields "truncation_bound")
  literal? digests.initialReferenceState (← field? fields "state_digest")

def decodeFinalReferenceState (digests : DigestBinding) (value : Value) : Option ReferenceData := do
  let fields ← object? ["time", "state", "truncation_bound", "state_digest"] value
  rationalLiteral? (1 / 8) (← field? fields "time")
  literal? digests.finalReferenceState (← field? fields "state_digest")
  match (← field? fields "state"), (← field? fields "truncation_bound") with
  | .array [slow, fast], .array [tail0, tail1] =>
      let data : ReferenceData := ⟨← rational? slow, ← rational? fast, ← rational? tail0⟩
      rationalLiteral? data.tail tail1
      some data
  | _, _ => none

def decodeReferenceWitness (digests : DigestBinding) (value : Value) : Option ReferenceData := do
  let fields ← object? ["format", "source_digest", "model_digest", "series_degree",
    "initial_time", "initial_state", "states"] value
  literal? "scicert-e2e-affine-reference-witness/0.1" (← field? fields "format")
  literal? digests.source (← field? fields "source_digest")
  literal? digests.referenceModel (← field? fields "model_digest")
  naturalLiteral? 8 (← field? fields "series_degree")
  rationalLiteral? 0 (← field? fields "initial_time")
  decodeInitialState (← field? fields "initial_state")
  match (← field? fields "states") with
  | .array [initial, final] =>
      decodeInitialReferenceState digests initial
      decodeFinalReferenceState digests final
  | _ => none

def decodeReferenceVerification (data : ReferenceData) (value : Value) : Option Unit := do
  let fields ← object? ["status", "scheme", "max_truncation_error"] value
  literal? "BOUND_VERIFIED" (← field? fields "status")
  literal? "augmented-affine-matrix-exponential-rational-taylor/v1" (← field? fields "scheme")
  rationalLiteral? data.tail (← field? fields "max_truncation_error")

/-- Complete reference result decoding, including the reported truncation result. -/
def decodeReference (digests : DigestBinding) (value : Value) : Option ReferenceData := do
  let fields ← object? ["format", "case_id", "source_digest", "implementation", "execution",
    "raw_observations", "candidate_field", "trajectory", "reference_witness", "verification",
    "not_established"] value
  literal? "scicert-e2e-reference-output/0.1" (← field? fields "format")
  literal? "e2e-geoscience/native-producer-witness-v1" (← field? fields "case_id")
  literal? digests.source (← field? fields "source_digest")
  literal? "augmented-affine-matrix-exponential-rational-taylor/v1" (← field? fields "implementation")
  decodeExecution (← field? fields "execution")
  let data ← decodeReferenceWitness digests (← field? fields "reference_witness")
  decodeReferenceObservations data (← field? fields "raw_observations")
  decodeReferenceFields data (← field? fields "candidate_field")
  decodeReferenceFields data (← field? fields "trajectory")
  decodeReferenceVerification data (← field? fields "verification")
  decodeNotEstablished (← field? fields "not_established")
  some data

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed meaning shares one offset and one digest binding across all documents. -/
def Meaning (digests : DigestBinding) (sourceBytes producerBytes referenceBytes : List UInt8)
    (limits : Limits) (fastOffset : ℚ) (claimed : Claim) : Prop :=
  ∃ source producer reference,
    Grammar.ByteDocument sourceBytes source ∧ Grammar.Admissible limits sourceBytes source ∧
    decodeSource source = some fastOffset ∧
    Grammar.ByteDocument producerBytes producer ∧ Grammar.Admissible limits producerBytes producer ∧
    decodeProducer digests fastOffset producer = some claimed.producer ∧
    Grammar.ByteDocument referenceBytes reference ∧ Grammar.Admissible limits referenceBytes reference ∧
    decodeReference digests reference = some claimed.reference ∧ Valid fastOffset claimed

structure OriginalCertificate (digests : DigestBinding)
    (sourceBytes producerBytes referenceBytes : List UInt8)
    (limits : Limits) (fastOffset : ℚ) (claimed : Claim) where
  source_decoded : decodeBytes decodeSource sourceBytes limits = some fastOffset
  producer_decoded : decodeBytes (decodeProducer digests fastOffset) producerBytes limits =
    some claimed.producer
  reference_decoded : decodeBytes (decodeReference digests) referenceBytes limits =
    some claimed.reference
  valid : Valid fastOffset claimed

theorem OriginalCertificate.source_meaning
    {digests sourceBytes producerBytes referenceBytes limits fastOffset claimed}
    (certificate : OriginalCertificate digests sourceBytes producerBytes referenceBytes
      limits fastOffset claimed) :
    Meaning digests sourceBytes producerBytes referenceBytes limits fastOffset claimed := by
  obtain ⟨source, sourceGrammar, sourceResources, sourceDecoded⟩ :=
    decodeBytes_sound certificate.source_decoded
  obtain ⟨producer, producerGrammar, producerResources, producerDecoded⟩ :=
    decodeBytes_sound certificate.producer_decoded
  obtain ⟨reference, referenceGrammar, referenceResources, referenceDecoded⟩ :=
    decodeBytes_sound certificate.reference_decoded
  exact ⟨source, producer, reference, sourceGrammar, sourceResources, sourceDecoded,
    producerGrammar, producerResources, producerDecoded,
    referenceGrammar, referenceResources, referenceDecoded, certificate.valid⟩

theorem valid_correct {fastOffset : ℚ} {claimed : Claim}
    (valid : Valid fastOffset claimed) : claimed.correct fastOffset := valid

theorem meaning_correct {digests sourceBytes producerBytes referenceBytes limits fastOffset claimed}
    (meaning : Meaning digests sourceBytes producerBytes referenceBytes limits fastOffset claimed) :
    claimed.correct fastOffset := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, valid⟩ := meaning
  exact valid_correct valid

theorem OriginalCertificate.sound
    {digests sourceBytes producerBytes referenceBytes limits fastOffset claimed}
    (certificate : OriginalCertificate digests sourceBytes producerBytes referenceBytes
      limits fastOffset claimed) :
    Meaning digests sourceBytes producerBytes referenceBytes limits fastOffset claimed ∧
      claimed.correct fastOffset :=
  ⟨certificate.source_meaning, valid_correct certificate.valid⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms valid_correct
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.ProducerWitnessSource
