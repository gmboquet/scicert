import SciCert.Statistics.SyntheticBernoulli
import SciCert.Wire.Fields

/-! Original-byte decoding for the bounded synthetic statistical computation.
SHA-256 strings are host-recomputed bindings. Lean independently decodes the
probability, sample count, raw Boolean sequence, counts and two likelihoods.
Seed-stream SHA-256 generation, code/runtime metadata and command identities are
outside this numerical native profile and remain checked by the host replay. -/
namespace SciCert.Statistics.SyntheticBernoulliSource

open SciCert.Wire
open SciCert.Statistics.SyntheticBernoulli

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 4096
abbrev array? := @Fields.array?

structure SourceData where
  probability : ℚ
  sampleCount : Nat
  deriving DecidableEq

/-- Semantic identities independently recomputed by the host from canonical JSON. -/
structure DigestBinding where
  source : String
  seedStream : String
  samples : String
  producerOutput : String
  referenceOutput : String

def naturalLiteral? (expected : Nat) (value : Value) : Option Unit := do
  let actual ← natural? 256 value
  if actual = expected then some () else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def booleanLiteral? (expected : Bool) : Value → Option Unit
  | .bool actual => if actual = expected then some () else none
  | _ => none

def arrayLength? (expected : Nat) : Value → Option Unit
  | .array entries => if entries.length = expected then some () else none
  | _ => none

def decodeBool : Value → Option Bool
  | .integer 0 => some false
  | .integer 1 => some true
  | _ => none

def decodeSource (caseIdentity seed : String) (value : Value) : Option SourceData := do
  let fields ← object? ["format", "case_id", "probability", "sample_count", "seed",
    "data_scope"] value
  literal? "scicert-w51-statistical-bernoulli-source/0.1" (← field? fields "format")
  literal? caseIdentity (← field? fields "case_id")
  literal? seed (← field? fields "seed")
  literal? "synthetic-controlled-iid-bernoulli-no-real-observations/v1"
    (← field? fields "data_scope")
  let p ← rational? (← field? fields "probability")
  let count ← natural? 16 (← field? fields "sample_count")
  if 0 ≤ p ∧ p ≤ 1 ∧ 0 < count then some ⟨p, count⟩ else none

/-- The native numerical profile checks stream shape and source correspondence.
It does not claim native SHA-256 or native distribution authority. -/
def decodeSeedStream (digests : DigestBinding) (seed : String) (source : SourceData)
    (value : Value) : Option Unit := do
  let fields ← object? ["format", "algorithm", "source_digest", "seed", "sample_count",
    "word_bits", "byte_order", "block_bytes", "blocks", "draws"] value
  literal? "scicert-w51-statistical-seed-stream/0.1" (← field? fields "format")
  literal? "sha256-counter-mode-64bit-big-endian/v1" (← field? fields "algorithm")
  literal? digests.source (← field? fields "source_digest")
  literal? seed (← field? fields "seed")
  naturalLiteral? source.sampleCount (← field? fields "sample_count")
  naturalLiteral? 64 (← field? fields "word_bits")
  literal? "big" (← field? fields "byte_order")
  naturalLiteral? 32 (← field? fields "block_bytes")
  arrayLength? ((source.sampleCount + 3) / 4) (← field? fields "blocks")
  arrayLength? source.sampleCount (← field? fields "draws")

def decodeDraw (index : Nat) (sample : Bool) (value : Value) : Option Unit := do
  let fields ← object? ["index", "block", "offset", "word", "uniform", "value"] value
  naturalLiteral? index (← field? fields "index")
  naturalLiteral? (index / 4) (← field? fields "block")
  naturalLiteral? (index % 4) (← field? fields "offset")
  naturalLiteral? (if sample then 1 else 0) (← field? fields "value")

def decodeDraws (index : Nat) : List Bool → Value → Option Unit
  | [], .array [] => some ()
  | sample :: rest, .array (draw :: draws) => do
      decodeDraw index sample draw
      decodeDraws (index + 1) rest (.array draws)
  | _, _ => none

def decodeSamples (digests : DigestBinding) (source : SourceData)
    (value : Value) : Option (List Bool) := do
  let fields ← object? ["format", "source_digest", "seed_stream_digest", "probability",
    "sample_count", "data_scope", "draws", "values", "successes", "failures",
    "raw_binary_words_retained", "real_observations"] value
  literal? "scicert-w51-statistical-raw-samples/0.1" (← field? fields "format")
  literal? digests.source (← field? fields "source_digest")
  literal? digests.seedStream (← field? fields "seed_stream_digest")
  rationalLiteral? source.probability (← field? fields "probability")
  naturalLiteral? source.sampleCount (← field? fields "sample_count")
  literal? "synthetic-controlled-iid-bernoulli-no-real-observations/v1"
    (← field? fields "data_scope")
  booleanLiteral? true (← field? fields "raw_binary_words_retained")
  booleanLiteral? false (← field? fields "real_observations")
  let samples ← array? decodeBool (← field? fields "values")
  if samples.length ≠ source.sampleCount then none
  decodeDraws 0 samples (← field? fields "draws")
  naturalLiteral? (successes samples) (← field? fields "successes")
  naturalLiteral? (failures samples) (← field? fields "failures")
  some samples

def decodeInput (digests : DigestBinding) (value : Value) : Option Unit := do
  let fields ← object? ["source_digest", "seed_stream_digest", "samples_digest"] value
  literal? digests.source (← field? fields "source_digest")
  literal? digests.seedStream (← field? fields "seed_stream_digest")
  literal? digests.samples (← field? fields "samples_digest")

def decodeProducer (digests : DigestBinding) (caseIdentity : String) (source : SourceData)
    (samples : List Bool) (value : Value) : Option ℚ := do
  let fields ← object? ["format", "case_id", "producer", "code", "input", "execution",
    "sample_count", "successes", "failures", "likelihood", "likelihood_method",
    "real_observations", "output_digest", "command"] value
  literal? "scicert-w51-statistical-producer-output/0.1" (← field? fields "format")
  literal? caseIdentity (← field? fields "case_id")
  decodeInput digests (← field? fields "input")
  naturalLiteral? source.sampleCount (← field? fields "sample_count")
  naturalLiteral? (successes samples) (← field? fields "successes")
  naturalLiteral? (failures samples) (← field? fields "failures")
  literal? "product-in-original-raw-sample-order" (← field? fields "likelihood_method")
  booleanLiteral? false (← field? fields "real_observations")
  literal? digests.producerOutput (← field? fields "output_digest")
  rational? (← field? fields "likelihood")

def decodeReference (digests : DigestBinding) (caseIdentity : String) (source : SourceData)
    (samples : List Bool) (value : Value) : Option ℚ := do
  let fields ← object? ["format", "case_id", "reference", "code", "input", "sample_count",
    "successes", "failures", "likelihood", "likelihood_method", "producer_output_consumed",
    "producer_status_consumed", "real_observations", "output_digest", "command"] value
  literal? "scicert-w51-statistical-reference-output/0.1" (← field? fields "format")
  literal? caseIdentity (← field? fields "case_id")
  decodeInput digests (← field? fields "input")
  naturalLiteral? source.sampleCount (← field? fields "sample_count")
  naturalLiteral? (successes samples) (← field? fields "successes")
  naturalLiteral? (failures samples) (← field? fields "failures")
  literal? "p^k*(1-p)^(n-k)-from-raw-samples" (← field? fields "likelihood_method")
  booleanLiteral? false (← field? fields "producer_output_consumed")
  booleanLiteral? false (← field? fields "producer_status_consumed")
  booleanLiteral? false (← field? fields "real_observations")
  literal? digests.referenceOutput (← field? fields "output_digest")
  rational? (← field? fields "likelihood")

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed meaning is deliberately limited to exact numerical correspondence. -/
def Meaning (sourceBytes streamBytes samplesBytes producerBytes referenceBytes : List UInt8)
    (limits : Limits) (caseIdentity seed : String) (digests : DigestBinding)
    (source : SourceData) (requested : Claim) : Prop :=
  ∃ sourceValue streamValue samplesValue producerValue referenceValue,
    Grammar.ByteDocument sourceBytes sourceValue ∧ Grammar.Admissible limits sourceBytes sourceValue ∧
    decodeSource caseIdentity seed sourceValue = some source ∧
    Grammar.ByteDocument streamBytes streamValue ∧ Grammar.Admissible limits streamBytes streamValue ∧
    decodeSeedStream digests seed source streamValue = some () ∧
    Grammar.ByteDocument samplesBytes samplesValue ∧ Grammar.Admissible limits samplesBytes samplesValue ∧
    decodeSamples digests source samplesValue = some requested.samples ∧
    Grammar.ByteDocument producerBytes producerValue ∧ Grammar.Admissible limits producerBytes producerValue ∧
    decodeProducer digests caseIdentity source requested.samples producerValue =
      some requested.sequentialLikelihood ∧
    Grammar.ByteDocument referenceBytes referenceValue ∧ Grammar.Admissible limits referenceBytes referenceValue ∧
    decodeReference digests caseIdentity source requested.samples referenceValue =
      some requested.sufficientLikelihood ∧ Valid requested

structure OriginalCertificate (sourceBytes streamBytes samplesBytes producerBytes referenceBytes : List UInt8)
    (limits : Limits) (caseIdentity seed : String) (digests : DigestBinding)
    (source : SourceData) (requested : Claim) where
  source_decoded : decodeBytes (decodeSource caseIdentity seed) sourceBytes limits = some source
  stream_decoded : decodeBytes (decodeSeedStream digests seed source) streamBytes limits = some ()
  samples_decoded : decodeBytes (decodeSamples digests source) samplesBytes limits = some requested.samples
  producer_decoded : decodeBytes (decodeProducer digests caseIdentity source requested.samples)
    producerBytes limits = some requested.sequentialLikelihood
  reference_decoded : decodeBytes (decodeReference digests caseIdentity source requested.samples)
    referenceBytes limits = some requested.sufficientLikelihood
  valid : Valid requested

theorem OriginalCertificate.source_meaning {sourceBytes streamBytes samplesBytes producerBytes referenceBytes
    limits caseIdentity seed digests source requested}
    (certificate : OriginalCertificate sourceBytes streamBytes samplesBytes producerBytes referenceBytes
      limits caseIdentity seed digests source requested) :
    Meaning sourceBytes streamBytes samplesBytes producerBytes referenceBytes limits
      caseIdentity seed digests source requested := by
  obtain ⟨sourceValue, sourceGrammar, sourceResources, sourceDecoded⟩ :=
    decodeBytes_sound certificate.source_decoded
  obtain ⟨streamValue, streamGrammar, streamResources, streamDecoded⟩ :=
    decodeBytes_sound certificate.stream_decoded
  obtain ⟨samplesValue, samplesGrammar, samplesResources, samplesDecoded⟩ :=
    decodeBytes_sound certificate.samples_decoded
  obtain ⟨producerValue, producerGrammar, producerResources, producerDecoded⟩ :=
    decodeBytes_sound certificate.producer_decoded
  obtain ⟨referenceValue, referenceGrammar, referenceResources, referenceDecoded⟩ :=
    decodeBytes_sound certificate.reference_decoded
  exact ⟨sourceValue, streamValue, samplesValue, producerValue, referenceValue,
    sourceGrammar, sourceResources, sourceDecoded, streamGrammar, streamResources, streamDecoded,
    samplesGrammar, samplesResources, samplesDecoded, producerGrammar, producerResources,
    producerDecoded, referenceGrammar, referenceResources, referenceDecoded, certificate.valid⟩

theorem OriginalCertificate.sound {sourceBytes streamBytes samplesBytes producerBytes referenceBytes
    limits caseIdentity seed digests source requested}
    (certificate : OriginalCertificate sourceBytes streamBytes samplesBytes producerBytes referenceBytes
      limits caseIdentity seed digests source requested) :
    Meaning sourceBytes streamBytes samplesBytes producerBytes referenceBytes limits
      caseIdentity seed digests source requested ∧
      requested.sequentialLikelihood = requested.sufficientLikelihood :=
  ⟨certificate.source_meaning, valid_correct requested certificate.valid⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.Statistics.SyntheticBernoulliSource
