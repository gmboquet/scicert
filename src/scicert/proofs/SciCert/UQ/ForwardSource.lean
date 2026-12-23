import SciCert.UQ.Transport
import SciCert.Wire.Fields

/-! Owned original-byte reconstruction for the bounded strict `forward/v2`
profile. Raw SHA-256 is deliberately outside this module: the host checks the
three digest strings against the exact byte arrays, while Lean independently
decodes those arrays and proves their semantic and measure-theoretic content. -/
namespace SciCert.UQ.ForwardSource

open MeasureTheory
open SciCert.Wire SciCert.Wire.Fields

/-- Keep synchronized with the pinned SciCert.UQ.Transport source. -/
def transportDigest : String :=
  "sha256:0a766c4520cf1815c72350056e6b2264c108d1b9b358591dad02836141d8284a"

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Affine where
  slope : ℚ
  intercept : ℚ
  deriving DecidableEq

structure Law where
  family : String
  sourceDigest : String
  premises : List String
  deriving DecidableEq

structure Channel where
  bound : Option ℚ
  basis : String
  deriving DecidableEq

structure Channels where
  distribution : Channel
  sampling : Channel
  discretization : Channel
  solver : Channel
  surrogate : Channel
  numerical : Channel
  deriving DecidableEq

structure Confidence where
  statistical : ℚ
  numerical : ℚ
  total : ℚ
  deriving DecidableEq

structure Profile where
  domain : Interval
  output : Affine
  computed : Interval
  certified : Interval
  pushforwardDigest : String
  deriving DecidableEq

structure Packet where
  law : Law
  channels : Channels
  confidence : Confidence
  profile : Profile
  deriving DecidableEq

structure Request where
  sourceDigest : String
  endToEndUpper : ℚ
  totalRiskUpper : ℚ
  deriving DecidableEq

structure LawArtifact where
  origin : String
  assumptions : List String
  family : String
  premises : List String
  deriving DecidableEq

structure PushArtifact where
  origin : String
  assumptions : List String
  lawDigest : String
  domain : Interval
  output : Affine
  computed : Interval
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def strings? : Value → Option (List String) := array? string?

def decodeInterval (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  some ⟨← rational? bits (← field? fields "lower"),
    ← rational? bits (← field? fields "upper")⟩

def decodeDomain (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["kind", "lower", "upper"] value
  literal? "compact-real-interval/v1" (← field? fields "kind")
  some ⟨← rational? bits (← field? fields "lower"),
    ← rational? bits (← field? fields "upper")⟩

def decodeAffine (bits : Nat) (value : Value) : Option Affine := do
  let fields ← object? ["slope", "intercept"] value
  some ⟨← rational? bits (← field? fields "slope"),
    ← rational? bits (← field? fields "intercept")⟩

def decodeLaw (value : Value) : Option Law := do
  let fields ← object? ["family", "source_digest", "model_premises"] value
  let family ← string? (← field? fields "family")
  if family ≠ "continuous-nonfinite/v1" ∧ family ≠ "general-nonfinite/v1" then none else do
    let premises ← strings? (← field? fields "model_premises")
    if premises.isEmpty || premises.any String.isEmpty then none else
      some ⟨family, ← string? (← field? fields "source_digest"), premises⟩

def decodeChannel (bits : Nat) (value : Value) : Option Channel := do
  let fields ← object? ["bound", "basis"] value
  let bound ← match ← field? fields "bound" with
    | .null => some none
    | bound => do some (some (← rational? bits bound))
  let basis ← string? (← field? fields "basis")
  if basis.isEmpty then none else some ⟨bound, basis⟩

def decodeChannels (bits : Nat) (value : Value) : Option Channels := do
  let fields ← object? ["distribution", "sampling", "discretization", "solver",
    "surrogate", "numerical"] value
  some ⟨← decodeChannel bits (← field? fields "distribution"),
    ← decodeChannel bits (← field? fields "sampling"),
    ← decodeChannel bits (← field? fields "discretization"),
    ← decodeChannel bits (← field? fields "solver"),
    ← decodeChannel bits (← field? fields "surrogate"),
    ← decodeChannel bits (← field? fields "numerical")⟩

def decodeConfidence (bits : Nat) (value : Value) : Option Confidence := do
  let fields ← object? ["statistical_risk", "numerical_failure_risk", "total_risk"] value
  some ⟨← rational? bits (← field? fields "statistical_risk"),
    ← rational? bits (← field? fields "numerical_failure_risk"),
    ← rational? bits (← field? fields "total_risk")⟩

def decodeProof (value : Value) : Option Unit := do
  let fields ← object? ["module", "theorem", "source_digest"] value
  literal? "SciCert.UQ.Transport" (← field? fields "module")
  literal? "forward_affine_pushforward_enclosure" (← field? fields "theorem")
  literal? transportDigest (← field? fields "source_digest")

def decodeProfile (bits : Nat) (value : Value) : Option Profile := do
  let fields ← object? ["proof", "kind", "domain", "exact_output", "computed_enclosure",
    "certified_enclosure", "pushforward_digest"] value
  decodeProof (← field? fields "proof")
  literal? "enclosure" (← field? fields "kind")
  some ⟨← decodeDomain bits (← field? fields "domain"),
    ← decodeAffine bits (← field? fields "exact_output"),
    ← decodeInterval bits (← field? fields "computed_enclosure"),
    ← decodeInterval bits (← field? fields "certified_enclosure"),
    ← string? (← field? fields "pushforward_digest")⟩

def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format", "mode", "law", "channels", "confidence", "profile"] value
  literal? "scicert-uq-certificate/0.1" (← field? fields "format")
  literal? "forward/v2" (← field? fields "mode")
  some ⟨← decodeLaw (← field? fields "law"), ← decodeChannels bits (← field? fields "channels"),
    ← decodeConfidence bits (← field? fields "confidence"),
    ← decodeProfile bits (← field? fields "profile")⟩

def decodeRequest (bits : Nat) (value : Value) : Option Request := do
  let fields ← object? ["format", "source", "mode", "end_to_end_upper", "total_risk_upper",
    "required_channels"] value
  literal? "scicert-uq-request/0.2" (← field? fields "format")
  literal? "forward/v2" (← field? fields "mode")
  let channels ← strings? (← field? fields "required_channels")
  if channels ≠ ["discretization", "distribution", "numerical", "sampling", "solver",
      "surrogate"] then none else do
    some ⟨← string? (← field? fields "source"),
      ← rational? bits (← field? fields "end_to_end_upper"),
      ← rational? bits (← field? fields "total_risk_upper")⟩

def decodeOriginAssumptions (fields : List (String × Value)) : Option (String × List String) := do
  let origin ← string? (← field? fields "origin")
  if origin ≠ "synthetic-fixture" ∧ origin ≠ "empirical-declaration" ∧
      origin ≠ "retained-producer" then none else do
    let assumptions ← strings? (← field? fields "assumptions")
    if assumptions.isEmpty || !assumptions.Nodup ||
        assumptions.any String.isEmpty then none else some (origin, assumptions)

def decodeLawArtifact (value : Value) : Option LawArtifact := do
  let fields ← object? ["format", "kind", "origin", "assumptions", "qualification", "projection"] value
  literal? "scicert-uq-source-artifact/0.2" (← field? fields "format")
  literal? "input-law/v2" (← field? fields "kind")
  literal? "NOT_QUALIFIED" (← field? fields "qualification")
  let (origin, assumptions) ← decodeOriginAssumptions fields
  let projection ← object? ["family", "model_premises"] (← field? fields "projection")
  some ⟨origin, assumptions, ← string? (← field? projection "family"),
    ← strings? (← field? projection "model_premises")⟩

def decodePushArtifact (bits : Nat) (value : Value) : Option PushArtifact := do
  let fields ← object? ["format", "kind", "origin", "assumptions", "qualification", "projection"] value
  literal? "scicert-uq-source-artifact/0.2" (← field? fields "format")
  literal? "pushforward/v2" (← field? fields "kind")
  literal? "NOT_QUALIFIED" (← field? fields "qualification")
  let (origin, assumptions) ← decodeOriginAssumptions fields
  let projection ← object? ["law_digest", "domain", "exact_output", "computed_enclosure"]
    (← field? fields "projection")
  some ⟨origin, assumptions, ← string? (← field? projection "law_digest"),
    ← decodeDomain bits (← field? projection "domain"),
    ← decodeAffine bits (← field? projection "exact_output"),
    ← decodeInterval bits (← field? projection "computed_enclosure")⟩

/-- Unresolved channels are non-certifying. `getD` is used only after this
validity premise; no null radius is silently admitted as a zero error. -/
def Channel.Resolved (channel : Channel) : Prop :=
  match channel.bound with
  | some radius => 0 ≤ radius
  | none => False

def Channels.Valid (channels : Channels) : Prop :=
  channels.distribution.Resolved ∧ channels.sampling.Resolved ∧
    channels.discretization.Resolved ∧ channels.solver.Resolved ∧
    channels.surrogate.Resolved ∧ channels.numerical.Resolved

def Channels.total (channels : Channels) : ℚ :=
  channels.distribution.bound.getD 0 + channels.sampling.bound.getD 0 +
    channels.discretization.bound.getD 0 + channels.solver.bound.getD 0 +
    channels.surrogate.bound.getD 0 + channels.numerical.bound.getD 0

def Confidence.Valid (confidence : Confidence) : Prop :=
  0 ≤ confidence.statistical ∧ confidence.statistical ≤ 1 ∧
    0 ≤ confidence.numerical ∧ confidence.numerical ≤ 1 ∧
    confidence.statistical + confidence.numerical = confidence.total ∧ confidence.total ≤ 1

def EnclosureValid (profile : Profile) (error : ℚ) : Prop :=
  profile.domain.lower ≤ profile.domain.upper ∧
    profile.computed.lower ≤ profile.computed.upper ∧
    profile.certified.lower ≤ profile.certified.upper ∧
    profile.certified.lower = profile.computed.lower - error ∧
    profile.certified.upper = profile.computed.upper + error ∧
    profile.computed.lower - error ≤
      min (profile.output.slope * profile.domain.lower + profile.output.intercept)
        (profile.output.slope * profile.domain.upper + profile.output.intercept) ∧
    max (profile.output.slope * profile.domain.lower + profile.output.intercept)
        (profile.output.slope * profile.domain.upper + profile.output.intercept) ≤
      profile.computed.upper + error

def Packet.Valid (packet : Packet) : Prop :=
  packet.channels.Valid ∧ packet.confidence.Valid ∧
    EnclosureValid packet.profile packet.channels.total

def Request.Valid (request : Request) : Prop :=
  0 ≤ request.endToEndUpper ∧ 0 ≤ request.totalRiskUpper ∧ request.totalRiskUpper ≤ 1

def Request.Accepts (request : Request) (packet : Packet) : Prop :=
  request.Valid ∧ max |packet.profile.certified.lower| |packet.profile.certified.upper| ≤
    request.endToEndUpper ∧ packet.confidence.total ≤ request.totalRiskUpper

def LawArtifact.Projects (artifact : LawArtifact) (packet : Packet) : Prop :=
  artifact.family = packet.law.family ∧ artifact.premises = packet.law.premises

def PushArtifact.Projects (artifact : PushArtifact) (packet : Packet) : Prop :=
  artifact.lawDigest = packet.law.sourceDigest ∧ artifact.domain = packet.profile.domain ∧
    artifact.output = packet.profile.output ∧ artifact.computed = packet.profile.computed

/-- Explicit instances keep every finite guard inside kernel reduction rather
than asking the elaborator to unfold producer-dependent propositions. -/
instance (channel : Channel) : Decidable channel.Resolved := by
  unfold Channel.Resolved
  split <;> infer_instance
instance (channels : Channels) : Decidable channels.Valid := by
  unfold Channels.Valid
  infer_instance
instance (confidence : Confidence) : Decidable confidence.Valid := by
  unfold Confidence.Valid
  infer_instance
instance (profile : Profile) (error : ℚ) : Decidable (EnclosureValid profile error) := by
  unfold EnclosureValid
  infer_instance
instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance
instance (request : Request) : Decidable request.Valid := by
  unfold Request.Valid
  infer_instance
instance (request : Request) (packet : Packet) : Decidable (request.Accepts packet) := by
  unfold Request.Accepts
  infer_instance
instance (artifact : LawArtifact) (packet : Packet) : Decidable (artifact.Projects packet) := by
  unfold LawArtifact.Projects
  infer_instance
instance (artifact : PushArtifact) (packet : Packet) : Decidable (artifact.Projects packet) := by
  unfold PushArtifact.Projects
  infer_instance

/-- The conclusion is non-finite: it quantifies over every probability measure
on the compact-interval subtype, rather than over a finite sample table. -/
def PushforwardConclusion (packet : Packet) : Prop :=
  ∀ (law : Measure (Set.Icc (packet.profile.domain.lower : ℝ)
      (packet.profile.domain.upper : ℝ))) [IsProbabilityMeasure law],
    Measure.map (fun point => (packet.profile.output.slope : ℝ) * point.1 +
      (packet.profile.output.intercept : ℝ)) law
      (Set.Icc (packet.profile.certified.lower : ℝ)
        (packet.profile.certified.upper : ℝ)) = 1

theorem packet_sound (packet : Packet) (valid : packet.Valid) : PushforwardConclusion packet := by
  rcases valid with ⟨channels, confidence, domain, computedOrder, certifiedOrder,
    certifiedLower, certifiedUpper, modelLower, modelUpper⟩
  intro law probability
  have lower : (packet.profile.computed.lower : ℝ) - (packet.channels.total : ℝ) ≤
      min ((packet.profile.output.slope : ℝ) * (packet.profile.domain.lower : ℝ) +
        (packet.profile.output.intercept : ℝ))
      ((packet.profile.output.slope : ℝ) * (packet.profile.domain.upper : ℝ) +
        (packet.profile.output.intercept : ℝ)) := by
    exact_mod_cast modelLower
  have upper : max ((packet.profile.output.slope : ℝ) * (packet.profile.domain.lower : ℝ) +
        (packet.profile.output.intercept : ℝ))
      ((packet.profile.output.slope : ℝ) * (packet.profile.domain.upper : ℝ) +
        (packet.profile.output.intercept : ℝ)) ≤
      (packet.profile.computed.upper : ℝ) + (packet.channels.total : ℝ) := by
    exact_mod_cast modelUpper
  have transported := forward_affine_pushforward_enclosure law
    (packet.profile.computed.lower : ℝ) (packet.profile.computed.upper : ℝ)
    (packet.channels.total : ℝ) lower upper
  simpa only [PushforwardConclusion, certifiedLower, certifiedUpper, Rat.cast_sub, Rat.cast_add]
    using transported

def Meaning (source request lawBytes pushBytes : List UInt8) (limits : Limits) (bits : Nat)
    (sourceDigest lawDigest pushDigest : String) : Prop :=
  ∃ sourceValue requestValue lawValue pushValue packet claim law push,
    Grammar.ByteDocument source sourceValue ∧ Grammar.Admissible limits source sourceValue ∧
    decodePacket bits sourceValue = some packet ∧
    Grammar.ByteDocument request requestValue ∧ Grammar.Admissible limits request requestValue ∧
    decodeRequest bits requestValue = some claim ∧
    Grammar.ByteDocument lawBytes lawValue ∧ Grammar.Admissible limits lawBytes lawValue ∧
    decodeLawArtifact lawValue = some law ∧
    Grammar.ByteDocument pushBytes pushValue ∧ Grammar.Admissible limits pushBytes pushValue ∧
    decodePushArtifact bits pushValue = some push ∧
    claim.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧
    packet.profile.pushforwardDigest = pushDigest ∧ law.Projects packet ∧ push.Projects packet ∧
    packet.Valid ∧ claim.Accepts packet

structure OriginalCertificate (source request lawBytes pushBytes : List UInt8)
    (limits : Limits) (bits : Nat) (sourceDigest lawDigest pushDigest : String) where
  packet : Packet
  claim : Request
  law : LawArtifact
  push : PushArtifact
  source_decoded : decodeBytes (decodePacket bits) source limits = some packet
  request_decoded : decodeBytes (decodeRequest bits) request limits = some claim
  law_decoded : decodeBytes decodeLawArtifact lawBytes limits = some law
  push_decoded : decodeBytes (decodePushArtifact bits) pushBytes limits = some push
  source_identity : claim.sourceDigest = sourceDigest
  law_identity : packet.law.sourceDigest = lawDigest
  push_identity : packet.profile.pushforwardDigest = pushDigest
  law_projection : law.Projects packet
  push_projection : push.Projects packet
  numeric_valid : packet.Valid
  request_accepts : claim.Accepts packet

theorem OriginalCertificate.source_meaning {source request lawBytes pushBytes limits bits
    sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits
      sourceDigest lawDigest pushDigest) :
    Meaning source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest := by
  obtain ⟨sourceValue, sourceGrammar, sourceResources, sourceDecoded⟩ :=
    decodeBytes_sound certificate.source_decoded
  obtain ⟨requestValue, requestGrammar, requestResources, requestDecoded⟩ :=
    decodeBytes_sound certificate.request_decoded
  obtain ⟨lawValue, lawGrammar, lawResources, lawDecoded⟩ :=
    decodeBytes_sound certificate.law_decoded
  obtain ⟨pushValue, pushGrammar, pushResources, pushDecoded⟩ :=
    decodeBytes_sound certificate.push_decoded
  exact ⟨sourceValue, requestValue, lawValue, pushValue, certificate.packet, certificate.claim,
    certificate.law, certificate.push, sourceGrammar, sourceResources, sourceDecoded,
    requestGrammar, requestResources, requestDecoded, lawGrammar, lawResources, lawDecoded,
    pushGrammar, pushResources, pushDecoded, certificate.source_identity, certificate.law_identity,
    certificate.push_identity, certificate.law_projection, certificate.push_projection,
    certificate.numeric_valid, certificate.request_accepts⟩

theorem meaning_sound {source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest}
    (meaning : Meaning source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest) :
    ∃ packet, packet.Valid ∧ PushforwardConclusion packet := by
  obtain ⟨_, _, _, _, packet, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, valid, _⟩ :=
    meaning
  exact ⟨packet, valid, packet_sound packet valid⟩

theorem OriginalCertificate.sound {source request lawBytes pushBytes limits bits
    sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits
      sourceDigest lawDigest pushDigest) :
    Meaning source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest ∧
      PushforwardConclusion certificate.packet :=
  ⟨certificate.source_meaning, packet_sound certificate.packet certificate.numeric_valid⟩

#print axioms packet_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_sound
#print axioms OriginalCertificate.sound

end SciCert.UQ.ForwardSource
