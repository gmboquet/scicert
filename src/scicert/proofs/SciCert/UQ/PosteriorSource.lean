import SciCert.UQ.ForwardSource

/-! Owned original-byte reconstruction for the bounded strict
`continuous-posterior/v2` profile. Raw SHA-256 remains outside this module:
the host checks the three digest strings against the exact byte arrays, while
Lean independently decodes those arrays and proves their semantic and
measure-theoretic content. Sampler diagnostics are decoded as an object but
are never used as mathematical evidence. -/
namespace SciCert.UQ.PosteriorSource

open MeasureTheory
open SciCert.Wire SciCert.Wire.Fields
open SciCert.UQ.ForwardSource

structure Profile where
  domain : Interval
  priorDigest : String
  likelihoodDigest : String
  exactNormalizer : ℚ
  approximateNormalizer : ℚ
  normalizerLower : ℚ
  likelihoodError : ℚ
  testBound : ℚ
  exactUnnormalizedExpectation : ℚ
  approximateUnnormalizedExpectation : ℚ
  approximationError : ℚ
  endToEndBound : ℚ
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

structure LikelihoodArtifact where
  origin : String
  assumptions : List String
  priorDigest : String
  domain : Interval
  exactNormalizer : ℚ
  approximateNormalizer : ℚ
  exactUnnormalizedExpectation : ℚ
  approximateUnnormalizedExpectation : ℚ
  deriving DecidableEq

def decodeProof (value : Value) : Option Unit := do
  let fields ← object? ["module", "theorem", "source_digest"] value
  literal? "SciCert.UQ.Transport" (← field? fields "module")
  literal? "posterior_expectation_transport_with_errors" (← field? fields "theorem")
  literal? transportDigest (← field? fields "source_digest")

def diagnostics? : Value → Option Unit
  | .object _ => some ()
  | _ => none

def decodeProfile (bits : Nat) (value : Value) : Option Profile := do
  let fields ← object? ["proof", "domain", "prior_digest", "likelihood_digest",
    "exact_normalizer", "approximate_normalizer", "normalizer_lower", "likelihood_error",
    "test_bound", "exact_unnormalized_expectation", "approximate_unnormalized_expectation",
    "approximation_error", "end_to_end_bound", "sampler_diagnostics"] value
  decodeProof (← field? fields "proof")
  diagnostics? (← field? fields "sampler_diagnostics")
  some ⟨← decodeDomain bits (← field? fields "domain"),
    ← string? (← field? fields "prior_digest"),
    ← string? (← field? fields "likelihood_digest"),
    ← rational? bits (← field? fields "exact_normalizer"),
    ← rational? bits (← field? fields "approximate_normalizer"),
    ← rational? bits (← field? fields "normalizer_lower"),
    ← rational? bits (← field? fields "likelihood_error"),
    ← rational? bits (← field? fields "test_bound"),
    ← rational? bits (← field? fields "exact_unnormalized_expectation"),
    ← rational? bits (← field? fields "approximate_unnormalized_expectation"),
    ← rational? bits (← field? fields "approximation_error"),
    ← rational? bits (← field? fields "end_to_end_bound")⟩

def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format", "mode", "law", "channels", "confidence", "profile"] value
  literal? "scicert-uq-certificate/0.1" (← field? fields "format")
  literal? "continuous-posterior/v2" (← field? fields "mode")
  some ⟨← decodeLaw (← field? fields "law"), ← decodeChannels bits (← field? fields "channels"),
    ← decodeConfidence bits (← field? fields "confidence"),
    ← decodeProfile bits (← field? fields "profile")⟩

def decodeRequest (bits : Nat) (value : Value) : Option Request := do
  let fields ← object? ["format", "source", "mode", "end_to_end_upper", "total_risk_upper",
    "required_channels"] value
  literal? "scicert-uq-request/0.2" (← field? fields "format")
  literal? "continuous-posterior/v2" (← field? fields "mode")
  let channels ← strings? (← field? fields "required_channels")
  if channels ≠ ["discretization", "distribution", "numerical", "sampling", "solver",
      "surrogate"] then none else do
    some ⟨← string? (← field? fields "source"),
      ← rational? bits (← field? fields "end_to_end_upper"),
      ← rational? bits (← field? fields "total_risk_upper")⟩

def affineLikelihoodFormat := "scicert-uq-affine-likelihood-source-artifact/1"

def decodeLikelihoodArtifact (bits : Nat) (value : Value) : Option LikelihoodArtifact := do
  let .object wire := value | none
  let formatValue ← field? wire "format"
  let format ← string? formatValue
  let affine := format == affineLikelihoodFormat
  let keys := ["format", "kind", "origin", "assumptions", "qualification", "projection"]
  let fields ← object? (keys ++ (if affine then ["realization"] else [])) value
  literal? (if affine then affineLikelihoodFormat else "scicert-uq-source-artifact/0.2") formatValue
  literal? "likelihood/v2" (← field? fields "kind")
  literal? "NOT_QUALIFIED" (← field? fields "qualification")
  let (origin, assumptions) ← decodeOriginAssumptions fields
  let projection ← object? ["prior_digest", "domain", "exact_normalizer", "approximate_normalizer",
    "exact_unnormalized_expectation", "approximate_unnormalized_expectation"]
    (← field? fields "projection")
  some ⟨origin, assumptions, ← string? (← field? projection "prior_digest"),
    ← decodeDomain bits (← field? projection "domain"),
    ← rational? bits (← field? projection "exact_normalizer"),
    ← rational? bits (← field? projection "approximate_normalizer"),
    ← rational? bits (← field? projection "exact_unnormalized_expectation"),
    ← rational? bits (← field? projection "approximate_unnormalized_expectation")⟩

/-- The scalar guards are exactly those required by the general posterior
transport theorem. In particular, positive lower normalization excludes both
zero exact normalization and zero approximate normalization. -/
def Profile.Valid (profile : Profile) (numericalError : ℚ) : Prop :=
  profile.domain.lower ≤ profile.domain.upper ∧
    0 < profile.normalizerLower ∧
    profile.normalizerLower ≤ profile.exactNormalizer ∧
    profile.normalizerLower ≤ profile.approximateNormalizer ∧
    0 ≤ profile.likelihoodError ∧ 0 ≤ profile.testBound ∧ 0 ≤ profile.approximationError ∧
    |profile.exactNormalizer - profile.approximateNormalizer| ≤ profile.likelihoodError ∧
    |profile.exactUnnormalizedExpectation - profile.approximateUnnormalizedExpectation| ≤
      profile.testBound * profile.likelihoodError ∧
    |profile.approximateUnnormalizedExpectation| ≤
      profile.testBound * profile.approximateNormalizer ∧
    profile.endToEndBound =
      2 * profile.testBound * profile.likelihoodError / profile.normalizerLower +
        profile.approximationError + numericalError

def Packet.Valid (packet : Packet) : Prop :=
  packet.channels.Valid ∧ packet.confidence.Valid ∧
    packet.profile.Valid packet.channels.total

def Request.Valid (request : Request) : Prop :=
  0 ≤ request.endToEndUpper ∧ 0 ≤ request.totalRiskUpper ∧ request.totalRiskUpper ≤ 1

def Request.Accepts (request : Request) (packet : Packet) : Prop :=
  request.Valid ∧ packet.profile.endToEndBound ≤ request.endToEndUpper ∧
    packet.confidence.total ≤ request.totalRiskUpper

def LawProjection (artifact : LawArtifact) (packet : Packet) : Prop :=
  artifact.family = packet.law.family ∧ artifact.premises = packet.law.premises

def LikelihoodArtifact.Projects (artifact : LikelihoodArtifact) (packet : Packet) : Prop :=
  artifact.priorDigest = packet.profile.priorDigest ∧
    artifact.domain = packet.profile.domain ∧
    artifact.exactNormalizer = packet.profile.exactNormalizer ∧
    artifact.approximateNormalizer = packet.profile.approximateNormalizer ∧
    artifact.exactUnnormalizedExpectation = packet.profile.exactUnnormalizedExpectation ∧
    artifact.approximateUnnormalizedExpectation = packet.profile.approximateUnnormalizedExpectation

instance (profile : Profile) (error : ℚ) : Decidable (profile.Valid error) := by
  unfold Profile.Valid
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
instance (artifact : LawArtifact) (packet : Packet) : Decidable (LawProjection artifact packet) := by
  unfold LawProjection
  infer_instance
instance (artifact : LikelihoodArtifact) (packet : Packet) : Decidable (artifact.Projects packet) := by
  unfold LikelihoodArtifact.Projects
  infer_instance

/-- The exact normalized-posterior expectation is close to every computed value
satisfying the declared approximate-posterior gap. The actual prior,
likelihoods, test function, their measurability/integrality moments and the
computed gap remain explicit premises; none is inferred from source bytes. -/
def PosteriorConclusion (packet : Packet) : Prop :=
  ∀ (prior : Measure (Set.Icc (packet.profile.domain.lower : ℝ)
      (packet.profile.domain.upper : ℝ))) [IsProbabilityMeasure prior]
    (exactLikelihood approximateLikelihood test : Set.Icc (packet.profile.domain.lower : ℝ)
      (packet.profile.domain.upper : ℝ) → ℝ),
    AEMeasurable exactLikelihood prior → AEMeasurable approximateLikelihood prior →
    AEMeasurable test prior →
    0 ≤ᵐ[prior] exactLikelihood → 0 ≤ᵐ[prior] approximateLikelihood →
    (∫ θ, exactLikelihood θ ∂prior) = (packet.profile.exactNormalizer : ℝ) →
    (∫ θ, approximateLikelihood θ ∂prior) = (packet.profile.approximateNormalizer : ℝ) →
    (∫ θ, test θ * exactLikelihood θ ∂prior) =
      (packet.profile.exactUnnormalizedExpectation : ℝ) →
    (∫ θ, test θ * approximateLikelihood θ ∂prior) =
      (packet.profile.approximateUnnormalizedExpectation : ℝ) →
    ∀ (computed : ℝ),
      |(∫ θ, test θ ∂normalizedPosterior prior approximateLikelihood
        (packet.profile.approximateNormalizer : ℝ)) - computed| ≤
          (packet.profile.approximationError : ℝ) + (packet.channels.total : ℝ) →
      |(∫ θ, test θ ∂normalizedPosterior prior exactLikelihood
        (packet.profile.exactNormalizer : ℝ)) - computed| ≤
          (packet.profile.endToEndBound : ℝ)

theorem packet_sound (packet : Packet) (valid : packet.Valid) : PosteriorConclusion packet := by
  rcases valid with ⟨channels, confidence, profileValid⟩
  rcases profileValid with ⟨domain, lowerPositive, lowerExact, lowerApproximate,
    likelihoodNonnegative, testNonnegative, approximationNonnegative, normalizerGap,
    momentGap, approximateMomentBound, endToEnd⟩
  intro prior probability exactLikelihood approximateLikelihood test exactMeasurable
    approximateMeasurable testMeasurable exactNonnegative approximateNonnegative
    exactNormalizer approximateNormalizer exactMoment approximateMoment computed computedGap
  have lowerPositiveReal : (0 : ℝ) < (packet.profile.normalizerLower : ℝ) := by
    exact_mod_cast lowerPositive
  have lowerExactReal : (packet.profile.normalizerLower : ℝ) ≤
      (packet.profile.exactNormalizer : ℝ) := by
    exact_mod_cast lowerExact
  have lowerApproximateReal : (packet.profile.normalizerLower : ℝ) ≤
      (packet.profile.approximateNormalizer : ℝ) := by
    exact_mod_cast lowerApproximate
  have exactPositive : (0 : ℝ) < (packet.profile.exactNormalizer : ℝ) :=
    lowerPositiveReal.trans_le lowerExactReal
  have approximatePositive : (0 : ℝ) < (packet.profile.approximateNormalizer : ℝ) :=
    lowerPositiveReal.trans_le lowerApproximateReal
  have normalizerGapReal :
      |(packet.profile.exactNormalizer : ℝ) - (packet.profile.approximateNormalizer : ℝ)| ≤
        (packet.profile.likelihoodError : ℝ) := by
    exact_mod_cast normalizerGap
  have momentGapReal :
      |(∫ θ, test θ * exactLikelihood θ ∂prior) -
        (∫ θ, test θ * approximateLikelihood θ ∂prior)| ≤
          (packet.profile.testBound : ℝ) * (packet.profile.likelihoodError : ℝ) := by
    rw [exactMoment, approximateMoment]
    exact_mod_cast momentGap
  have approximateMomentBoundReal :
      |∫ θ, test θ * approximateLikelihood θ ∂prior| ≤
        (packet.profile.testBound : ℝ) * (packet.profile.approximateNormalizer : ℝ) := by
    rw [approximateMoment]
    exact_mod_cast approximateMomentBound
  have transported := posterior_expectation_transport_with_errors
    exactMeasurable approximateMeasurable exactNonnegative approximateNonnegative
    exactNormalizer approximateNormalizer exactPositive approximatePositive
    lowerPositiveReal lowerExactReal lowerApproximateReal normalizerGapReal momentGapReal
    approximateMomentBoundReal computed (packet.profile.approximationError : ℝ)
    (packet.channels.total : ℝ) computedGap
  have endToEndReal :
      2 * (packet.profile.testBound : ℝ) * (packet.profile.likelihoodError : ℝ) /
          (packet.profile.normalizerLower : ℝ) +
        (packet.profile.approximationError : ℝ) + (packet.channels.total : ℝ) =
      (packet.profile.endToEndBound : ℝ) := by
    exact_mod_cast endToEnd.symm
  rw [← endToEndReal]
  exact transported

def Meaning (source request lawBytes likelihoodBytes : List UInt8) (limits : Limits) (bits : Nat)
    (sourceDigest lawDigest likelihoodDigest : String) : Prop :=
  ∃ sourceValue requestValue lawValue likelihoodValue packet claim law likelihood,
    Grammar.ByteDocument source sourceValue ∧ Grammar.Admissible limits source sourceValue ∧
    decodePacket bits sourceValue = some packet ∧
    Grammar.ByteDocument request requestValue ∧ Grammar.Admissible limits request requestValue ∧
    decodeRequest bits requestValue = some claim ∧
    Grammar.ByteDocument lawBytes lawValue ∧ Grammar.Admissible limits lawBytes lawValue ∧
    decodeLawArtifact lawValue = some law ∧
    Grammar.ByteDocument likelihoodBytes likelihoodValue ∧
    Grammar.Admissible limits likelihoodBytes likelihoodValue ∧
    decodeLikelihoodArtifact bits likelihoodValue = some likelihood ∧
    claim.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧
    packet.profile.priorDigest = lawDigest ∧ packet.profile.likelihoodDigest = likelihoodDigest ∧
    LawProjection law packet ∧ likelihood.Projects packet ∧ packet.Valid ∧ claim.Accepts packet

structure OriginalCertificate (source request lawBytes likelihoodBytes : List UInt8)
    (limits : Limits) (bits : Nat) (sourceDigest lawDigest likelihoodDigest : String) where
  packet : Packet
  claim : Request
  law : LawArtifact
  likelihood : LikelihoodArtifact
  source_decoded : decodeBytes (decodePacket bits) source limits = some packet
  request_decoded : decodeBytes (decodeRequest bits) request limits = some claim
  law_decoded : decodeBytes decodeLawArtifact lawBytes limits = some law
  likelihood_decoded : decodeBytes (decodeLikelihoodArtifact bits) likelihoodBytes limits = some likelihood
  source_identity : claim.sourceDigest = sourceDigest
  law_identity : packet.law.sourceDigest = lawDigest
  prior_identity : packet.profile.priorDigest = lawDigest
  likelihood_identity : packet.profile.likelihoodDigest = likelihoodDigest
  law_projection : LawProjection law packet
  likelihood_projection : likelihood.Projects packet
  numeric_valid : packet.Valid
  request_accepts : claim.Accepts packet

theorem OriginalCertificate.source_meaning {source request lawBytes likelihoodBytes limits bits
    sourceDigest lawDigest likelihoodDigest}
    (certificate : OriginalCertificate source request lawBytes likelihoodBytes limits bits
      sourceDigest lawDigest likelihoodDigest) :
    Meaning source request lawBytes likelihoodBytes limits bits sourceDigest lawDigest likelihoodDigest := by
  obtain ⟨sourceValue, sourceGrammar, sourceResources, sourceDecoded⟩ :=
    decodeBytes_sound certificate.source_decoded
  obtain ⟨requestValue, requestGrammar, requestResources, requestDecoded⟩ :=
    decodeBytes_sound certificate.request_decoded
  obtain ⟨lawValue, lawGrammar, lawResources, lawDecoded⟩ :=
    decodeBytes_sound certificate.law_decoded
  obtain ⟨likelihoodValue, likelihoodGrammar, likelihoodResources, likelihoodDecoded⟩ :=
    decodeBytes_sound certificate.likelihood_decoded
  exact ⟨sourceValue, requestValue, lawValue, likelihoodValue, certificate.packet, certificate.claim,
    certificate.law, certificate.likelihood, sourceGrammar, sourceResources, sourceDecoded,
    requestGrammar, requestResources, requestDecoded, lawGrammar, lawResources, lawDecoded,
    likelihoodGrammar, likelihoodResources, likelihoodDecoded, certificate.source_identity,
    certificate.law_identity, certificate.prior_identity, certificate.likelihood_identity,
    certificate.law_projection, certificate.likelihood_projection, certificate.numeric_valid,
    certificate.request_accepts⟩

theorem meaning_sound {source request lawBytes likelihoodBytes limits bits sourceDigest lawDigest
    likelihoodDigest}
    (meaning : Meaning source request lawBytes likelihoodBytes limits bits sourceDigest lawDigest
      likelihoodDigest) :
    ∃ packet, packet.Valid ∧ PosteriorConclusion packet := by
  obtain ⟨_, _, _, _, packet, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    valid, _⟩ := meaning
  exact ⟨packet, valid, packet_sound packet valid⟩

theorem OriginalCertificate.sound {source request lawBytes likelihoodBytes limits bits
    sourceDigest lawDigest likelihoodDigest}
    (certificate : OriginalCertificate source request lawBytes likelihoodBytes limits bits
      sourceDigest lawDigest likelihoodDigest) :
    Meaning source request lawBytes likelihoodBytes limits bits sourceDigest lawDigest likelihoodDigest ∧
      PosteriorConclusion certificate.packet :=
  ⟨certificate.source_meaning, packet_sound certificate.packet certificate.numeric_valid⟩

#print axioms packet_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_sound
#print axioms OriginalCertificate.sound

end SciCert.UQ.PosteriorSource
