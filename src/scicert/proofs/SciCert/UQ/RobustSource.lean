import SciCert.UQ.ForwardSource

/-! Owned original-byte reconstruction for strict `robust-global-dual/v2`.
Common wire, law, channel, confidence and artifact decoding is reused from
`ForwardSource`; this module adds only quadratic objectives, global residual
constraints, primal/dual witnesses and their measure-theoretic conclusion. -/
namespace SciCert.UQ.RobustSource

open MeasureTheory
open SciCert.Wire SciCert.Wire.Fields
open SciCert.UQ.ForwardSource

structure Quadratic where
  constant : ℚ
  linear : ℚ
  quadratic : ℚ
  deriving DecidableEq

structure Profile where
  domain : Interval
  objective : Quadratic
  moment : Affine
  dual : Affine
  momentTarget : ℚ
  primalPoint : ℚ
  feasibleValue : ℚ
  dualBound : ℚ
  dualityGap : ℚ
  endToEndUpper : ℚ
  dualWitnessDigest : String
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

structure DualArtifact where
  origin : String
  assumptions : List String
  lawDigest : String
  domain : Interval
  objective : Quadratic
  moment : Affine
  dual : Affine
  deriving DecidableEq

def Quadratic.eval (q : Quadratic) (x : ℚ) : ℚ :=
  q.constant + q.linear * x + q.quadratic * x * x

def evalAffine (a : Affine) (x : ℚ) : ℚ :=
  a.slope * x + a.intercept

def quadraticReal (q : Quadratic) (x : ℝ) : ℝ :=
  (q.constant : ℝ) + (q.linear : ℝ) * x + (q.quadratic : ℝ) * x * x

def affineReal (a : Affine) (x : ℝ) : ℝ :=
  (a.slope : ℝ) * x + (a.intercept : ℝ)

def decodeQuadratic (bits : Nat) (value : Value) : Option Quadratic := do
  let coefficients ← array? (rational? bits) value
  match coefficients with
  | [constant, linear, quadratic] => some ⟨constant, linear, quadratic⟩
  | _ => none

def decodeMoment (bits : Nat) (value : Value) : Option Affine := do
  let coefficients ← array? (rational? bits) value
  match coefficients with
  | [constant, linear] => some ⟨linear, constant⟩
  | _ => none

def decodeProof (value : Value) : Option Unit := do
  let fields ← object? ["module", "theorem", "source_digest"] value
  literal? "SciCert.UQ.Transport" (← field? fields "module")
  literal? "global_affine_dual_upper" (← field? fields "theorem")
  literal? transportDigest (← field? fields "source_digest")

def decodeProfile (bits : Nat) (value : Value) : Option Profile := do
  let fields ← object? ["proof", "domain", "objective", "moment", "dual", "moment_target",
    "primal_point", "feasible_value", "dual_bound", "duality_gap", "end_to_end_upper",
    "scope", "dual_witness_digest"] value
  decodeProof (← field? fields "proof")
  literal? "global" (← field? fields "scope")
  some ⟨← decodeDomain bits (← field? fields "domain"),
    ← decodeQuadratic bits (← field? fields "objective"),
    ← decodeMoment bits (← field? fields "moment"),
    ← decodeAffine bits (← field? fields "dual"),
    ← rational? bits (← field? fields "moment_target"),
    ← rational? bits (← field? fields "primal_point"),
    ← rational? bits (← field? fields "feasible_value"),
    ← rational? bits (← field? fields "dual_bound"),
    ← rational? bits (← field? fields "duality_gap"),
    ← rational? bits (← field? fields "end_to_end_upper"),
    ← string? (← field? fields "dual_witness_digest")⟩

def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format", "mode", "law", "channels", "confidence", "profile"] value
  literal? "scicert-uq-certificate/0.1" (← field? fields "format")
  literal? "robust-global-dual/v2" (← field? fields "mode")
  some ⟨← decodeLaw (← field? fields "law"), ← decodeChannels bits (← field? fields "channels"),
    ← decodeConfidence bits (← field? fields "confidence"),
    ← decodeProfile bits (← field? fields "profile")⟩

def decodeRequest (bits : Nat) (value : Value) : Option Request := do
  let fields ← object? ["format", "source", "mode", "end_to_end_upper", "total_risk_upper",
    "required_channels"] value
  literal? "scicert-uq-request/0.2" (← field? fields "format")
  literal? "robust-global-dual/v2" (← field? fields "mode")
  let channels ← strings? (← field? fields "required_channels")
  if channels ≠ ["discretization", "distribution", "numerical", "sampling", "solver",
      "surrogate"] then none else do
    some ⟨← string? (← field? fields "source"),
      ← rational? bits (← field? fields "end_to_end_upper"),
      ← rational? bits (← field? fields "total_risk_upper")⟩

def decodeDualArtifact (bits : Nat) (value : Value) : Option DualArtifact := do
  let fields ← object? ["format", "kind", "origin", "assumptions", "qualification", "projection"] value
  literal? "scicert-uq-source-artifact/0.2" (← field? fields "format")
  literal? "dual-witness/v2" (← field? fields "kind")
  literal? "NOT_QUALIFIED" (← field? fields "qualification")
  let (origin, assumptions) ← decodeOriginAssumptions fields
  let projection ← object? ["law_digest", "domain", "objective", "moment", "dual"]
    (← field? fields "projection")
  some ⟨origin, assumptions, ← string? (← field? projection "law_digest"),
    ← decodeDomain bits (← field? projection "domain"),
    ← decodeQuadratic bits (← field? projection "objective"),
    ← decodeMoment bits (← field? projection "moment"),
    ← decodeAffine bits (← field? projection "dual")⟩

/-- Exact rational form of the host's whole-interval residual check. A convex
quadratic checks its interior vertex; endpoints alone are not treated as a
global certificate. Concave and linear residuals are settled by the chord. -/
def Quadratic.NonnegativeOn (q : Quadratic) (lower upper : ℚ) : Prop :=
  0 ≤ q.eval lower ∧ 0 ≤ q.eval upper ∧
    (0 < q.quadratic →
      lower ≤ -q.linear / (2 * q.quadratic) →
      -q.linear / (2 * q.quadratic) ≤ upper →
      0 ≤ q.eval (-q.linear / (2 * q.quadratic)))

def Profile.Valid (profile : Profile) (numericalError : ℚ) : Prop :=
  profile.domain.lower ≤ profile.domain.upper ∧
    0 ≤ numericalError ∧
    Quadratic.NonnegativeOn
      ⟨profile.dual.intercept + profile.dual.slope * profile.moment.intercept -
          profile.objective.constant,
        profile.dual.slope * profile.moment.slope - profile.objective.linear,
        -profile.objective.quadratic⟩
      profile.domain.lower profile.domain.upper ∧
    profile.domain.lower ≤ profile.primalPoint ∧ profile.primalPoint ≤ profile.domain.upper ∧
    evalAffine profile.moment profile.primalPoint = profile.momentTarget ∧
    profile.objective.eval profile.primalPoint = profile.feasibleValue ∧
    profile.dualBound = profile.dual.intercept + profile.dual.slope * profile.momentTarget ∧
    profile.feasibleValue ≤ profile.dualBound ∧ 0 ≤ profile.dualityGap ∧
    profile.dualBound - profile.feasibleValue = profile.dualityGap ∧
    profile.endToEndUpper = profile.dualBound + numericalError

def Packet.Valid (packet : Packet) : Prop :=
  packet.channels.Valid ∧ packet.confidence.Valid ∧ packet.profile.Valid packet.channels.total

def Request.Valid (request : Request) : Prop :=
  0 ≤ request.endToEndUpper ∧ 0 ≤ request.totalRiskUpper ∧ request.totalRiskUpper ≤ 1

def Request.Accepts (request : Request) (packet : Packet) : Prop :=
  request.Valid ∧ packet.profile.endToEndUpper ≤ request.endToEndUpper ∧
    packet.confidence.total ≤ request.totalRiskUpper

def LawProjection (artifact : LawArtifact) (packet : Packet) : Prop :=
  artifact.family = packet.law.family ∧ artifact.premises = packet.law.premises

def DualArtifact.Projects (artifact : DualArtifact) (packet : Packet) : Prop :=
  artifact.lawDigest = packet.law.sourceDigest ∧ artifact.domain = packet.profile.domain ∧
    artifact.objective = packet.profile.objective ∧ artifact.moment = packet.profile.moment ∧
    artifact.dual = packet.profile.dual

instance (q : Quadratic) (lower upper : ℚ) : Decidable (q.NonnegativeOn lower upper) := by
  unfold Quadratic.NonnegativeOn
  infer_instance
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
instance (artifact : DualArtifact) (packet : Packet) : Decidable (artifact.Projects packet) := by
  unfold DualArtifact.Projects
  infer_instance

/-- The rational whole-interval rule has a real, pointwise global consequence.
The convex case uses the exact vertex; the concave case uses the secant chord. -/
theorem quadratic_nonnegative_on_interval {constant linear quadratic lower upper x : ℝ}
    (domain : lower ≤ upper)
    (atLower : 0 ≤ constant + linear * lower + quadratic * lower * lower)
    (atUpper : 0 ≤ constant + linear * upper + quadratic * upper * upper)
    (atVertex : 0 < quadratic → lower ≤ -linear / (2 * quadratic) →
      -linear / (2 * quadratic) ≤ upper →
      0 ≤ constant + linear * (-linear / (2 * quadratic)) +
        quadratic * (-linear / (2 * quadratic)) * (-linear / (2 * quadratic)))
    (inside : x ∈ Set.Icc lower upper) :
    0 ≤ constant + linear * x + quadratic * x * x := by
  rcases inside with ⟨lowerX, xUpper⟩
  by_cases convex : 0 < quadratic
  · let vertex := -linear / (2 * quadratic)
    by_cases left : lower ≤ vertex
    · by_cases right : vertex ≤ upper
      · have vertexValue := atVertex convex left right
        have identity : constant + linear * x + quadratic * x * x =
            (constant + linear * vertex + quadratic * vertex * vertex) +
              quadratic * (x - vertex) * (x - vertex) := by
          dsimp [vertex]
          field_simp
          ring
        rw [identity]
        exact add_nonneg vertexValue (by
          have square := mul_nonneg convex.le (mul_self_nonneg (x - vertex))
          nlinarith)
      · have vertexRight : upper < vertex := lt_of_not_ge right
        have identity : constant + linear * x + quadratic * x * x =
            (constant + linear * upper + quadratic * upper * upper) +
              quadratic * (upper - x) * (2 * vertex - x - upper) := by
          dsimp [vertex]
          field_simp
          ring
        rw [identity]
        have factors : 0 ≤ (upper - x) * (2 * vertex - x - upper) :=
          mul_nonneg (sub_nonneg.mpr xUpper) (by nlinarith)
        exact add_nonneg atUpper (mul_nonneg (mul_nonneg convex.le
          (sub_nonneg.mpr xUpper)) (by nlinarith))
    · have vertexLeft : vertex < lower := lt_of_not_ge left
      have identity : constant + linear * x + quadratic * x * x =
          (constant + linear * lower + quadratic * lower * lower) +
            quadratic * (x - lower) * (x + lower - 2 * vertex) := by
        dsimp [vertex]
        field_simp
        ring
      rw [identity]
      have factors : 0 ≤ (x - lower) * (x + lower - 2 * vertex) :=
        mul_nonneg (sub_nonneg.mpr lowerX) (by nlinarith)
      exact add_nonneg atLower (mul_nonneg (mul_nonneg convex.le
        (sub_nonneg.mpr lowerX)) (by nlinarith))
  · by_cases degenerate : lower = upper
    · have : x = lower := le_antisymm (degenerate ▸ xUpper) lowerX
      simpa [this] using atLower
    · have strict : lower < upper := lt_of_le_of_ne domain degenerate
      let chord := ((upper - x) * (constant + linear * lower + quadratic * lower * lower) +
        (x - lower) * (constant + linear * upper + quadratic * upper * upper)) / (upper - lower)
      have chordNonnegative : 0 ≤ chord := by
        apply div_nonneg _ (sub_nonneg.mpr domain)
        exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr xUpper) atLower)
          (mul_nonneg (sub_nonneg.mpr lowerX) atUpper)
      have quadraticNonpositive : quadratic ≤ 0 := le_of_not_gt convex
      have correction : 0 ≤ -quadratic * (x - lower) * (upper - x) := by
        have product : 0 ≤ (x - lower) * (upper - x) :=
          mul_nonneg (sub_nonneg.mpr lowerX) (sub_nonneg.mpr xUpper)
        exact mul_nonneg (mul_nonneg (neg_nonneg.mpr quadraticNonpositive)
          (sub_nonneg.mpr lowerX)) (sub_nonneg.mpr xUpper)
      have identity : constant + linear * x + quadratic * x * x =
          chord - quadratic * (x - lower) * (upper - x) := by
        dsimp [chord]
        field_simp [sub_ne_zero.mpr (ne_of_gt strict)]
        ring
      rw [identity]
      nlinarith

def PrimalDualConclusion (packet : Packet) : Prop :=
  (packet.profile.domain.lower : ℝ) ≤ (packet.profile.primalPoint : ℝ) ∧
    (packet.profile.primalPoint : ℝ) ≤ (packet.profile.domain.upper : ℝ) ∧
    affineReal packet.profile.moment (packet.profile.primalPoint : ℝ) =
      (packet.profile.momentTarget : ℝ) ∧
    quadraticReal packet.profile.objective (packet.profile.primalPoint : ℝ) =
      (packet.profile.feasibleValue : ℝ) ∧
    (packet.profile.dualBound : ℝ) =
      (packet.profile.dual.intercept : ℝ) +
        (packet.profile.dual.slope : ℝ) * (packet.profile.momentTarget : ℝ) ∧
    (0 : ℝ) ≤ (packet.profile.dualityGap : ℝ) ∧
    (packet.profile.dualBound : ℝ) - (packet.profile.feasibleValue : ℝ) =
      (packet.profile.dualityGap : ℝ)

def RobustConclusion (packet : Packet) : Prop :=
  PrimalDualConclusion packet ∧
    ∀ (law : Measure (Set.Icc (packet.profile.domain.lower : ℝ)
        (packet.profile.domain.upper : ℝ))) [IsProbabilityMeasure law],
      Integrable (fun point => quadraticReal packet.profile.objective point.1) law →
      Integrable (fun point => affineReal packet.profile.moment point.1) law →
      (∫ point, affineReal packet.profile.moment point.1 ∂law) =
        (packet.profile.momentTarget : ℝ) →
      (∫ point, quadraticReal packet.profile.objective point.1 ∂law) ≤
        (packet.profile.endToEndUpper : ℝ)

theorem packet_sound (packet : Packet) (valid : packet.Valid) : RobustConclusion packet := by
  rcases valid with ⟨channels, confidence, profileValid⟩
  rcases profileValid with ⟨domain, numericalNonnegative, residual, primalLower, primalUpper,
    primalMoment, primalObjective, dualValue, feasibleDual, gapNonnegative, gapExact, endComposition⟩
  have primal : PrimalDualConclusion packet := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast primalLower
    · exact_mod_cast primalUpper
    · unfold affineReal
      exact_mod_cast primalMoment
    · unfold quadraticReal
      exact_mod_cast primalObjective
    · exact_mod_cast dualValue
    · exact_mod_cast gapNonnegative
    · exact_mod_cast gapExact
  refine ⟨primal, ?_⟩
  intro law probability objectiveIntegrable momentIntegrable momentFixed
  have domainReal : (packet.profile.domain.lower : ℝ) ≤ (packet.profile.domain.upper : ℝ) := by
    exact_mod_cast domain
  have majorant : ∀ point : Set.Icc (packet.profile.domain.lower : ℝ)
      (packet.profile.domain.upper : ℝ),
      quadraticReal packet.profile.objective point.1 ≤
        (packet.profile.dual.intercept : ℝ) +
          (packet.profile.dual.slope : ℝ) * affineReal packet.profile.moment point.1 := by
    intro point
    rcases residual with ⟨residualLower, residualUpper, residualVertex⟩
    have lowerReal : 0 ≤
        ((packet.profile.dual.intercept + packet.profile.dual.slope * packet.profile.moment.intercept -
          packet.profile.objective.constant : ℚ) : ℝ) +
        ((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) *
          (packet.profile.domain.lower : ℝ) +
        ((-packet.profile.objective.quadratic : ℚ) : ℝ) *
          (packet.profile.domain.lower : ℝ) * (packet.profile.domain.lower : ℝ) := by
      exact_mod_cast residualLower
    have upperReal : 0 ≤
        ((packet.profile.dual.intercept + packet.profile.dual.slope * packet.profile.moment.intercept -
          packet.profile.objective.constant : ℚ) : ℝ) +
        ((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) *
          (packet.profile.domain.upper : ℝ) +
        ((-packet.profile.objective.quadratic : ℚ) : ℝ) *
          (packet.profile.domain.upper : ℝ) * (packet.profile.domain.upper : ℝ) := by
      exact_mod_cast residualUpper
    have vertexReal : 0 < ((-packet.profile.objective.quadratic : ℚ) : ℝ) →
        (packet.profile.domain.lower : ℝ) ≤
          -((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) /
            (2 * ((-packet.profile.objective.quadratic : ℚ) : ℝ)) →
        -((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) /
            (2 * ((-packet.profile.objective.quadratic : ℚ) : ℝ)) ≤
          (packet.profile.domain.upper : ℝ) →
        0 ≤ ((packet.profile.dual.intercept + packet.profile.dual.slope * packet.profile.moment.intercept -
          packet.profile.objective.constant : ℚ) : ℝ) +
          ((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) *
            (-((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) /
              (2 * ((-packet.profile.objective.quadratic : ℚ) : ℝ))) +
          ((-packet.profile.objective.quadratic : ℚ) : ℝ) *
            (-((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) /
              (2 * ((-packet.profile.objective.quadratic : ℚ) : ℝ))) *
            (-((packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear : ℚ) : ℝ) /
              (2 * ((-packet.profile.objective.quadratic : ℚ) : ℝ))) := by
      intro positive left right
      have positiveQ : 0 < -packet.profile.objective.quadratic := by exact_mod_cast positive
      have leftQ : packet.profile.domain.lower ≤
          -(packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear) /
            (2 * -packet.profile.objective.quadratic) := by exact_mod_cast left
      have rightQ : -(packet.profile.dual.slope * packet.profile.moment.slope - packet.profile.objective.linear) /
            (2 * -packet.profile.objective.quadratic) ≤ packet.profile.domain.upper := by
        exact_mod_cast right
      exact_mod_cast residualVertex positiveQ leftQ rightQ
    have nonnegative := quadratic_nonnegative_on_interval domainReal lowerReal upperReal
      vertexReal point.property
    dsimp [quadraticReal, affineReal]
    push_cast at nonnegative
    nlinarith
  have dualUpper := global_affine_dual_upper law
    (fun point => quadraticReal packet.profile.objective point.1)
    (fun point => affineReal packet.profile.moment point.1)
    (packet.profile.momentTarget : ℝ) (packet.profile.dual.intercept : ℝ)
    (packet.profile.dual.slope : ℝ) objectiveIntegrable momentIntegrable momentFixed majorant
  have dualValueReal : (packet.profile.dual.intercept : ℝ) +
      (packet.profile.dual.slope : ℝ) * (packet.profile.momentTarget : ℝ) =
      (packet.profile.dualBound : ℝ) := by exact_mod_cast dualValue.symm
  rw [dualValueReal] at dualUpper
  have numericalReal : (0 : ℝ) ≤ (packet.channels.total : ℝ) := by
    exact_mod_cast numericalNonnegative
  have endReal : (packet.profile.dualBound : ℝ) + (packet.channels.total : ℝ) =
      (packet.profile.endToEndUpper : ℝ) := by exact_mod_cast endComposition.symm
  nlinarith

def Meaning (source request lawBytes dualBytes : List UInt8) (limits : Limits) (bits : Nat)
    (sourceDigest lawDigest dualDigest : String) : Prop :=
  ∃ sourceValue requestValue lawValue dualValue packet claim law dual,
    Grammar.ByteDocument source sourceValue ∧ Grammar.Admissible limits source sourceValue ∧
    decodePacket bits sourceValue = some packet ∧
    Grammar.ByteDocument request requestValue ∧ Grammar.Admissible limits request requestValue ∧
    decodeRequest bits requestValue = some claim ∧
    Grammar.ByteDocument lawBytes lawValue ∧ Grammar.Admissible limits lawBytes lawValue ∧
    decodeLawArtifact lawValue = some law ∧
    Grammar.ByteDocument dualBytes dualValue ∧ Grammar.Admissible limits dualBytes dualValue ∧
    decodeDualArtifact bits dualValue = some dual ∧
    claim.sourceDigest = sourceDigest ∧ packet.law.sourceDigest = lawDigest ∧
    packet.profile.dualWitnessDigest = dualDigest ∧ LawProjection law packet ∧
    dual.Projects packet ∧ packet.Valid ∧ claim.Accepts packet

structure OriginalCertificate (source request lawBytes dualBytes : List UInt8)
    (limits : Limits) (bits : Nat) (sourceDigest lawDigest dualDigest : String) where
  packet : Packet
  claim : Request
  law : LawArtifact
  dual : DualArtifact
  source_decoded : decodeBytes (decodePacket bits) source limits = some packet
  request_decoded : decodeBytes (decodeRequest bits) request limits = some claim
  law_decoded : decodeBytes decodeLawArtifact lawBytes limits = some law
  dual_decoded : decodeBytes (decodeDualArtifact bits) dualBytes limits = some dual
  source_identity : claim.sourceDigest = sourceDigest
  law_identity : packet.law.sourceDigest = lawDigest
  dual_identity : packet.profile.dualWitnessDigest = dualDigest
  law_projection : LawProjection law packet
  dual_projection : dual.Projects packet
  numeric_valid : packet.Valid
  request_accepts : claim.Accepts packet

theorem OriginalCertificate.source_meaning {source request lawBytes dualBytes limits bits
    sourceDigest lawDigest dualDigest}
    (certificate : OriginalCertificate source request lawBytes dualBytes limits bits
      sourceDigest lawDigest dualDigest) :
    Meaning source request lawBytes dualBytes limits bits sourceDigest lawDigest dualDigest := by
  obtain ⟨sourceValue, sourceGrammar, sourceResources, sourceDecoded⟩ :=
    decodeBytes_sound certificate.source_decoded
  obtain ⟨requestValue, requestGrammar, requestResources, requestDecoded⟩ :=
    decodeBytes_sound certificate.request_decoded
  obtain ⟨lawValue, lawGrammar, lawResources, lawDecoded⟩ :=
    decodeBytes_sound certificate.law_decoded
  obtain ⟨dualValue, dualGrammar, dualResources, dualDecoded⟩ :=
    decodeBytes_sound certificate.dual_decoded
  exact ⟨sourceValue, requestValue, lawValue, dualValue, certificate.packet, certificate.claim,
    certificate.law, certificate.dual, sourceGrammar, sourceResources, sourceDecoded,
    requestGrammar, requestResources, requestDecoded, lawGrammar, lawResources, lawDecoded,
    dualGrammar, dualResources, dualDecoded, certificate.source_identity, certificate.law_identity,
    certificate.dual_identity, certificate.law_projection, certificate.dual_projection,
    certificate.numeric_valid, certificate.request_accepts⟩

theorem meaning_sound {source request lawBytes dualBytes limits bits sourceDigest lawDigest dualDigest}
    (meaning : Meaning source request lawBytes dualBytes limits bits sourceDigest lawDigest dualDigest) :
    ∃ packet, packet.Valid ∧ RobustConclusion packet := by
  rcases meaning with ⟨sourceValue, requestValue, lawValue, dualValue, packet, claim, law, dual,
    sourceGrammar, sourceResources, sourceDecoded, requestGrammar, requestResources, requestDecoded,
    lawGrammar, lawResources, lawDecoded, dualGrammar, dualResources, dualDecoded,
    sourceIdentity, lawIdentity, dualIdentity, lawProjection, dualProjection, valid, accepts⟩
  exact ⟨packet, valid, packet_sound packet valid⟩

theorem OriginalCertificate.sound {source request lawBytes dualBytes limits bits
    sourceDigest lawDigest dualDigest}
    (certificate : OriginalCertificate source request lawBytes dualBytes limits bits
      sourceDigest lawDigest dualDigest) :
    Meaning source request lawBytes dualBytes limits bits sourceDigest lawDigest dualDigest ∧
      RobustConclusion certificate.packet :=
  ⟨certificate.source_meaning, packet_sound certificate.packet certificate.numeric_valid⟩

#print axioms quadratic_nonnegative_on_interval
#print axioms packet_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_sound
#print axioms OriginalCertificate.sound

end SciCert.UQ.RobustSource
