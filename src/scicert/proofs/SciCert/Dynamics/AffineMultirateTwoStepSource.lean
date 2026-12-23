import SciCert.Dynamics.AffineMultirateSource

set_option maxHeartbeats 4000000

/-! Original-byte decoding for the retained variable-ratio two-stage affine
multirate trajectory: two fast microsteps, then one fast microstep. -/
namespace SciCert.Dynamics.AffineMultirateTwoStepSource

open SciCert.Wire
open SciCert.Nonlinear
open SciCert.Dynamics.AffineMultirateSource

structure SecondClaim where
  fastFinal : ℚ
  slowNext : ℚ
  fastDefect : ℚ
  slowDefect : ℚ
  actualDefect : ℚ
  amplification : ℚ
  growth : ℚ
  trajectoryError : ℚ
  deriving DecidableEq

structure Claim where
  first : AffineMultirateSource.Claim
  second : SecondClaim
  deriving DecidableEq

def SecondClaim.valid (c : SecondClaim) : Prop :=
  c.fastFinal = 189 / 1024 ∧ c.slowNext = 5597 / 8192 ∧
  c.fastDefect = 925 / 32768 ∧ c.slowDefect = 1117 / 8192 ∧
  c.actualDefect = 1117 / 8192 ∧ c.amplification = affineMultirateSecondGrowth ∧
  c.growth = affineMultirateTwoStepGrowth ∧
  c.trajectoryError = affineMultirateTwoStepTrajectoryError

def Valid (c : Claim) : Prop :=
  AffineMultirateSource.Valid c.first ∧ c.second.valid

instance (c : SecondClaim) : Decidable (c.valid) := by
  unfold SecondClaim.valid
  infer_instance

instance (c : Claim) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Exact second-stage defects and accumulated variable-ratio recurrence. -/
def SecondClaim.correct (c : SecondClaim) : Prop :=
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |fastStageDefect (-2) (-1 / 4) (1 / 2) (35 / 64) (5597 / 8192)
      (3 / 16) (189 / 1024) (1 / 4) tau| ≤ (c.fastDefect : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |slowStageDefect (-1) (1 / 2) 1 (35 / 64) (5597 / 8192)
      (3 / 16) (189 / 1024) (1 / 4) tau| ≤ (c.slowDefect : ℝ)) ∧
  c.actualDefect = max c.fastDefect c.slowDefect ∧ c.actualDefect ≤ 5 ∧
  Real.exp (9 / 16) ≤ (c.amplification : ℝ) ∧
  (c.growth : ℝ) = (affineMultirateGrowth : ℝ) * (c.amplification : ℝ) ∧
  c.growth ≤ 100 ∧
  (c.trajectoryError : ℝ) =
    gronwallStep affineMultirateTrajectoryError 5 c.amplification (9 / 4) 0 ∧
  c.trajectoryError ≤ 100

def Claim.correct (c : Claim) : Prop :=
  c.first.correct ∧
  (189 / 1024 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2)
    (35 / 64) (3 / 16) (1 / 4) = 0 ∧
  (5597 / 8192 : ℝ) - slowMacroTarget (-1) (1 / 2) 1
    (35 / 64) (189 / 1024) (1 / 4) = 0 ∧
  c.second.correct

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256
abbrev array? := @Fields.array?
abbrev rationals? := AffineMultirateSource.rationals?
abbrev naturalLiteral? := AffineMultirateSource.naturalLiteral?
abbrev rationalLiteral? := AffineMultirateSource.rationalLiteral?
abbrev modelDigest := AffineMultirateSource.modelDigest
abbrev decodeModels := AffineMultirateSource.decodeModels
abbrev decodeDomain := AffineMultirateSource.decodeDomain
abbrev decodeEvents := AffineMultirateSource.decodeEvents
abbrev decodeGronwall := AffineMultirateSource.decodeGronwall

def secondStageDigest : String :=
  "sha256:476e3c6c9d71df88d6622ece0987f45dd75f9df9c415a97d4dbbf8dbab5df465"
def secondStateDigest : String :=
  "sha256:12239e541c30cfe7b4c989dff491dd7fff249fcf2efcc988c318912ee46d4151"

/-- Decode the actual one-microstep second stage and all of its declarations. -/
def decodeSecondStage (value : Value) : Option SecondClaim := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "micro_steps",
    "slow_state", "fast_states", "defect_bound", "roundoff_bound"] value
  literal? secondStageDigest (← field? fields "stage_digest")
  literal? secondStateDigest (← field? fields "state_digest")
  rationalLiteral? (1 / 2) (← field? fields "start")
  rationalLiteral? (3 / 4) (← field? fields "end")
  naturalLiteral? 1 (← field? fields "micro_steps")
  rationalLiteral? 5 (← field? fields "defect_bound")
  rationalLiteral? 0 (← field? fields "roundoff_bound")
  match (← field? fields "fast_states") with
  | .array [fast0, fast1] =>
    rationalLiteral? (3 / 16) fast0
    some ⟨← rational? fast1, ← rational? (← field? fields "slow_state"),
      925 / 32768, 1117 / 8192, 1117 / 8192, affineMultirateSecondGrowth,
      affineMultirateTwoStepGrowth, affineMultirateTwoStepTrajectoryError⟩
  | _ => none

def decodeStages (value : Value) : Option Claim := do
  match value with
  | .array [first, second] =>
    some ⟨← AffineMultirateSource.decodeStage first, ← decodeSecondStage second⟩
  | _ => none

/-- Every envelope, model, domain, stage, event and Grönwall field is checked. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "model_digest", "scheme", "models", "domain", "initial_time",
    "initial_slow", "initial_fast", "initial_error", "stages", "events", "gronwall"] value
  literal? "scicert-multirate-coupling/0.1" (← field? fields "format")
  literal? modelDigest (← field? fields "model_digest")
  literal? "frozen-slow-fast-micro-slow-macro/v1" (← field? fields "scheme")
  decodeModels (← field? fields "models")
  decodeDomain (← field? fields "domain")
  rationalLiteral? 0 (← field? fields "initial_time")
  rationalLiteral? 0 (← field? fields "initial_slow")
  rationalLiteral? 0 (← field? fields "initial_fast")
  rationalLiteral? 0 (← field? fields "initial_error")
  let claim ← decodeStages (← field? fields "stages")
  decodeEvents (← field? fields "events")
  decodeGronwall (← field? fields "gronwall")
  some claim

abbrev decodeBytes := @Fields.decodeBytes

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

theorem second_valid_correct {c : SecondClaim} (valid : c.valid) : c.correct := by
  rcases valid with ⟨hff, hsn, hfd, hsd, hda, hamplification, hgrowth, herror⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau htau0 htau1
    rw [hfd]
    convert fast_stage_defect_le (-2) (-1 / 4) (1 / 2) (35 / 64) (5597 / 8192)
      (3 / 16) (189 / 1024) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [fastStageDefect]
  · intro tau htau0 htau1
    rw [hsd]
    convert slow_stage_defect_le (-1) (1 / 2) 1 (35 / 64) (5597 / 8192)
      (3 / 16) (189 / 1024) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [slowStageDefect]
  · rw [hda, hfd, hsd]
    norm_num
  · rw [hda]
    norm_num
  · rw [hamplification]
    exact affine_multirate_second_exp_le_growth
  · rw [hgrowth, hamplification]
    exact affine_multirate_two_step_growth_cast
  · rw [hgrowth]
    exact affine_multirate_two_step_growth_le_hundred
  · rw [herror, hamplification]
    exact affine_multirate_two_step_trajectory_error_cast
  · rw [herror]
    exact affine_multirate_two_step_trajectory_error_le_hundred

theorem valid_correct {c : Claim} (valid : Valid c) : c.correct := by
  rcases valid with ⟨first, second⟩
  exact ⟨AffineMultirateSource.valid_correct first,
    multirate_second_candidate_residuals.1, multirate_second_candidate_residuals.2,
    second_valid_correct second⟩

theorem meaning_correct {packet limits claimed}
    (meaning : Meaning packet limits claimed) : claimed.correct := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim]
  exact valid_correct valid

theorem OriginalCertificate.sound {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed ∧ claimed.correct :=
  ⟨certificate.source_meaning, meaning_correct certificate.source_meaning⟩

#print axioms multirate_second_candidate_residuals
#print axioms decodeBytes_sound
#print axioms second_valid_correct
#print axioms valid_correct
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.AffineMultirateTwoStepSource
