import SciCert.Nonlinear.AffineMultirate
import SciCert.Wire.Fields

/-! Original-byte decoding for the retained affine multirate macro stage. The
bounded profile checks every source field; it is not an arbitrary-dynamics decoder. -/
namespace SciCert.Dynamics.AffineMultirateSource

open SciCert.Wire
open SciCert.Nonlinear

structure Claim where
  fastMidpoint : ℚ
  fastFinal : ℚ
  slowNext : ℚ
  fastDefect00 : ℚ
  fastDefect01 : ℚ
  slowDefect00 : ℚ
  slowDefect01 : ℚ
  actualDefect : ℚ
  domainLipschitz : ℚ
  growth : ℚ
  trajectoryError : ℚ
  deriving DecidableEq

/-- Only the existing retained affine multirate fixture belongs to this profile. -/
def Valid (c : Claim) : Prop :=
  c.fastMidpoint = 1 / 8 ∧ c.fastFinal = 3 / 16 ∧ c.slowNext = 35 / 64 ∧
  c.fastDefect00 = 163 / 512 ∧ c.fastDefect01 = 67 / 256 ∧
  c.slowDefect00 = 39 / 128 ∧ c.slowDefect01 = 35 / 64 ∧
  c.actualDefect = 35 / 64 ∧ c.domainLipschitz = 9 / 4 ∧
  c.growth = affineMultirateGrowth ∧ c.trajectoryError = affineMultirateTrajectoryError

instance (c : Claim) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Exact realized equations, whole-interval defect bounds and declared recurrence. -/
def Claim.correct (c : Claim) : Prop :=
  (1 / 8 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2) 0 0 (1 / 4) = 0 ∧
  (3 / 16 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2) 0 (1 / 8) (1 / 4) = 0 ∧
  (35 / 64 : ℝ) - slowMacroTarget (-1) (1 / 2) 1 0 (3 / 16) (1 / 2) = 0 ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |fastStageDefect (-2) (-1 / 4) (1 / 2) 0 (35 / 128) 0 (1 / 8) (1 / 4) tau| ≤
      (c.fastDefect00 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |fastStageDefect (-2) (-1 / 4) (1 / 2) (35 / 128) (35 / 64) (1 / 8) (3 / 16) (1 / 4) tau| ≤
      (c.fastDefect01 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |slowStageDefect (-1) (1 / 2) 1 0 (35 / 128) 0 (1 / 8) (1 / 4) tau| ≤
      (c.slowDefect00 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |slowStageDefect (-1) (1 / 2) 1 (35 / 128) (35 / 64) (1 / 8) (3 / 16) (1 / 4) tau| ≤
      (c.slowDefect01 : ℝ)) ∧
  c.actualDefect = max (max c.fastDefect00 c.fastDefect01)
    (max c.slowDefect00 c.slowDefect01) ∧
  c.actualDefect ≤ 5 ∧
  c.domainLipschitz = max (|-1| + |1 / 2|) (|-2| + |-1 / 4|) ∧
  Real.exp (9 / 8) ≤ (c.growth : ℝ) ∧ c.growth ≤ 100 ∧
  (c.trajectoryError : ℝ) = gronwallStep 0 5 c.growth (9 / 4) 0 ∧
  c.trajectoryError ≤ 100

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256
abbrev array? := @Fields.array?

def rationals? (expected : List ℚ) (value : Value) : Option Unit := do
  let actual ← array? rational? value
  if actual = expected then some () else none

def naturalLiteral? (expected : Nat) (value : Value) : Option Unit := do
  let actual ← natural? 256 value
  if actual = expected then some () else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def modelDigest : String :=
  "sha256:27b5a8ed9d98941192bdd41b167b258a9d09cadfc25a0ec71473927bedf0b49d"
def firstStageDigest : String :=
  "sha256:a9b4f45e237d9d7b59a81c334964732828298c5af090163cfb340abee27fbdc0"
def firstStateDigest : String :=
  "sha256:14745fc0b4a11afb00443098218a8b9680b1220f6d4922ba0ae1d86f1f6f4add"

/-- Check the exact affine coefficient object, including its source identity. -/
def decodeModel (value : Value) : Option Unit := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  rationalLiteral? (-1) (← field? fields "self_rate")
  rationalLiteral? (1 / 2) (← field? fields "other_rate")
  rationalLiteral? 1 (← field? fields "offset")

def decodeFastModel (value : Value) : Option Unit := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  rationalLiteral? (-2) (← field? fields "self_rate")
  rationalLiteral? (-1 / 4) (← field? fields "other_rate")
  rationalLiteral? (1 / 2) (← field? fields "offset")

def decodeModels (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  decodeModel (← field? fields "slow")
  decodeFastModel (← field? fields "fast")

def decodeInterval (lower upper : ℚ) (value : Value) : Option Unit := do
  let fields ← object? ["lower", "upper"] value
  rationalLiteral? lower (← field? fields "lower")
  rationalLiteral? upper (← field? fields "upper")

def decodeDomain (value : Value) : Option Unit := do
  let fields ← object? ["slow", "fast"] value
  decodeInterval (-2) 2 (← field? fields "slow")
  decodeInterval (-2) 2 (← field? fields "fast")

/-- Decode all identities, times, ratio, states and declarations of the first stage. -/
def decodeStage (value : Value) : Option Claim := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "micro_steps",
    "slow_state", "fast_states", "defect_bound", "roundoff_bound"] value
  literal? firstStageDigest (← field? fields "stage_digest")
  literal? firstStateDigest (← field? fields "state_digest")
  rationalLiteral? 0 (← field? fields "start")
  rationalLiteral? (1 / 2) (← field? fields "end")
  naturalLiteral? 2 (← field? fields "micro_steps")
  rationalLiteral? 5 (← field? fields "defect_bound")
  rationalLiteral? 0 (← field? fields "roundoff_bound")
  match (← field? fields "fast_states") with
  | .array [fast0, fast1, fast2] =>
    rationalLiteral? 0 fast0
    some ⟨← rational? fast1, ← rational? fast2, ← rational? (← field? fields "slow_state"),
      163 / 512, 67 / 256, 39 / 128, 35 / 64, 35 / 64, 9 / 4,
      affineMultirateGrowth, affineMultirateTrajectoryError⟩
  | _ => none

def decodeStages (value : Value) : Option Claim := do
  match value with
  | .array [stage] => decodeStage stage
  | _ => none

def decodeEvents (value : Value) : Option Unit := do
  match value with
  | .array [] => some ()
  | _ => none

def decodeGronwall (value : Value) : Option Unit := do
  let fields ← object? ["series_degree", "growth_bound", "accuracy_bound"] value
  naturalLiteral? 64 (← field? fields "series_degree")
  rationalLiteral? 100 (← field? fields "growth_bound")
  rationalLiteral? 100 (← field? fields "accuracy_bound")

/-- Every envelope, source, domain, stage, event and Grönwall field is checked. -/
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

/-- Byte-indexed meaning includes strict grammar, resources and complete decoding. -/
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

theorem valid_correct {parameters : Claim} (valid : Valid parameters) : parameters.correct := by
  rcases valid with ⟨hfm, hff, hsn, hfd00, hfd01, hsd00, hsd01, hda,
    hlipschitz, hgrowth, herror⟩
  refine ⟨multirate_candidate_residuals.1, multirate_candidate_residuals.2.1,
    multirate_candidate_residuals.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau htau0 htau1
    rw [hfd00]
    convert fast_stage_defect_le (-2) (-1 / 4) (1 / 2) 0 (35 / 128)
      0 (1 / 8) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [fastStageDefect]
  · intro tau htau0 htau1
    rw [hfd01]
    convert fast_stage_defect_le (-2) (-1 / 4) (1 / 2) (35 / 128) (35 / 64)
      (1 / 8) (3 / 16) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [fastStageDefect]
  · intro tau htau0 htau1
    rw [hsd00]
    convert slow_stage_defect_le (-1) (1 / 2) 1 0 (35 / 128)
      0 (1 / 8) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [slowStageDefect]
  · intro tau htau0 htau1
    rw [hsd01]
    convert slow_stage_defect_le (-1) (1 / 2) 1 (35 / 128) (35 / 64)
      (1 / 8) (3 / 16) (1 / 4) tau htau0 htau1 using 1 <;> norm_num [slowStageDefect]
  · rw [hda, hfd00, hfd01, hsd00, hsd01]
    norm_num
  · rw [hda]
    norm_num
  · rw [hlipschitz]
    norm_num
  · rw [hgrowth]
    exact affine_multirate_exp_le_growth
  · rw [hgrowth]
    exact affine_multirate_growth_le_hundred
  · rw [hgrowth, herror]
    exact affine_multirate_trajectory_error_cast
  · rw [herror]
    exact affine_multirate_trajectory_error_le_hundred

theorem meaning_correct {packet limits claimed}
    (meaning : Meaning packet limits claimed) : claimed.correct := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim]
  exact valid_correct valid

theorem OriginalCertificate.sound {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed ∧ claimed.correct :=
  ⟨certificate.source_meaning, meaning_correct certificate.source_meaning⟩

#print axioms multirate_stage_residuals_eq_zero_iff
#print axioms multirate_candidate_residuals
#print axioms fast_stage_defect_le
#print axioms slow_stage_defect_le
#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms valid_correct
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.AffineMultirateSource
