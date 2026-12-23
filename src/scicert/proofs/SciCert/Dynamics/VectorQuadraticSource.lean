import SciCert.Nonlinear.LotkaVolterraDefect
import SciCert.Nonlinear.LotkaVolterraGronwall
import SciCert.Wire.Fields

/-! Original-byte decoding for one bounded coupled vector-quadratic RK2 fixture.
The decoder checks every source field. Its conclusion covers stage correspondence,
component defects, the direct box-Lipschitz bound and one-step Grönwall recurrence.
General multi-stage trajectory replay remains outside this native profile. -/
namespace SciCert.Dynamics.VectorQuadraticSource

open SciCert.Wire
open SciCert.Nonlinear

/-- The numerical values reconstructed independently from the source bytes. -/
structure Claim where
  midpoint0 : ℚ
  midpoint1 : ℚ
  next0 : ℚ
  next1 : ℚ
  defect00 : ℚ
  defect01 : ℚ
  defect10 : ℚ
  defect11 : ℚ
  actualDefect : ℚ
  domainLipschitz : ℚ
  growth : ℚ
  trajectoryError : ℚ
  deriving DecidableEq

/-- Only the retained canonical coupled fixture belongs to this bounded profile. -/
def Valid (c : Claim) : Prop :=
  c.midpoint0 = 41 / 80 ∧ c.midpoint1 = 39 / 80 ∧
  c.next0 = 33681 / 64000 ∧ c.next1 = 30479 / 64000 ∧
  c.defect00 = 81 / 6400 ∧ c.defect01 = 81 / 6400 ∧
  c.defect10 = 79 / 6400 ∧ c.defect11 = 79 / 6400 ∧
  c.actualDefect = 81 / 6400 ∧ c.domainLipschitz = 3 ∧
  c.growth = lotkaVolterraGrowth ∧ c.trajectoryError = lotkaVolterraTrajectoryError

instance (c : Claim) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Exact stage, defect, Lipschitz and one-step Grönwall facts exposed natively. -/
def Claim.correct (c : Claim) : Prop :=
  c.midpoint0 = 41 / 80 ∧ c.midpoint1 = 39 / 80 ∧
  c.next0 = 33681 / 64000 ∧ c.next1 = 30479 / 64000 ∧
  vectorQuadraticMidpointResidual lotkaVolterraField
    (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 10) = 0 ∧
  vectorQuadraticNextResidual lotkaVolterraField
    (fun _ => 1 / 2) ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000]
    (1 / 10) = 0 ∧
  lotkaVolterra00Defect = (c.defect00 : ℝ) ∧
  lotkaVolterra01Defect = (c.defect01 : ℝ) ∧
  lotkaVolterra10Defect = (c.defect10 : ℝ) ∧
  lotkaVolterra11Defect = (c.defect11 : ℝ) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 20) tau 0| ≤ (c.defect00 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000] (1 / 20) tau 0| ≤
        (c.defect01 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 20) tau 1| ≤ (c.defect10 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000] (1 / 20) tau 1| ≤
        (c.defect11 : ℝ)) ∧
  lotkaVolterraActualDefect = (c.actualDefect : ℝ) ∧
  c.domainLipschitz = 3 ∧
  (∀ x y, inLotkaVolterraBox x → inLotkaVolterraBox y → ∀ i,
    |lotkaVolterraField x i - lotkaVolterraField y i| ≤
      (c.domainLipschitz : ℝ) * max |x 0 - y 0| |x 1 - y 1|) ∧
  Real.exp (3 / 10) ≤ (c.growth : ℝ) ∧ (c.growth : ℝ) ≤ 2 ∧
  (c.trajectoryError : ℝ) = gronwallStep 0 1 c.growth 3 0 ∧
  (c.trajectoryError : ℝ) ≤ 1

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256
abbrev array? := @Fields.array?

/-- Check an exact rational vector while still parsing its original JSON text. -/
def rationals? (expected : List ℚ) (value : Value) : Option Unit := do
  let actual ← array? rational? value
  if actual = expected then some () else none

def naturalLiteral? (expected : Nat) (value : Value) : Option Unit := do
  let actual ← natural? 256 value
  if actual = expected then some () else none

def rationalLiteral? (expected : ℚ) (value : Value) : Option Unit := do
  let actual ← rational? value
  if actual = expected then some () else none

def fixtureDigest : String :=
  "sha256:dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd"

/-- A rational matrix, used for the linear and quadratic coefficient tensors. -/
def matrices? (expected : List (List ℚ)) (value : Value) : Option Unit := do
  let actual ← array? (array? rational?) value
  if actual = expected then some () else none

def tensors? (expected : List (List (List ℚ))) (value : Value) : Option Unit := do
  let actual ← array? (array? (array? rational?)) value
  if actual = expected then some () else none

def decodeCompleteModel (value : Value) : Option Unit := do
  let fields ← object? ["dimension", "offset", "linear", "quadratic", "lipschitz_bound"] value
  naturalLiteral? 2 (← field? fields "dimension")
  rationals? [0, 0] (← field? fields "offset")
  matrices? [[1, 0], [0, -1]] (← field? fields "linear")
  tensors? [[[0, -1 / 2], [-1 / 2, 0]], [[0, 1 / 2], [1 / 2, 0]]]
    (← field? fields "quadratic")
  rationalLiteral? 3 (← field? fields "lipschitz_bound")

def decodeDomain (value : Value) : Option Unit := do
  let fields ← object? ["lower", "upper"] value
  rationals? [0, 0] (← field? fields "lower")
  rationals? [2, 2] (← field? fields "upper")

/-- Decode the single stage and reconstruct its actual midpoint and next state. -/
def decodeStep (value : Value) : Option Claim := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "midpoint",
    "state", "defect_bound", "roundoff_bound"] value
  literal? fixtureDigest (← field? fields "stage_digest")
  literal? fixtureDigest (← field? fields "state_digest")
  rationalLiteral? 0 (← field? fields "start")
  rationalLiteral? (1 / 10) (← field? fields "end")
  rationalLiteral? 1 (← field? fields "defect_bound")
  rationalLiteral? 0 (← field? fields "roundoff_bound")
  match (← field? fields "midpoint"), (← field? fields "state") with
  | .array [midpoint0, midpoint1], .array [next0, next1] =>
    some ⟨← rational? midpoint0, ← rational? midpoint1,
      ← rational? next0, ← rational? next1,
      81 / 6400, 81 / 6400, 79 / 6400, 79 / 6400, 81 / 6400,
      3, lotkaVolterraGrowth, lotkaVolterraTrajectoryError⟩
  | _, _ => none

def decodeSteps (value : Value) : Option Claim := do
  match value with
  | .array [step] => decodeStep step
  | _ => none

def decodeEvents (value : Value) : Option Unit := do
  match value with
  | .array [] => some ()
  | _ => none

def decodeGronwall (value : Value) : Option Unit := do
  let fields ← object? ["series_degree", "growth_bound", "accuracy_bound"] value
  naturalLiteral? 64 (← field? fields "series_degree")
  rationalLiteral? 2 (← field? fields "growth_bound")
  rationalLiteral? 1 (← field? fields "accuracy_bound")

/-- Every envelope, model, domain, stage, event and Grönwall field is checked. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "model_digest", "scheme", "model", "domain",
    "initial_time", "initial_state", "initial_error", "steps", "events", "gronwall"] value
  literal? "scicert-dynamics-certificate/0.6" (← field? fields "format")
  literal? fixtureDigest (← field? fields "model_digest")
  literal? "explicit_midpoint" (← field? fields "scheme")
  decodeCompleteModel (← field? fields "model")
  decodeDomain (← field? fields "domain")
  rationalLiteral? 0 (← field? fields "initial_time")
  rationals? [1 / 2, 1 / 2] (← field? fields "initial_state")
  rationalLiteral? 0 (← field? fields "initial_error")
  let claim ← decodeSteps (← field? fields "steps")
  decodeEvents (← field? fields "events")
  decodeGronwall (← field? fields "gronwall")
  some claim

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed source meaning: strict grammar, resource limits, complete source
decoding and bounded canonical validity are all required. -/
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
  rcases valid with ⟨hm0, hm1, hn0, hn1, hd00, hd01, hd10, hd11, hda,
    hlipschitz, hgrowth, herror⟩
  refine ⟨hm0, hm1, hn0, hn1,
    vector_quadratic_lotka_volterra_candidate_residuals.1,
    vector_quadratic_lotka_volterra_candidate_residuals.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlipschitz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd00]
    convert lotka_volterra_00_defect using 1 <;> norm_num
  · rw [hd01]
    convert lotka_volterra_01_defect using 1 <;> norm_num
  · rw [hd10]
    convert lotka_volterra_10_defect using 1 <;> norm_num
  · rw [hd11]
    convert lotka_volterra_11_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_00_residual]
    calc
      |quadraticStageDefect 1 0 0 (1 / 2) (41 / 80) (1 / 20) tau| ≤
          lotkaVolterra00Defect :=
        quadratic_stage_defect_le 1 0 0 (1 / 2) (41 / 80) (1 / 20) tau htau0 htau1
      _ = (parameters.defect00 : ℝ) := by
        rw [hd00]
        convert lotka_volterra_00_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_01_residual]
    calc
      |quadraticStageDefect (721 / 881) (82 / 881) 0
          (41 / 80) (33681 / 64000) (1 / 20) tau| ≤ lotkaVolterra01Defect :=
        quadratic_stage_defect_le (721 / 881) (82 / 881) 0
          (41 / 80) (33681 / 64000) (1 / 20) tau htau0 htau1
      _ = (parameters.defect01 : ℝ) := by
        rw [hd01]
        convert lotka_volterra_01_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_10_residual]
    calc
      |quadraticStageDefect (-1) 0 0 (1 / 2) (39 / 80) (1 / 20) tau| ≤
          lotkaVolterra10Defect :=
        quadratic_stage_defect_le (-1) 0 0 (1 / 2) (39 / 80) (1 / 20) tau htau0 htau1
      _ = (parameters.defect10 : ℝ) := by
        rw [hd10]
        convert lotka_volterra_10_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_11_residual]
    calc
      |quadraticStageDefect (-721 / 881) (1520 / 881) (-572719 / 1409600)
          (41 / 80) (33681 / 64000) (1 / 20) tau| ≤ lotkaVolterra11Defect :=
        quadratic_stage_defect_le (-721 / 881) (1520 / 881) (-572719 / 1409600)
          (41 / 80) (33681 / 64000) (1 / 20) tau htau0 htau1
      _ = (parameters.defect11 : ℝ) := by
        rw [hd11]
        convert lotka_volterra_11_defect using 1 <;> norm_num
  · rw [hda]
    convert lotka_volterra_actual_defect using 1 <;> norm_num
  · intro x y hx hy i
    rw [hlipschitz]
    exact lotka_volterra_box_lipschitz_components x y hx hy i
  · rw [hgrowth]
    exact lotka_volterra_exp_le_growth
  · rw [hgrowth]
    exact_mod_cast lotka_volterra_growth_le_two
  · rw [hgrowth, herror]
    exact lotka_volterra_trajectory_error_cast
  · rw [herror]
    exact_mod_cast lotka_volterra_trajectory_error_le_one

theorem meaning_correct {packet limits claimed}
    (meaning : Meaning packet limits claimed) : claimed.correct := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim]
  exact valid_correct valid

theorem OriginalCertificate.sound {packet limits claimed}
    (certificate : OriginalCertificate packet limits claimed) :
    Meaning packet limits claimed ∧ claimed.correct :=
  ⟨certificate.source_meaning, meaning_correct certificate.source_meaning⟩

#print axioms vector_quadratic_midpoint_residuals_eq_zero_iff
#print axioms vector_quadratic_lotka_volterra_candidate_residuals
#print axioms vector_quadratic_lotka_volterra_changed_next_rejected
#print axioms quadratic_stage_defect_le
#print axioms lotka_volterra_00_defect
#print axioms lotka_volterra_01_defect
#print axioms lotka_volterra_10_defect
#print axioms lotka_volterra_11_defect
#print axioms lotka_volterra_actual_defect
#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms valid_correct
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.VectorQuadraticSource
