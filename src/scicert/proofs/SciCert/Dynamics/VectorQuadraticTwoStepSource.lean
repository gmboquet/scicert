import SciCert.Dynamics.VectorQuadraticSource
import SciCert.Nonlinear.LotkaVolterraTwoStep

set_option maxHeartbeats 4000000

/-! Original-byte decoding for exactly two retained coupled RK2 steps. -/
namespace SciCert.Dynamics.VectorQuadraticTwoStepSource

open SciCert.Wire
open SciCert.Nonlinear
open SciCert.Dynamics.VectorQuadraticSource

structure SecondClaim where
  midpoint0 : ℚ
  midpoint1 : ℚ
  next0 : ℚ
  next1 : ℚ
  defect00 : ℚ
  defect01 : ℚ
  defect10 : ℚ
  defect11 : ℚ
  actualDefect : ℚ
  growth : ℚ
  trajectoryError : ℚ
  deriving DecidableEq

structure Claim where
  first : VectorQuadraticSource.Claim
  second : SecondClaim
  deriving DecidableEq

def SecondClaim.valid (c : SecondClaim) : Prop :=
  c.midpoint0 = 44240700801 / 81920000000 ∧
  c.midpoint1 = 38089027199 / 81920000000 ∧
  c.next0 = 37256201209505809913601 / 67108864000000000000000 ∧
  c.next1 = 30524380051970030086399 / 67108864000000000000000 ∧
  c.defect00 = 89325273147409913601 / 6710886400000000000000 ∧
  c.defect01 = 89325273147409913601 / 6710886400000000000000 ∧
  c.defect10 = 78865793128430086399 / 6710886400000000000000 ∧
  c.defect11 = 78865793128430086399 / 6710886400000000000000 ∧
  c.actualDefect = 89325273147409913601 / 6710886400000000000000 ∧
  c.growth = lotkaVolterraTwoStepGrowth ∧
  c.trajectoryError = lotkaVolterraTwoStepTrajectoryError

def Valid (c : Claim) : Prop :=
  VectorQuadraticSource.Valid c.first ∧ c.second.valid

instance (c : SecondClaim) : Decidable (c.valid) := by
  unfold SecondClaim.valid
  infer_instance

instance (c : Claim) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

/-- Exact second-stage defects and the accumulated two-step recurrence. -/
def SecondClaim.correct (c : SecondClaim) : Prop :=
  lotkaVolterraTwo00Defect = (c.defect00 : ℝ) ∧
  lotkaVolterraTwo01Defect = (c.defect01 : ℝ) ∧
  lotkaVolterraTwo10Defect = (c.defect10 : ℝ) ∧
  lotkaVolterraTwo11Defect = (c.defect11 : ℝ) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      (1 / 20) tau 0| ≤ (c.defect00 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      ![37256201209505809913601 / 67108864000000000000000,
        30524380051970030086399 / 67108864000000000000000]
      (1 / 20) tau 0| ≤ (c.defect01 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      (1 / 20) tau 1| ≤ (c.defect10 : ℝ)) ∧
  (∀ tau, 0 ≤ tau → tau ≤ 1 →
    |vectorQuadraticStageDefect lotkaVolterraField
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      ![37256201209505809913601 / 67108864000000000000000,
        30524380051970030086399 / 67108864000000000000000]
      (1 / 20) tau 1| ≤ (c.defect11 : ℝ)) ∧
  lotkaVolterraTwoActualDefect = (c.actualDefect : ℝ) ∧
  (c.growth : ℝ) = (lotkaVolterraGrowth : ℝ) * (lotkaVolterraGrowth : ℝ) ∧
  (c.growth : ℝ) ≤ 4 ∧
  (c.trajectoryError : ℝ) =
    gronwallStep (lotkaVolterraTrajectoryError : ℝ) 1 lotkaVolterraGrowth 3 0 ∧
  (c.trajectoryError : ℝ) ≤ 1

def Claim.correct (c : Claim) : Prop :=
  c.first.correct ∧
  vectorQuadraticMidpointResidual lotkaVolterraField
    ![33681 / 64000, 30479 / 64000]
    ![44240700801 / 81920000000, 38089027199 / 81920000000] (1 / 10) = 0 ∧
  vectorQuadraticNextResidual lotkaVolterraField
    ![33681 / 64000, 30479 / 64000]
    ![44240700801 / 81920000000, 38089027199 / 81920000000]
    ![37256201209505809913601 / 67108864000000000000000,
      30524380051970030086399 / 67108864000000000000000] (1 / 10) = 0 ∧
  c.second.correct

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256
abbrev array? := @Fields.array?
abbrev rationals? := VectorQuadraticSource.rationals?
abbrev naturalLiteral? := VectorQuadraticSource.naturalLiteral?
abbrev rationalLiteral? := VectorQuadraticSource.rationalLiteral?
abbrev fixtureDigest := VectorQuadraticSource.fixtureDigest
abbrev decodeCompleteModel := VectorQuadraticSource.decodeCompleteModel
abbrev decodeDomain := VectorQuadraticSource.decodeDomain
abbrev decodeEvents := VectorQuadraticSource.decodeEvents
abbrev decodeGronwall := VectorQuadraticSource.decodeGronwall

/-- Decode the actual second midpoint and state from their original JSON text. -/
def decodeSecondStep (value : Value) : Option SecondClaim := do
  let fields ← object? ["stage_digest", "state_digest", "start", "end", "midpoint",
    "state", "defect_bound", "roundoff_bound"] value
  literal? fixtureDigest (← field? fields "stage_digest")
  literal? fixtureDigest (← field? fields "state_digest")
  rationalLiteral? (1 / 10) (← field? fields "start")
  rationalLiteral? (1 / 5) (← field? fields "end")
  rationalLiteral? 1 (← field? fields "defect_bound")
  rationalLiteral? 0 (← field? fields "roundoff_bound")
  match (← field? fields "midpoint"), (← field? fields "state") with
  | .array [midpoint0, midpoint1], .array [next0, next1] =>
    some ⟨← rational? midpoint0, ← rational? midpoint1,
      ← rational? next0, ← rational? next1,
      89325273147409913601 / 6710886400000000000000,
      89325273147409913601 / 6710886400000000000000,
      78865793128430086399 / 6710886400000000000000,
      78865793128430086399 / 6710886400000000000000,
      89325273147409913601 / 6710886400000000000000,
      lotkaVolterraTwoStepGrowth, lotkaVolterraTwoStepTrajectoryError⟩
  | _, _ => none

def decodeSteps (value : Value) : Option Claim := do
  match value with
  | .array [first, second] =>
    some ⟨← VectorQuadraticSource.decodeStep first, ← decodeSecondStep second⟩
  | _ => none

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
  rcases valid with ⟨hm0, hm1, hn0, hn1, hd00, hd01, hd10, hd11, hda, hgrowth, herror⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd00]
    convert lotka_volterra_two_00_defect using 1 <;> norm_num
  · rw [hd01]
    convert lotka_volterra_two_01_defect using 1 <;> norm_num
  · rw [hd10]
    convert lotka_volterra_two_10_defect using 1 <;> norm_num
  · rw [hd11]
    convert lotka_volterra_two_11_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_two_00_residual]
    calc
      |quadraticStageDefect (924092801 / 1129020801) (1247279 / 13408400) 0
          (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau| ≤
          lotkaVolterraTwo00Defect :=
        quadratic_stage_defect_le (924092801 / 1129020801) (1247279 / 13408400) 0
          (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau htau0 htau1
      _ = (c.defect00 : ℝ) := by
        rw [hd00]
        convert lotka_volterra_two_00_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_two_01_residual]
    calc
      |quadraticStageDefect
          (226050343150256637867 / 338073037775536637867)
          (3352301181176730910479 / 19272000015707085440000) 0
          (44240700801 / 81920000000)
          (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau| ≤
          lotkaVolterraTwo01Defect :=
        quadratic_stage_defect_le
          (226050343150256637867 / 338073037775536637867)
          (3352301181176730910479 / 19272000015707085440000) 0
          (44240700801 / 81920000000)
          (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau htau0 htau1
      _ = (c.defect01 : ℝ) := by
        rw [hd01]
        convert lotka_volterra_two_01_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_two_10_residual]
    calc
      |quadraticStageDefect (-924092801 / 1129020801)
          (779235836801 / 451608320400) (-27853728993679 / 68651008000000)
          (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau| ≤
          lotkaVolterraTwo10Defect :=
        quadratic_stage_defect_le (-924092801 / 1129020801)
          (779235836801 / 451608320400) (-27853728993679 / 68651008000000)
          (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau htau0 htau1
      _ = (c.defect10 : ℝ) := by
        rw [hd10]
        convert lotka_volterra_two_10_defect using 1 <;> norm_num
  · intro tau htau0 htau1
    rw [lotka_volterra_two_11_residual]
    calc
      |quadraticStageDefect
          (-226050343150256637867 / 338073037775536637867)
          (323402678431436538537812267 / 216366744176343448234880000)
          (-16251787329831981907128274110941992079 /
            50520391721175182055833600000000000000)
          (44240700801 / 81920000000)
          (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau| ≤
          lotkaVolterraTwo11Defect :=
        quadratic_stage_defect_le
          (-226050343150256637867 / 338073037775536637867)
          (323402678431436538537812267 / 216366744176343448234880000)
          (-16251787329831981907128274110941992079 /
            50520391721175182055833600000000000000)
          (44240700801 / 81920000000)
          (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau htau0 htau1
      _ = (c.defect11 : ℝ) := by
        rw [hd11]
        convert lotka_volterra_two_11_defect using 1 <;> norm_num
  · rw [hda]
    convert lotka_volterra_two_actual_defect using 1 <;> norm_num
  · rw [hgrowth]
    exact lotka_volterra_two_step_growth_cast
  · rw [hgrowth]
    exact_mod_cast lotka_volterra_two_step_growth_le_four
  · rw [herror]
    exact lotka_volterra_two_step_trajectory_error_cast
  · rw [herror]
    exact_mod_cast lotka_volterra_two_step_trajectory_error_le_one

theorem valid_correct {c : Claim} (valid : Valid c) : c.correct := by
  rcases valid with ⟨first, second⟩
  exact ⟨VectorQuadraticSource.valid_correct first,
    vector_quadratic_lotka_volterra_second_residuals.1,
    vector_quadratic_lotka_volterra_second_residuals.2,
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

#print axioms decodeBytes_sound
#print axioms second_valid_correct
#print axioms valid_correct
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_correct
#print axioms OriginalCertificate.sound

end SciCert.Dynamics.VectorQuadraticTwoStepSource
