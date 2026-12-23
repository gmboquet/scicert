import SciCert.Statistics.AdaptiveComposition
import SciCert.Statistics.UniformUnit
import SciCert.Wire.Fields

/-! Original-byte decoding for the bounded canonical continuous adaptive
composition profile. Every source and request field is checked. The mathematical
consumer is owned here rather than imported from the research-only fixture. -/
namespace SciCert.Statistics.AdaptiveCompositionSource
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory
open SciCert.Wire
open SciCert.Statistics
open SciCert.Statistics.JointCalibration
open SciCert.Statistics.AdaptiveComposition

/-- The normalized unit-Lebesgue law shared by every channel. -/
noncomputable def law : Law I := ⟨UniformUnit.law, inferInstance⟩

/-- A total measurable execution on the continuous world. -/
def unitProcedure : Procedure I I where
  execute u := u
  measurable_execute := measurable_id

/-- Two distinct calibration events, each with failure mass 1/8. -/
def calibrationGood (which : Bool) : Set I :=
  if which then {u | (u : ℝ) ≤ 7 / 8} else {u | 1 / 8 < (u : ℝ)}

noncomputable def calibration (which : Bool) : Event I :=
  unitProcedure.event (calibrationGood which) (by
    cases which
    · exact measurableSet_lt measurable_const measurable_subtype_coe
    · exact measurableSet_le measurable_subtype_coe measurable_const)

noncomputable def prediction : Event I :=
  unitProcedure.event {u | 1 / 4 < (u : ℝ)}
    (measurableSet_lt measurable_const measurable_subtype_coe)

/-- Early worlds choose the first calibration procedure; later worlds choose
the second, using the same continuous world as every other channel. -/
noncomputable def selector (u : I) : Bool := if (u : ℝ) ≤ 1 / 2 then true else false

theorem selector_fibers (which : Bool) : MeasurableSet {u | selector u = which} := by
  cases which
  · have equality : {u | selector u = false} = {u : I | 1 / 2 < (u : ℝ)} := by
      ext u
      simp [selector]
    rw [equality]
    exact measurableSet_lt measurable_const measurable_subtype_coe
  · have equality : {u | selector u = true} = {u : I | (u : ℝ) ≤ 1 / 2} := by
      ext u
      simp [selector]
    rw [equality]
    exact measurableSet_le measurable_subtype_coe measurable_const

noncomputable def calibrationRisk : Bool → ℝ := fun _ => 1 / 8

theorem calibration_false_bad_mass : UniformUnit.law.real (calibration false).bad = 1 / 8 := by
  change UniformUnit.law.real {u : I | ¬ 1 / 8 < (u : ℝ)} = 1 / 8
  simpa only [not_lt] using UniformUnit.threshold_mass (1 / 8) (by norm_num) (by norm_num)

theorem calibration_true_bad_mass : UniformUnit.law.real (calibration true).bad = 1 / 8 := by
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law)
    (measurableSet_le measurable_subtype_coe (measurable_const : Measurable (fun _ : I => (7 / 8 : ℝ))))
  have threshold := UniformUnit.threshold_mass (7 / 8) (by norm_num) (by norm_num)
  change UniformUnit.law.real {u : I | ¬ (u : ℝ) ≤ 7 / 8} = 1 / 8
  change UniformUnit.law.real {u : I | (u : ℝ) ≤ 7 / 8} +
    UniformUnit.law.real {u : I | ¬ (u : ℝ) ≤ 7 / 8} = UniformUnit.law.real Set.univ at partition
  rw [threshold, measureReal_univ_eq_one] at partition
  linarith

theorem calibration_budget (which : Bool) :
    Risk.Bound law.measure (calibration which).bad (calibrationRisk which) := by
  cases which
  · exact ⟨le_of_eq calibration_false_bad_mass⟩
  · exact ⟨le_of_eq calibration_true_bad_mass⟩

theorem prediction_bad_mass : UniformUnit.law.real prediction.bad = 1 / 4 := by
  change UniformUnit.law.real {u : I | ¬ 1 / 4 < (u : ℝ)} = 1 / 4
  simpa only [not_lt] using UniformUnit.threshold_mass (1 / 4) (by norm_num) (by norm_num)

/-- Early worlds stop at time zero and later worlds at time one. -/
noncomputable def stopping (u : I) : ℕ := if (u : ℝ) ≤ 1 / 2 then 0 else 1

theorem stopping_fibers (n : ℕ) : MeasurableSet {u | stopping u = n} := by
  by_cases zero : n = 0
  · subst n
    have equality : {u | stopping u = 0} = {u : I | (u : ℝ) ≤ 1 / 2} := by
      ext u
      simp [stopping]
    rw [equality]
    exact measurableSet_le measurable_subtype_coe measurable_const
  by_cases one : n = 1
  · subst n
    have equality : {u | stopping u = 1} = {u : I | 1 / 2 < (u : ℝ)} := by
      ext u
      simp [stopping]
    rw [equality]
    exact measurableSet_lt measurable_const measurable_subtype_coe
  have empty : {u | stopping u = n} = ∅ := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    unfold stopping
    split_ifs <;> omega
  rw [empty]
  exact MeasurableSet.empty

/-- The time-indexed calibration events are constant in this bounded fixture.
The stopping rule itself is non-constant. -/
noncomputable def calibrationSequence (which : Bool) (_ : ℕ) : Event I := calibration which

theorem calibration_time_uniform (which : Bool) :
    Risk.Bound law.measure {ω | ∃ n, ω ∈ (calibrationSequence which n).bad} (1 / 8 : ℝ) := by
  simpa [calibrationSequence, calibrationRisk, Event.bad] using calibration_budget which

/-- Failed executions remain in the probability space through this explicit
bad event of mass 1/16; there is no conditioning on success. -/
noncomputable def execution : Event I :=
  unitProcedure.event {u | 1 / 16 < (u : ℝ)}
    (measurableSet_lt measurable_const measurable_subtype_coe)

theorem execution_bad_mass : UniformUnit.law.real execution.bad = 1 / 16 := by
  change UniformUnit.law.real {u : I | ¬ 1 / 16 < (u : ℝ)} = 1 / 16
  simpa only [not_lt] using UniformUnit.threshold_mass (1 / 16) (by norm_num) (by norm_num)

/-- The conjunction retaining stopped/selected calibration, prediction and
execution success on one common law. -/
noncomputable def canonicalEvent : Set I :=
  selectedGood
    (fun which => stop (calibrationSequence which) stopping stopping_fibers)
    selector ∩ (prediction.good ∩ execution.good)

theorem canonical_coverage : 7 / 16 ≤ law.measure.real canonicalEvent := by
  have bound := stopped_selected_failure_coverage law calibrationSequence
    (fun _ => stopping) (fun _ => stopping_fibers) selector selector_fibers
    (fun _ => (1 / 8 : ℝ)) calibration_time_uniform prediction execution (1 / 4) (1 / 16)
    ⟨le_of_eq prediction_bad_mass⟩ ⟨le_of_eq execution_bad_mass⟩
  norm_num at bound
  exact bound

/-- Only the five numerical components escape the bounded decoder. All other
source fields must match literal identities or reviewed witness digests. -/
structure Claim where
  calibrationLower : ℚ
  calibrationUpper : ℚ
  predictionRisk : ℚ
  executionRisk : ℚ
  claimedLower : ℚ
  deriving DecidableEq

def Valid (c : Claim) : Prop :=
  c.calibrationLower = 1 / 8 ∧ c.calibrationUpper = 1 / 8 ∧
  c.predictionRisk = 1 / 4 ∧ c.executionRisk = 1 / 16 ∧ c.claimedLower = 7 / 16

instance (c : Claim) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

def Claim.coverage (c : Claim) : Prop := (c.claimedLower : ℝ) ≤ law.measure.real canonicalEvent

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev rational? := Fields.rational? 256

def adaptiveDigest : String :=
  "sha256:fca5d4fb7a52f4427ec4a03f8d2a54eff2b72318c182a1098c105edce81320d4"

def generalDigest : String :=
  "sha256:f328dafaab42bf2b3b0b4f6803c972030aeaf26953ad8d8159850d7d77963e9f"

def lawIdentity : String := "normalized-unit-lebesgue/v1"

def decodeLaw (value : Value) : Option Unit := do
  let fields ← object? ["identity", "measurable_space", "probability_witness", "study_sampling"] value
  literal? lawIdentity (← field? fields "identity")
  literal? "unit-interval-borel/v1" (← field? fields "measurable_space")
  literal? generalDigest (← field? fields "probability_witness")
  literal? "hypothetical" (← field? fields "study_sampling")

def decodeCalibration (identity : String) (value : Value) : Option Unit := do
  let fields ← object? ["identity", "law", "time_uniform_event", "time_uniform_risk",
    "time_uniform_witness", "stopping_time", "stopping_measurable_witness"] value
  literal? identity (← field? fields "identity")
  literal? lawIdentity (← field? fields "law")
  literal? (identity ++ "/some-time-bad") (← field? fields "time_uniform_event")
  let risk ← rational? (← field? fields "time_uniform_risk")
  if risk = 1 / 8 then
    literal? adaptiveDigest (← field? fields "time_uniform_witness")
    literal? "early-zero-late-one/v1" (← field? fields "stopping_time")
    literal? adaptiveDigest (← field? fields "stopping_measurable_witness")
  else none

def decodeFamily (value : Value) : Option Unit := do
  match value with
  | .array [lower, upper] =>
    decodeCalibration "calibration-lower/v1" lower
    decodeCalibration "calibration-upper/v1" upper
  | _ => none

def decodeSelector (value : Value) : Option Unit := do
  let fields ← object? ["identity", "law", "family", "fiber_measurable_witnesses"] value
  literal? "early-world-selector/v1" (← field? fields "identity")
  literal? lawIdentity (← field? fields "law")
  match (← field? fields "family") with
  | .array [.string "calibration-lower/v1", .string "calibration-upper/v1"] =>
    let fibers ← object? ["calibration-lower/v1", "calibration-upper/v1"]
      (← field? fields "fiber_measurable_witnesses")
    literal? generalDigest (← field? fibers "calibration-lower/v1")
    literal? generalDigest (← field? fibers "calibration-upper/v1")
  | _ => none

def decodeMarginal (identity : String) (risk : ℚ) (digest : String) (value : Value) : Option ℚ := do
  let fields ← object? ["identity", "law", "measurable_event_witness", "bad_risk",
    "bad_risk_witness"] value
  literal? identity (← field? fields "identity")
  literal? lawIdentity (← field? fields "law")
  literal? digest (← field? fields "measurable_event_witness")
  let actual ← rational? (← field? fields "bad_risk")
  if actual = risk then
    literal? digest (← field? fields "bad_risk_witness")
    some actual
  else none

/-- Decode the complete separate request or embedded claim. -/
def decodeClaim (value : Value) : Option Claim := do
  let fields ← object? ["format", "law", "calibration_family", "selector", "prediction",
    "execution", "independence", "failure_semantics", "claimed_lower_bound"] value
  literal? "scicert-adaptive-composition-claim/0.1" (← field? fields "format")
  decodeLaw (← field? fields "law")
  decodeFamily (← field? fields "calibration_family")
  decodeSelector (← field? fields "selector")
  let predictionRisk ← decodeMarginal "prediction/v1" (1 / 4) generalDigest
    (← field? fields "prediction")
  let executionRisk ← decodeMarginal "execution-success/v1" (1 / 16) adaptiveDigest
    (← field? fields "execution")
  literal? "not-assumed" (← field? fields "independence")
  literal? "explicit-good-event-no-success-conditioning/v1" (← field? fields "failure_semantics")
  let claimedLower ← rational? (← field? fields "claimed_lower_bound")
  some ⟨1 / 8, 1 / 8, predictionRisk, executionRisk, claimedLower⟩

/-- Decode the source envelope and its complete embedded claim. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "native", "claim"] value
  literal? "scicert-adaptive-composition/0.1" (← field? fields "format")
  let native ← object? ["source_sha256", "theorem"] (← field? fields "native")
  literal? adaptiveDigest (← field? native "source_sha256")
  literal? "SciCert.Statistics.AdaptiveComposition.stopped_selected_failure_coverage"
    (← field? native "theorem")
  decodeClaim (← field? fields "claim")

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed semantics expose the strict grammar, resource limits, complete
source/request decoding, exact correspondence and bounded native validity. -/
def Meaning (packet request : List UInt8) (limits : Limits) (requested : Claim) : Prop :=
  ∃ source goal parameters,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket source = some parameters ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim goal = some requested ∧ parameters = requested ∧ Valid parameters

structure OriginalCertificate (packet request : List UInt8) (limits : Limits)
    (requested : Claim) where
  parameters : Claim
  packet_decoded : decodeBytes decodePacket packet limits = some parameters
  request_decoded : decodeBytes decodeClaim request limits = some requested
  exact_claim : parameters = requested
  valid : Valid parameters

theorem OriginalCertificate.source_meaning {packet request limits requested}
    (certificate : OriginalCertificate packet request limits requested) :
    Meaning packet request limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal, goalGrammar, goalResources, goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source, goal, certificate.parameters, grammar, resources, decoded,
    goalGrammar, goalResources, goalDecoded, certificate.exact_claim, certificate.valid⟩

theorem meaning_coverage {packet request limits requested}
    (meaning : Meaning packet request limits requested) : requested.coverage := by
  obtain ⟨_, _, parameters, _, _, _, _, _, _, exactClaim, valid⟩ := meaning
  obtain ⟨_, _, _, _, lower⟩ := valid
  rw [← exactClaim]
  change (parameters.claimedLower : ℝ) ≤ law.measure.real canonicalEvent
  rw [lower]
  convert canonical_coverage using 1
  norm_num

theorem OriginalCertificate.sound {packet request limits requested}
    (certificate : OriginalCertificate packet request limits requested) :
    Meaning packet request limits requested ∧ requested.coverage :=
  ⟨certificate.source_meaning, meaning_coverage certificate.source_meaning⟩

#print axioms selector_fibers
#print axioms calibration_false_bad_mass
#print axioms calibration_true_bad_mass
#print axioms calibration_budget
#print axioms prediction_bad_mass
#print axioms stopping_fibers
#print axioms calibration_time_uniform
#print axioms execution_bad_mass
#print axioms canonical_coverage
#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_coverage
#print axioms OriginalCertificate.sound
end SciCert.Statistics.AdaptiveCompositionSource
