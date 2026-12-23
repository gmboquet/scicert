import SciCert.UQ.CalibrationChronologyAttainment
import SciCert.UQ.CalibrationChronologyOriginals
import SciCert.UQ.CalibrationProbabilityDecision

/-! Bind both checkpoint grades to one adopted calibration, world and chronology
question. The range and family proofs refer to the same underlying masses. -/
namespace SciCert.UQ.CalibrationChronologyDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open CalibrationChronologyMixture (Roster Row Prior Masses Query)
open CalibrationChronologyFamily (Mix generators hasPositive familyStatus mixedMass)
open CalibrationChronologyAttainment (Report Attainable)
open CalibrationChronologyOriginals (orderedValue)
open CalibrationProbabilityDecision (Verdict arms? score Agrees score_sound embeddedRequest text? sameValue
  inside outside inside_sound outside_sound)

/-- Object order is immaterial. Array order and all original values are retained. -/
def SameQuestion (task request : Value) : Prop :=
  ∃ embedded, embeddedRequest task = some embedded ∧ orderedValue 12 embedded = orderedValue 12 request

structure Task (task request : Value) where
  id : String
  point : ℚ
  reward : ℚ
  original : SameQuestion task request

def register (task request : Value) (protocol target : String) : Option (Task task request) := do
  let t ← object? ["format","task_id","kind","reference_digest","target_id","posterior_request","probability","rewards"] task
  literal? "scicert-identification-decision-task/8" (← field? t "format")
  literal? "classify-attainable-probability" (← field? t "kind")
  let id ← text? (← field? t "task_id")
  literal? protocol (← field? t "reference_digest")
  literal? target (← field? t "target_id")
  let .object r := request | none
  let .string format ← field? r "format" | none
  guard (format = "scicert-coupled-calibration-mixture-posterior-request/4" ∨
    format = "scicert-coupled-calibration-mixture-posterior-request/5")
  literal? protocol (← field? r "protocol_digest")
  literal? target (← field? r "target_id")
  guard (Measures.digestSyntax protocol)
  let point ← rational? 256 (← field? t "probability")
  let u ← object? ["classify"] (← field? t "rewards")
  let reward ← rational? 128 (← field? u "classify")
  guard (0 ≤ point ∧ point ≤ 1 ∧ 0 ≤ reward)
  match h : embeddedRequest task with
  | none => none
  | some v =>
    let eq ← CalibrationProbabilityDecision.sameValue 13 (orderedValue 12 v) (orderedValue 12 (.object r))
    return ⟨id,point,reward,v,h,eq.down⟩

def verdict (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (report : Report) (x : ℚ) : Verdict :=
  let gs := generators roster rows priors
  if familyStatus gs = "zero-evidence" then .undefined
  else if hasPositive gs then
    if outside report.outer x then .excluded else if inside report.inner x then .attainable else .unresolved
  else .unresolved

noncomputable def Meaning (roster : Roster) (rows : List Row) (priors : List (String × Prior)) (m : Masses)
    (query : Query) (r : Report) (x : ℚ) : Verdict → Prop
  | .attainable => Attainable rows priors m query (x : ℝ)
  | .excluded => (∃ p : Mix priors, 0 < mixedMass rows p m .evidence) ∧ ¬ Attainable rows priors m query (x : ℝ)
  | .undefined => ∀ p : Mix priors, mixedMass rows p m .evidence = 0
  | .unresolved =>
    let gs := generators roster rows priors
    familyStatus gs ≠ "zero-evidence" ∧ (hasPositive gs = false ∨ (outside r.outer x = false ∧ inside r.inner x = false))

theorem verdict_sound {roster rows priors m query report}
    (family : CalibrationChronologyFamily.Sound roster rows priors m)
    (range : CalibrationChronologyAttainment.Sound rows priors m query report) (x : ℚ) :
    Meaning roster rows priors m query report x (verdict roster rows priors report x) := by
  let gs := generators roster rows priors
  change Meaning roster rows priors m query report x
    (if familyStatus gs = "zero-evidence" then .undefined else if hasPositive gs then
      (if outside report.outer x then .excluded else if inside report.inner x then .attainable else .unresolved)
     else .unresolved)
  by_cases zero : familyStatus gs = "zero-evidence"
  · rw [if_pos zero]
    exact family.allZero zero
  · rw [if_neg zero]
    cases positive : hasPositive gs with
    | false => exact ⟨zero,Or.inl positive⟩
    | true =>
      cases miss : outside report.outer x with
      | true => exact ⟨family.existence positive,fun actual => outside_sound miss (range.outer x actual)⟩
      | false =>
        cases hit : inside report.inner x with
        | true => exact range.inner x (inside_sound hit)
        | false => exact ⟨zero,Or.inr ⟨miss,hit⟩⟩

def checked (task request packet : Value) (protocol target : String) (roster : Roster)
    (rows : List Row) (priors : List (String × Prior)) (report : Report) (status : Verdict) : Bool :=
  match register task request protocol target, arms? packet with
  | some t, some (base,candidate) =>
    decide (verdict roster rows priors report t.point = status ∧
      score t.reward status base.answer = base.grade ∧ score t.reward status candidate.answer = candidate.grade)
  | _,_ => false

structure Sound (task request packet : Value) (protocol target : String) (roster : Roster)
    (rows : List Row) (priors : List (String × Prior)) (m : Masses) (query : Query) (report : Report) (status : Verdict) : Prop where
  family : CalibrationChronologyFamily.Sound roster rows priors m
  range : CalibrationChronologyAttainment.Sound rows priors m query report
  graded : ∃ t base candidate, register task request protocol target = some t ∧
    arms? packet = some (base,candidate) ∧ SameQuestion task request ∧
    verdict roster rows priors report t.point = status ∧ Meaning roster rows priors m query report t.point status ∧
    Agrees t.reward status base ∧ Agrees t.reward status candidate

theorem certify {task request packet protocol target roster rows priors m query report status}
    (family : CalibrationChronologyFamily.Sound roster rows priors m)
    (range : CalibrationChronologyAttainment.Sound rows priors m query report)
    (ok : checked task request packet protocol target roster rows priors report status = true) :
    Sound task request packet protocol target roster rows priors m query report status := by
  cases taskOK : register task request protocol target with
  | none => simp [checked,taskOK] at ok
  | some t =>
    cases packetOK : arms? packet with
    | none => simp [checked,packetOK] at ok
    | some pair =>
      obtain ⟨base,candidate⟩ := pair
      have agreed : verdict roster rows priors report t.point = status ∧
          score t.reward status base.answer = base.grade ∧ score t.reward status candidate.answer = candidate.grade := by
        simpa only [checked,taskOK,packetOK,decide_eq_true_eq] using ok
      obtain ⟨classification,one,two⟩ := agreed
      exact ⟨family,range,t,base,candidate,taskOK,packetOK,t.original,classification,
        classification ▸ verdict_sound family range t.point,score_sound _ _ _ one,score_sound _ _ _ two⟩

#print axioms verdict_sound
#print axioms certify
end SciCert.UQ.CalibrationChronologyDecision
