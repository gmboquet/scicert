import SciCert.UQ.CoupledThresholdRoster
import SciCert.UQ.CoupledReadingDecision

/-! Both arms classify the same original physical guard. The registered
category selects the physical witnesses and the utility schedule. -/
namespace SciCert.UQ.CoupledThresholdDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)
open CoupledThresholdOriginals (Guard)
open CoupledThresholdRoster (Report)

abbrev Materials := List (String × Value)
abbrev Chart := String × ℚ × ℚ

private def name? (v : Value) : Option String := do
  let s ← AffineMeasurementOriginals.label? v
  let whitespace (c : Char) := [9,10,11,12,13,28,29,30,31,32,133,160,5760,8192,8193,8194,
    8195,8196,8197,8198,8199,8200,8201,8202,8232,8233,8239,8287,12288].contains c.toNat
  guard (!(s.toList.head?.any whitespace) && !(s.toList.getLast?.any whitespace))
  return s

private def coordinate? (v : Value) : Option (String × String × Measures.Unit) := do
  let c ← object? ["canonical_meaning","display_unit","chart"] v
  return (← AffineMeasurementOriginals.label? (← field? c "canonical_meaning"),
    ← AffineMeasurementOriginals.label? (← field? c "display_unit"),← MeasureSource.unit? 256 (← field? c "chart"))

structure Task where
  id : String
  names : List String
  steps : Nat
  window : Window
  guardRecord : Guard
  level : ℚ
  reward : ℚ

def register (task request : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) : Option Task := do
  let t ← object? ["format","task_id","kind","reference_digest","target_id","target_coordinate",
    "prior_worlds","steps","window","guard","rewards"] task
  literal? "scicert-identification-decision-task/10" (← field? t "format")
  literal? "classify-threshold-passage" (← field? t "kind")
  let id ← name? (← field? t "task_id")
  guard (Measures.digestSyntax wrapperPin && Measures.digestSyntax physicalPin)
  literal? wrapperPin (← field? t "reference_digest")
  literal? target (← field? t "target_id")
  let .object wrapper ← docs.lookup wrapperPin | none
  literal? physicalPin (← field? wrapper "physical_model")
  let .object model ← docs.lookup physicalPin | none
  literal? target (← field? model "target_id")
  let original ← coordinate? (← field? model "target_coordinate")
  let submitted ← coordinate? (← field? t "target_coordinate")
  let _ ← name? (.string target)
  let names ← array? name? (← field? t "prior_worlds")
  let _ ← AffineMeasurementOriginals.inventory (← field? model "worlds") names 2
  let r := Value.object [("format",.string "scicert-coupled-threshold-passage-request/1"),
    ("model_digest",.string wrapperPin),("target_id",.string target),("steps",← field? t "steps"),
    ("window",← field? t "window"),("guard",← field? t "guard")]
  let adopted ← CoupledThresholdOriginals.readWindow r wrapperPin target
  let actual ← CoupledThresholdOriginals.readWindow request wrapperPin target
  let guarded ← CoupledThresholdOriginals.readGuard r chart
  let actualGuard ← CoupledThresholdOriginals.readGuard request chart
  let rewards ← object? ["classify"] (← field? t "rewards")
  let reward ← rational? 128 (← field? rewards "classify")
  guard (original = submitted ∧ chart = (original.2.1,original.2.2.scale,original.2.2.offset) ∧
    adopted = actual ∧ guarded = actualGuard ∧ 0 ≤ reward)
  return ⟨id,names,adopted.1,adopted.2,guarded.1,guarded.2,reward⟩

inductive Verdict where
  | enclosed | absent | mixed | excluded | unresolved
  deriving DecidableEq

def Verdict.label : Verdict → String
  | .enclosed => "attainment-enclosed"
  | .absent => "no-attainment"
  | .mixed => "mixed-attainment"
  | .excluded => "excluded"
  | .unresolved => "unresolved"

def Meaning {n} (sources : List (Option (World n))) (win : Window) (above : Bool) (level : ℚ) (r : Report) :
    Verdict → Prop
  | .enclosed =>
    (∃ w : World n, some w ∈ sources ∧ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y ∧
      ∃ t, CoupledFirstHit.FirstHit w win above level Y t) ∧
    ∃ band, r.interval = some band ∧ ∀ w : World n, some w ∈ sources → ∀ z Y, CoupledFirstHit.OriginalPaths w true z Y →
      ∃ t, CoupledFirstHit.FirstHit w win above level Y t ∧ (band.1:ℝ) ≤ t ∧ t ≤ (band.2:ℝ)
  | .absent =>
    (∃ w : World n, some w ∈ sources ∧ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y) ∧
    ∀ w : World n, some w ∈ sources → ∀ z Y, CoupledFirstHit.OriginalPaths w true z Y →
      ∀ t, ¬ CoupledFirstHit.Hit w win above level Y t
  | .mixed =>
    (∃ w : World n, some w ∈ sources ∧ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y ∧
      ∃ t, CoupledFirstHit.FirstHit w win above level Y t) ∧
    (∃ w : World n, some w ∈ sources ∧ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y ∧
      ∀ t, ¬ CoupledFirstHit.Hit w win above level Y t)
  | .excluded => ∀ w : World n, some w ∈ sources → ¬∃ z Y, CoupledFirstHit.OriginalPaths w true z Y
  | .unresolved => True

private def answer? (v : Value) : Option (Option String) := do
  let _ ← CoupledReadingDecision.action? v
  let .object f := v | none
  let .string mode ← field? f "action" | none
  if mode = "classify" then
    let .string label ← field? f "status" | none
    return some label
  return none

structure Grade where
  criterion : Bool
  utility : Option ℚ
  deriving DecidableEq

structure Arm where
  answer : Option String
  grade : Grade

private def arm? (v : Value) : Option Arm := do
  let f ← object? ["answer","criterion_satisfied","task_utility"] v
  let answer ← answer? (← field? f "answer")
  let .bool criterion ← field? f "criterion_satisfied" | none
  match ← field? f "task_utility" with
  | .null => return ⟨answer,⟨criterion,none⟩⟩
  | u => return ⟨answer,⟨criterion,some (← rational? 128 u)⟩⟩

def arms? (packet : Value) : Option (Arm × Arm) := do
  let f ← object? ["baseline","candidate"] packet
  return (← arm? (← field? f "baseline"),← arm? (← field? f "candidate"))

/-- A decided class uses the signed raw reward. Absence of a scientific
verdict requires an explicitly unscored arm. -/
def scoreLabel (reward : ℚ) (expected answer : Option String) : Grade :=
  match expected with
  | none => ⟨false,none⟩
  | some label =>
    let correct := decide (answer = some label)
    ⟨correct,some (if correct then reward else 0)⟩

def AgreesLabel (reward : ℚ) (expected : Option String) (arm : Arm) : Prop :=
  match expected with
  | none => arm.grade = ⟨false,none⟩
  | some label => (arm.grade.criterion = true ↔ arm.answer = some label) ∧
      arm.grade.utility = some (if arm.grade.criterion then reward else 0)

theorem scoreLabel_sound {reward : ℚ} {expected : Option String} {arm : Arm}
    (ok : scoreLabel reward expected arm.answer = arm.grade) : AgreesLabel reward expected arm := by
  cases expected <;> simp [AgreesLabel,← ok,scoreLabel]

private def expectedLabel (v : Verdict) : Option String :=
  if v = .unresolved then none else some v.label

def score (reward : ℚ) (v : Verdict) (answer : Option String) : Grade := scoreLabel reward (expectedLabel v) answer

def Agrees (reward : ℚ) (v : Verdict) (arm : Arm) : Prop := AgreesLabel reward (expectedLabel v) arm

theorem score_sound {reward : ℚ} {v : Verdict} {arm : Arm} (ok : score reward v arm.answer = arm.grade) :
    Agrees reward v arm := scoreLabel_sound ok

def checked (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (steps : Nat) (win : Window) (g : Guard) (level : ℚ) (names : List String)
    (r : Report) (v : Verdict) : Bool :=
  match register task request docs wrapperPin physicalPin target chart, arms? packet with
  | some t,some (base,candidate) => decide (t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧
      t.level = level ∧ t.names = names ∧ r.status = v.label ∧
      score t.reward v base.answer = base.grade ∧ score t.reward v candidate.answer = candidate.grade)
  | _,_ => false

structure Sound {n} (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (steps : Nat) (win : Window) (g : Guard) (level : ℚ) (names : List String)
    (r : Report) (v : Verdict) (sources : List (Option (World n))) : Prop where
  physical : Meaning sources win g.above level r v
  scores : ∃ t base candidate, register task request docs wrapperPin physicalPin target chart = some t ∧
    arms? packet = some (base,candidate) ∧ t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧
    t.level = level ∧ t.names = names ∧ r.status = v.label ∧
    Agrees t.reward v base ∧ Agrees t.reward v candidate

theorem certify {n : Nat} {task request packet : Value} {docs : Materials} {wrapperPin physicalPin target : String}
    {chart : Chart} {steps : Nat} {win : Window} {g : Guard} {level : ℚ} {names : List String}
    {r : Report} {v : Verdict} {sources : List (Option (World n))} (physical : Meaning sources win g.above level r v)
    (ok : checked task request packet docs wrapperPin physicalPin target chart steps win g level names r v = true) :
    Sound task request packet docs wrapperPin physicalPin target chart steps win g level names r v sources := by
  cases reg : register task request docs wrapperPin physicalPin target chart with
  | none => simp [checked,reg] at ok
  | some t =>
    cases arms : arms? packet with
    | none => simp [checked,reg,arms] at ok
    | some pair =>
      obtain ⟨base,candidate⟩ := pair
      have facts : t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧ t.level = level ∧
          t.names = names ∧ r.status = v.label ∧ score t.reward v base.answer = base.grade ∧
          score t.reward v candidate.answer = candidate.grade := by
        simpa only [checked,reg,arms,decide_eq_true_eq] using ok
      obtain ⟨stepsEq,winEq,guardEq,levelEq,namesEq,verdictEq,one,two⟩ := facts
      exact ⟨physical,t,base,candidate,reg,arms,stepsEq,winEq,guardEq,levelEq,namesEq,verdictEq,score_sound one,score_sound two⟩

#print axioms score_sound
#print axioms certify
end SciCert.UQ.CoupledThresholdDecision
