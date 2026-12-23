import SciCert.UQ.CoupledGuardedDecision
import SciCert.UQ.CoupledGuardedObservationOriginals

/-! Classify acquisition dates or terminal states of a jointly conditioned history. -/
namespace SciCert.UQ.CoupledGuardedEpochDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineProjection (Interval covers)
open DissipativeWindowOriginals (Window)
open CoupledThresholdOriginals (Guard)
open CoupledThresholdDecision (Materials Chart Arm arms?)
open CoupledGuardedDecision (Verdict verdict Agrees score subset disjoint subset_sound disjoint_sound score_sound)

inductive Quantity where
  | acquisitionAge
  | terminalState
  | acquisitionState
  deriving DecidableEq

structure Task where
  base : CoupledGuardedDecision.Task
  quantity : Quantity

def register (task request : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) : Option Task := do
  let fs ← object? ["format","task_id","kind","reference_digest","target_id","target_coordinate","prior_worlds",
    "steps","window","guard","response","acceptable_regions","rewards","observations_digest","quantity","unit"] task
  literal? "scicert-identification-decision-task/12" (← field? fs "format")
  literal? "classify-guarded-epoch" (← field? fs "kind")
  let .object req := request | none
  let .string pin ← field? req "observations_digest" | none
  literal? pin (← field? fs "observations_digest")
  let choice ← field? fs "quantity"
  let quantity ← match choice with
    | .string "acquisition-age" => some Quantity.acquisitionAge
    | .string "terminal-state" => some Quantity.terminalState
    | .string "acquisition-state" => some Quantity.acquisitionState
    | _ => none
  let expectedFormat := match quantity with
    | .acquisitionState => "scicert-coupled-guarded-epoch-request/3"
    | _ => "scicert-coupled-guarded-epoch-request/2"
  literal? expectedFormat (← field? req "format")
  let expectedUnit := match quantity with
    | .acquisitionAge => "s"
    | _ => chart.1
  literal? expectedUnit (← field? fs "unit")
  let base := Value.object ([("format",.string "scicert-identification-decision-task/11"),
    ("kind",.string "classify-guarded-response")] ++
    fs.filter (fun f => !(["format","kind","observations_digest","quantity","unit"].contains f.1)))
  let guardedRequest ← CoupledGuardedObservationOriginals.epochGuardedRequest request
  let adopted ← CoupledGuardedDecision.register base guardedRequest docs wrapperPin physicalPin target chart
  return ⟨adopted,quantity⟩

structure Physical (actual : ℝ → Prop) (fit : String) (regions : Option (List Interval)) : Prop where
  enclosed : ∀ y, actual y → ∀ rs, regions = some rs → covers y rs
  inhabited : fit = "inhabited" → ∃ y, actual y
  empty : fit = "excluded" → ∀ y, ¬ actual y

def Meaning (actual : ℝ → Prop) (acceptable : List Interval) : Verdict → Prop
  | .within => (∃ y, actual y) ∧ ∀ y, actual y → covers y acceptable
  | .outside => (∃ y, actual y) ∧ ∀ y, actual y → ¬ covers y acceptable
  | .excluded => ∀ y, ¬ actual y
  | .unresolved => True

theorem verdict_sound {actual : ℝ → Prop} {fit : String} {regions : Option (List Interval)}
    (p : Physical actual fit regions) (acceptable : List Interval) : Meaning actual acceptable (verdict fit regions acceptable) := by
  by_cases empty : fit = "excluded"
  · simpa only [verdict,if_pos empty,Meaning] using p.empty empty
  by_cases occupied : fit = "inhabited"
  · unfold verdict
    rw [if_neg empty, if_pos occupied]
    cases hr : regions with
    | none => trivial
    | some rows =>
      cases rows with
      | nil => trivial
      | cons i rest =>
        by_cases all : subset (i::rest) acceptable = true
        · simp only [if_pos all,Meaning]
          exact ⟨p.inhabited occupied,fun y hy => subset_sound all (p.enclosed y hy _ hr)⟩
        · by_cases apart : disjoint (i::rest) acceptable = true
          · simp only [if_neg all,if_pos apart,Meaning]
            exact ⟨p.inhabited occupied,fun y hy => disjoint_sound apart (p.enclosed y hy _ hr)⟩
          · simp [all,apart,Meaning]
  · simp [verdict,empty,occupied,Meaning]

abbrev Matches (t : Task) (quantity : Quantity) (steps : Nat) (win : Window) (g : Guard)
    (level : ℚ) (names : List String) (law : CoupledGuardedResponse.Law) (acceptable : List Interval) : Prop :=
  t.quantity = quantity ∧ t.base.steps = steps ∧ t.base.window = win ∧ t.base.guardRecord = g ∧
    t.base.level = level ∧ t.base.names = names ∧ t.base.response = law ∧ t.base.acceptable = acceptable

def checked (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (quantity : Quantity) (steps : Nat) (win : Window) (g : Guard) (level : ℚ)
    (names : List String) (law : CoupledGuardedResponse.Law) (acceptable : List Interval)
    (fit : String) (regions : Option (List Interval)) (v : Verdict) : Bool :=
  match register task request docs wrapperPin physicalPin target chart, arms? packet with
  | some t, some (base,candidate) => decide (Matches t quantity steps win g level names law acceptable ∧
      verdict fit regions acceptable = v ∧ score t.base.reward v base.answer = base.grade ∧
      score t.base.reward v candidate.answer = candidate.grade)
  | _, _ => false

structure Sound (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (quantity : Quantity) (steps : Nat) (win : Window) (g : Guard) (level : ℚ)
    (names : List String) (law : CoupledGuardedResponse.Law) (acceptable : List Interval)
    (fit : String) (regions : Option (List Interval)) (v : Verdict) (actual : ℝ → Prop) : Prop where
  physical : Meaning actual acceptable v
  scores : ∃ t base candidate, register task request docs wrapperPin physicalPin target chart = some t ∧
    arms? packet = some (base,candidate) ∧ Matches t quantity steps win g level names law acceptable ∧
    verdict fit regions acceptable = v ∧ Agrees t.base.reward v base ∧ Agrees t.base.reward v candidate

theorem certify {task request packet : Value} {docs : Materials} {wrapperPin physicalPin target : String}
    {chart : Chart} {quantity : Quantity} {steps : Nat} {win : Window} {g : Guard} {level : ℚ} {names : List String}
    {law : CoupledGuardedResponse.Law} {acceptable : List Interval} {fit : String} {regions : Option (List Interval)}
    {v : Verdict} {actual : ℝ → Prop} (physical : Physical actual fit regions)
    (ok : checked task request packet docs wrapperPin physicalPin target chart quantity steps win g level names law
      acceptable fit regions v = true) :
    Sound task request packet docs wrapperPin physicalPin target chart quantity steps win g level names law acceptable
      fit regions v actual := by
  cases reg : register task request docs wrapperPin physicalPin target chart with
  | none => simp [checked,reg] at ok
  | some t =>
    cases arms : arms? packet with
    | none => simp [checked,reg,arms] at ok
    | some pair =>
      obtain ⟨base,candidate⟩ := pair
      have facts : Matches t quantity steps win g level names law acceptable ∧ verdict fit regions acceptable = v ∧
          score t.base.reward v base.answer = base.grade ∧ score t.base.reward v candidate.answer = candidate.grade := by
        simpa only [checked,reg,arms,decide_eq_true_eq] using ok
      obtain ⟨agreed,res,one,two⟩ := facts
      exact ⟨res ▸ verdict_sound physical acceptable,t,base,candidate,reg,arms,agreed,res,score_sound one,score_sound two⟩

#print axioms verdict_sound
#print axioms certify
end SciCert.UQ.CoupledGuardedEpochDecision
