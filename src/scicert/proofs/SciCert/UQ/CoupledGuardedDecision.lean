import SciCert.UQ.CoupledGuardedOriginals
import SciCert.UQ.CoupledThresholdDecision

/-! Paired classification of terminal responses using disconnected, closed
acceptable regions in the original physical state's display unit. -/
namespace SciCert.UQ.CoupledGuardedDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineProjection (Interval covers)
open DissipativeWindowOriginals (Window)
open CoupledThresholdOriginals (Guard)
open CoupledHistoryOriginals (World)
open CoupledGuardedResponse (Law Terminal)
open CoupledThresholdDecision (Materials Chart Grade Arm arms? scoreLabel AgreesLabel)

private def region? (v : Value) : Option Interval := do
  let .array [lo,hi] := v | none
  let l ← rational? 256 lo
  let h ← rational? 256 hi
  guard (l ≤ h)
  return (l,h)

def readRegions (v : Value) : Option (List Interval) := do
  let rs ← array? region? v
  guard (0 < rs.length ∧ rs.length ≤ 64 ∧ rs.Pairwise (fun a b => a.2 < b.1))
  return rs

structure Task extends CoupledThresholdDecision.Task where
  response : Law
  acceptable : List Interval

def register (task request : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) : Option Task := do
  let fs ← object? ["format","task_id","kind","reference_digest","target_id","target_coordinate","prior_worlds",
    "steps","window","guard","response","acceptable_regions","rewards"] task
  literal? "scicert-identification-decision-task/11" (← field? fs "format")
  literal? "classify-guarded-response" (← field? fs "kind")
  let base := Value.object ([("format",.string "scicert-identification-decision-task/10"),
    ("kind",.string "classify-threshold-passage")] ++
    fs.filter (fun f => !(["format","kind","response","acceptable_regions"].contains f.1)))
  let passage ← CoupledGuardedOriginals.passageRequest request
  let registered ← CoupledThresholdDecision.register base passage docs wrapperPin physicalPin target chart
  let .object f := request | none
  let sourceLaw ← CoupledGuardedOriginals.response request chart.1
  let submitted := Value.object (("response",← field? fs "response") :: f.filter (fun p => p.1 != "response"))
  let taskLaw ← CoupledGuardedOriginals.response submitted chart.1
  guard (taskLaw = sourceLaw)
  let rs ← readRegions (← field? fs "acceptable_regions")
  return ⟨registered,sourceLaw,rs⟩

def subset (source acceptable : List Interval) : Bool :=
  source.all fun s => acceptable.any fun a => decide (a.1 ≤ s.1 ∧ s.2 ≤ a.2)

def disjoint (source acceptable : List Interval) : Bool :=
  source.all fun s => acceptable.all fun a => decide (s.2 < a.1 ∨ a.2 < s.1)

theorem subset_sound {source acceptable : List Interval} (ok : subset source acceptable = true)
    {y : ℝ} (hy : covers y source) : covers y acceptable := by
  obtain ⟨s,hs,inside⟩ := (ProxyPrediction.covers_iff y source).mp hy
  obtain ⟨a,ha,contains⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok s hs)
  have bounds : a.1 ≤ s.1 ∧ s.2 ≤ a.2 := of_decide_eq_true contains
  exact (ProxyPrediction.covers_iff y acceptable).mpr ⟨a,ha,
    (show (a.1:ℝ) ≤ s.1 by exact_mod_cast bounds.1).trans inside.1,
    inside.2.trans (by exact_mod_cast bounds.2 : (s.2:ℝ) ≤ a.2)⟩

theorem disjoint_sound {source acceptable : List Interval} (ok : disjoint source acceptable = true)
    {y : ℝ} (hy : covers y source) : ¬ covers y acceptable := by
  intro overlap
  obtain ⟨s,hs,h⟩ := (ProxyPrediction.covers_iff y source).mp hy
  obtain ⟨a,ha,g⟩ := (ProxyPrediction.covers_iff y acceptable).mp overlap
  have sep : s.2 < a.1 ∨ a.2 < s.1 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok s hs) a ha)
  rcases sep with left|right
  · exact (not_lt_of_ge (g.1.trans h.2)) (by exact_mod_cast left : (s.2:ℝ) < a.1)
  · exact (not_lt_of_ge (h.1.trans g.2)) (by exact_mod_cast right : (a.2:ℝ) < s.1)

inductive Verdict where
  | within | outside | excluded | unresolved
  deriving DecidableEq

def Verdict.expected : Verdict → Option String
  | .within => some "within-acceptable-regions"
  | .outside => some "outside-acceptable-regions"
  | .excluded => some "excluded"
  | .unresolved => none

def verdict (fit : String) (regions : Option (List Interval)) (acceptable : List Interval) : Verdict :=
  if fit = "excluded" then .excluded else if fit = "inhabited" then
    match regions with
    | some (i::rest) =>
      if subset (i::rest) acceptable then .within
      else if disjoint (i::rest) acceptable then .outside else .unresolved
    | _ => .unresolved
  else .unresolved

def Actual {n} (sources : List (Option (World n))) (win : Window) (g : Guard) (chart : Chart)
    (law : Law) (y : ℝ) : Prop :=
  ∃ w : World n, some w ∈ sources ∧ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y ∧
    Terminal w win g.above g.threshold chart.2.1 chart.2.2 law Y y

structure Physical {n} (sources : List (Option (World n))) (win : Window) (g : Guard) (chart : Chart)
    (law : Law) (fit : String) (regions : Option (List Interval)) : Prop where
  enclosed : ∀ y, Actual sources win g chart law y → ∀ rs, regions = some rs → covers y rs
  inhabited : fit = "inhabited" → ∃ y, Actual sources win g chart law y
  empty : fit = "excluded" → ∀ w : World n, some w ∈ sources → ¬ ∃ z Y, CoupledFirstHit.OriginalPaths w true z Y

def Meaning {n} (sources : List (Option (World n))) (win : Window) (g : Guard) (chart : Chart)
    (law : Law) (acceptable : List Interval) : Verdict → Prop
  | .within => (∃ y, Actual sources win g chart law y) ∧ ∀ y, Actual sources win g chart law y → covers y acceptable
  | .outside => (∃ y, Actual sources win g chart law y) ∧ ∀ y, Actual sources win g chart law y → ¬ covers y acceptable
  | .excluded => ∀ w : World n, some w ∈ sources → ¬∃ z Y, CoupledFirstHit.OriginalPaths w true z Y
  | .unresolved => True

theorem verdict_sound {n : Nat} {sources : List (Option (World n))} {win : Window} {g : Guard} {chart : Chart}
    {law : Law} {fit : String} {regions : Option (List Interval)} (p : Physical sources win g chart law fit regions)
    (acceptable : List Interval) : Meaning sources win g chart law acceptable (verdict fit regions acceptable) := by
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

abbrev score (reward : ℚ) (v : Verdict) (answer : Option String) : Grade := scoreLabel reward v.expected answer
abbrev Agrees (reward : ℚ) (v : Verdict) (arm : Arm) : Prop := AgreesLabel reward v.expected arm

theorem score_sound {reward : ℚ} {v : Verdict} {arm : Arm} (ok : score reward v arm.answer = arm.grade) :
    Agrees reward v arm := CoupledThresholdDecision.scoreLabel_sound ok

def checked (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (steps : Nat) (win : Window) (g : Guard) (level : ℚ) (names : List String)
    (law : Law) (acceptable : List Interval) (fit : String) (regions : Option (List Interval)) (v : Verdict) : Bool :=
  match register task request docs wrapperPin physicalPin target chart, arms? packet with
  | some t,some (base,candidate) => decide (t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧
      t.level = level ∧ t.names = names ∧ t.response = law ∧ t.acceptable = acceptable ∧
      verdict fit regions acceptable = v ∧ score t.reward v base.answer = base.grade ∧
      score t.reward v candidate.answer = candidate.grade)
  | _,_ => false

structure Sound {n} (task request packet : Value) (docs : Materials) (wrapperPin physicalPin target : String)
    (chart : Chart) (steps : Nat) (win : Window) (g : Guard) (level : ℚ) (names : List String)
    (law : Law) (acceptable : List Interval) (fit : String) (regions : Option (List Interval)) (v : Verdict)
    (sources : List (Option (World n))) : Prop where
  physical : Meaning sources win g chart law acceptable v
  scores : ∃ t base candidate, register task request docs wrapperPin physicalPin target chart = some t ∧
    arms? packet = some (base,candidate) ∧ t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧
    t.level = level ∧ t.names = names ∧ t.response = law ∧ t.acceptable = acceptable ∧
    verdict fit regions acceptable = v ∧ Agrees t.reward v base ∧ Agrees t.reward v candidate

theorem certify {n : Nat} {task request packet : Value} {docs : Materials} {wrapperPin physicalPin target : String}
    {chart : Chart} {steps : Nat} {win : Window} {g : Guard} {level : ℚ} {names : List String}
    {law : Law} {acceptable : List Interval} {fit : String} {regions : Option (List Interval)} {v : Verdict}
    {sources : List (Option (World n))} (physical : Physical sources win g chart law fit regions)
    (ok : checked task request packet docs wrapperPin physicalPin target chart steps win g level names law acceptable
      fit regions v = true) :
    Sound task request packet docs wrapperPin physicalPin target chart steps win g level names law acceptable
      fit regions v sources := by
  cases reg : register task request docs wrapperPin physicalPin target chart with
  | none => simp [checked,reg] at ok
  | some t =>
    cases arms : arms? packet with
    | none => simp [checked,reg,arms] at ok
    | some pair =>
      obtain ⟨base,candidate⟩ := pair
      have facts : t.steps = steps ∧ t.window = win ∧ t.guardRecord = g ∧ t.level = level ∧ t.names = names ∧
          t.response = law ∧ t.acceptable = acceptable ∧ verdict fit regions acceptable = v ∧
          score t.reward v base.answer = base.grade ∧ score t.reward v candidate.answer = candidate.grade := by
        simpa only [checked,reg,arms,decide_eq_true_eq] using ok
      obtain ⟨stepsEq,winEq,guardEq,levelEq,namesEq,responseEq,regionsEq,res,one,two⟩ := facts
      exact ⟨res ▸ verdict_sound physical acceptable,t,base,candidate,reg,arms,stepsEq,winEq,guardEq,levelEq,namesEq,
        responseEq,regionsEq,res,score_sound one,score_sound two⟩

#print axioms subset_sound
#print axioms disjoint_sound
#print axioms score_sound
#print axioms verdict_sound
#print axioms certify
end SciCert.UQ.CoupledGuardedDecision
