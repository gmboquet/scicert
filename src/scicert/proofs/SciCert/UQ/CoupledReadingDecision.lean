import SciCert.UQ.CoupledReadingSubset

/-! A checkpoint decision can receive the adopted classification utility only
when the original measurement-subset review establishes a decisive verdict.
Both submitted arms are read from one assessment document and use the same
physical world, reference category, and task utility. -/
namespace SciCert.UQ.CoupledReadingDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open SciCert.Statistics.AffineMeasurementOriginals (label? inventory)
open CoupledReadingSubset (Query Review Verdict)
open CoupledHistoryOriginals (World readingSelection?)

abbrev Coordinate := String × String × Measures.Unit

private def coordinate? (value : Value) : Option Coordinate := do
  let fs ← object? ["canonical_meaning","display_unit","chart"] value
  return (← label? (← field? fs "canonical_meaning"), ← label? (← field? fs "display_unit"),
    ← MeasureSource.unit? 256 (← field? fs "chart"))

private def text? : Value → Option String
  | .string s => if s.isEmpty || s.length > 160 ||
      s.toList.head?.any (fun c => c.toNat ∈ [9,10,11,12,13,28,29,30,31,32]) ||
      s.toList.getLast?.any (fun c => c.toNat ∈ [9,10,11,12,13,28,29,30,31,32]) then none else some s
  | _ => none

structure Task where
  id : String
  reference : String
  target : String
  coordinate : Coordinate
  worlds : List String
  steps : Nat
  query : Query
  reward : ℚ
  deriving DecidableEq

/-- All world names come from the original physical model, and the adopted
target coordinate and steps must agree with the reference and set request. -/
def register (task request wrapper model : Value) (wrapperPin modelPin : String) : Option Task := do
  let t ← object? ["format","task_id","kind","target_id","target_coordinate","reference_digest","prior_worlds",
    "steps","reading_conflict","rewards"] task
  literal? "scicert-identification-decision-task/5" (← field? t "format")
  literal? "classify-reading-conflict" (← field? t "kind")
  let id ← text? (← field? t "task_id")
  let target ← text? (← field? t "target_id")
  literal? wrapperPin (← field? t "reference_digest")
  let coord ← coordinate? (← field? t "target_coordinate")
  let worlds ← array? text? (← field? t "prior_worlds")
  let steps ← natural? 4096 (← field? t "steps")
  let (cited,names) ← readingSelection? (← field? t "reading_conflict")
  let query : Query := ⟨cited,names⟩
  let rewards ← object? ["classify"] (← field? t "rewards")
  let reward ← rational? 128 (← field? rewards "classify")
  guard (0 ≤ reward ∧ 0 < steps ∧ cited ∈ worlds)
  let r ← object? ["format","model_digest","target_id","steps","reading_conflict"] request
  literal? wrapperPin (← field? r "model_digest")
  literal? target (← field? r "target_id")
  let mesh ← natural? 4096 (← field? r "steps")
  let adopted ← Query.read request
  guard (mesh = steps ∧ query = adopted)
  let w ← object? ["format","physical_model","calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? w "format")
  literal? modelPin (← field? w "physical_model")
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
    "nuisance_constraints","channels","worlds","probes"] model
  literal? "scicert-finite-world-measurement-model/4" (← field? m "format")
  literal? target (← field? m "target_id")
  let original ← coordinate? (← field? m "target_coordinate")
  let _ ← inventory (← field? m "worlds") worlds 2
  guard (coord = original ∧ Measures.digestSyntax wrapperPin = true ∧ Measures.digestSyntax modelPin = true)
  return ⟨id,wrapperPin,target,coord,worlds,steps,query,reward⟩

inductive Action where
  | classify (category : Verdict)
  | abstain
  | inapplicable (kind : String)
  deriving DecidableEq

private def category? : Value → Option Verdict
  | .string "compatible" => some .compatible
  | .string "minimal-conflict" => some .minimalConflict
  | .string "nonminimal-conflict" => some .nonminimalConflict
  | _ => none

private def endpoint? (value : Value) : Option ℚ := do
  let .string s := value | none
  rational? (4*s.length+1) value

private def interval? : Value → Option (ℚ × ℚ)
  | .array [lo,hi] => do
    let a ← endpoint? lo
    let b ← endpoint? hi
    guard (a ≤ b)
    return (a,b)
  | _ => none

private def witness? (value : Value) : Option (String × ℚ) := do
  let f ← object? ["world","value"] value
  return (← text? (← field? f "world"), ← endpoint? (← field? f "value"))

private def names? (value : Value) (lower : Nat) : Option (List String) := do
  let xs ← array? text? value
  guard (lower ≤ xs.length ∧ xs.length ≤ 64 ∧ xs.Nodup)
  return xs

def action? (value : Value) : Option Action := do
  let .object f := value | none
  let .string mode ← field? f "action" | none
  match mode with
  | "classify" =>
    let fs ← object? ["action","status"] value
    let status ← field? fs "status"
    if let some v := category? status then return .classify v
    let .string label := status | none
    guard (label ∈ ["attainable","excluded","undefined","attainment-enclosed","no-attainment","mixed-attainment",
      "within-acceptable-regions","outside-acceptable-regions"])
    return .inapplicable mode
  | "abstain" =>
    if (field? f "witnesses").isSome then
      let fs ← object? ["action","witnesses"] value
      let xs ← array? witness? (← field? fs "witnesses")
      guard (xs.length = 2)
    else if (field? f "witness_worlds").isSome then
      let fs ← object? ["action","witness_worlds"] value
      let _ ← names? (← field? fs "witness_worlds") 0
    else
      let _ ← object? ["action"] value
    return .abstain
  | "point" =>
    let fs ← object? ["action","value"] value
    let _ ← endpoint? (← field? fs "value")
    return .inapplicable mode
  | "set" =>
    if (field? f "intervals").isSome then
      let fs ← object? ["action","intervals"] value
      let xs ← array? interval? (← field? fs "intervals")
      guard (0 < xs.length)
    else
      let fs ← object? ["action","values"] value
      let xs ← array? endpoint? (← field? fs "values")
      guard (0 < xs.length)
    return .inapplicable mode
  | "reject" =>
    let _ ← text? (← field? f "world")
    if (field? f "observations").isSome then
      let fs ← object? ["action","world","observations"] value
      let _ ← names? (← field? fs "observations") 2
    else
      let fs ← object? ["action","world","observation"] value
      let _ ← text? (← field? fs "observation")
    return .inapplicable mode
  | "counterexample" =>
    let _ ← text? (← field? f "world")
    if (field? f "value").isSome then
      let fs ← object? ["action","world","value"] value
      let _ ← endpoint? (← field? fs "value")
    else
      let _ ← object? ["action","world"] value
    return .inapplicable mode
  | "propose-measurement" =>
    let fs ← object? ["action","observation"] value
    let _ ← text? (← field? fs "observation")
    return .inapplicable mode
  | _ => none

structure Grade where
  criterion : Bool
  utility : ℚ
  deriving DecidableEq

def score (reward : ℚ) (category : Verdict) (action : Action) : Option Grade :=
  if category = .unresolved then none else
    let satisfied := decide (action = .classify category)
    some ⟨satisfied,if satisfied then reward else 0⟩

theorem unresolved_no_utility (reward : ℚ) (action : Action) : score reward .unresolved action = none := by
  simp [score]

theorem score_none_iff (reward : ℚ) (category : Verdict) (action : Action) :
    score reward category action = none ↔ category = .unresolved := by
  by_cases h : category = .unresolved <;> simp [score,h]

def Schedule (reward : ℚ) (status : Verdict) : Prop :=
  (∀ submitted, score reward status (.classify submitted) =
      some ⟨decide (submitted = status),if submitted = status then reward else 0⟩) ∧
  score reward status .abstain = some ⟨false,0⟩ ∧
  ∀ k, score reward status (.inapplicable k) = some ⟨false,0⟩

theorem resolved_schedule (reward : ℚ) (status : Verdict) (resolved : status ≠ .unresolved) :
    Schedule reward status := by
  simp [Schedule,score,resolved]

structure Arm where
  answer : Action
  grade : Grade
  deriving DecidableEq

private def armFields? (value : Value) : Option (Action × Bool × Value) := do
  let f ← object? ["answer","criterion_satisfied","task_utility"] value
  let answer ← action? (← field? f "answer")
  let .bool criterion ← field? f "criterion_satisfied" | none
  return (answer,criterion,← field? f "task_utility")

def arm? (value : Value) : Option Arm := do
  let (answer,criterion,utility) ← armFields? value
  return ⟨answer,⟨criterion,← rational? 128 utility⟩⟩

def missingArm? (value : Value) : Option Action := do
  let (answer,false,.null) ← armFields? value | none
  return answer

private def pairOf? {α : Type} (read : Value → Option α) (packet : Value) : Option (α × α) := do
  let f ← object? ["baseline","candidate"] packet
  return (← read (← field? f "baseline"), ← read (← field? f "candidate"))

def arms? := pairOf? arm?
def missingArms? := pairOf? missingArm?

def agrees (reward : ℚ) (category : Verdict) (arm : Arm) : Prop :=
  (arm.grade.criterion = true ↔ arm.answer = .classify category) ∧
    arm.grade.utility = (if arm.grade.criterion then reward else 0)

theorem score_sound {reward : ℚ} {category : Verdict} {arm : Arm}
    (scored : score reward category arm.answer = some arm.grade) :
    category ≠ .unresolved ∧ agrees reward category arm := by
  by_cases missing : category = .unresolved
  · simp [score,missing] at scored
  · unfold score at scored
    rw [if_neg missing] at scored
    have eq := Option.some.inj scored
    refine ⟨missing,?_⟩
    simp [agrees,← eq]

/-- A recorded projection is checked against both original arm answers. The
resolved verdict and comparison use the adopted rewards without normalization. -/
def checked (task request wrapper model packet : Value) (wrapperPin modelPin : String)
    (review : Review) (world : String) (status : Verdict) : Bool :=
  match register task request wrapper model wrapperPin modelPin, arms? packet with
  | some t, some (base,challenger) =>
    decide (t.query = review.query ∧ world = t.query.world ∧ review.verdict = status ∧
      score t.reward status base.answer = some base.grade ∧ score t.reward status challenger.answer = some challenger.grade)
  | _, _ => false

structure Sound {n} (task request wrapper model packet : Value) (wrapperPin modelPin : String)
    (review : Review) (name : String) (world : Option (World n)) (status : Verdict) : Prop where
  physical : review.Sound request name world
  interpretation : review.VerdictSound world
  registered : ∃ t base challenger, register task request wrapper model wrapperPin modelPin = some t ∧
    arms? packet = some (base,challenger) ∧ t.query = review.query ∧ name = t.query.world ∧ review.verdict = status ∧
    status ≠ .unresolved ∧ Schedule t.reward status ∧ agrees t.reward status base ∧ agrees t.reward status challenger

theorem certify {n task request wrapper model packet wrapperPin modelPin review name status}
    {world : Option (World n)} (physical : Review.Sound review request name world)
    (ok : checked task request wrapper model packet wrapperPin modelPin review name status = true) :
    Sound task request wrapper model packet wrapperPin modelPin review name world status := by
  cases t : register task request wrapper model wrapperPin modelPin with
  | none => simp [checked,t] at ok
  | some registration =>
    cases arms : arms? packet with
    | none => simp [checked,t,arms] at ok
    | some pair =>
      obtain ⟨base,challenger⟩ := pair
      have checks : registration.query = review.query ∧ name = registration.query.world ∧ review.verdict = status ∧
          score registration.reward status base.answer = some base.grade ∧
          score registration.reward status challenger.answer = some challenger.grade := by
        simpa only [checked,t,arms,decide_eq_true_eq] using ok
      obtain ⟨query,selected,result,one,two⟩ := checks
      obtain ⟨resolved,b⟩ := score_sound one
      exact ⟨physical,physical.verdict,registration,base,challenger,t,arms,query,selected,result,resolved,
        resolved_schedule _ _ resolved,b,(score_sound two).2⟩

/-- A completed review may still have an unresolved category. Each arm must
carry a legal answer, a false criterion and an explicitly null utility. -/
def missingChecked (task request wrapper model packet : Value) (wrapperPin modelPin : String)
    (review : Review) (world : String) : Bool :=
  match register task request wrapper model wrapperPin modelPin, missingArms? packet with
  | some t, some _ => decide (t.query = review.query ∧ world = t.query.world ∧ review.verdict = .unresolved)
  | _, _ => false

structure MissingSound {n} (task request wrapper model packet : Value) (wrapperPin modelPin : String)
    (review : Review) (name : String) (world : Option (World n)) : Prop where
  physical : review.Sound request name world
  interpretation : review.VerdictSound world
  registered : ∃ t base challenger, register task request wrapper model wrapperPin modelPin = some t ∧
    missingArms? packet = some (base,challenger) ∧ t.query = review.query ∧ name = t.query.world ∧
    review.verdict = .unresolved ∧ score t.reward review.verdict base = none ∧ score t.reward review.verdict challenger = none

theorem certify_unresolved {n task request wrapper model packet wrapperPin modelPin review name}
    {world : Option (World n)} (physical : Review.Sound review request name world)
    (ok : missingChecked task request wrapper model packet wrapperPin modelPin review name = true) :
    MissingSound task request wrapper model packet wrapperPin modelPin review name world := by
  cases t : register task request wrapper model wrapperPin modelPin with
  | none => simp [missingChecked,t] at ok
  | some registration =>
    cases arms : missingArms? packet with
    | none => simp [missingChecked,t,arms] at ok
    | some pair =>
      obtain ⟨base,challenger⟩ := pair
      have binding : registration.query = review.query ∧ name = registration.query.world ∧ review.verdict = .unresolved := by
        simpa only [missingChecked,t,arms,decide_eq_true_eq] using ok
      obtain ⟨query,selected,verdict⟩ := binding
      exact ⟨physical,physical.verdict,registration,base,challenger,t,arms,query,selected,verdict,
        (score_none_iff _ _ _).2 verdict,(score_none_iff _ _ _).2 verdict⟩

#print axioms unresolved_no_utility
#print axioms score_none_iff
#print axioms resolved_schedule
#print axioms score_sound
#print axioms certify
#print axioms certify_unresolved
end SciCert.UQ.CoupledReadingDecision
