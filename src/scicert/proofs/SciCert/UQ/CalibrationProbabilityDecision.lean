import SciCert.UQ.CalibrationMixtureAttainment

/-! Paired checkpoint decisions about the existence of a positive-evidence
prior attaining a registered posterior probability. Both answers use the same
original task, physical likelihood masses and adopted classification reward. -/
namespace SciCert.UQ.CalibrationProbabilityDecision

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open CalibrationMixturePosterior (Registration Row trueMass)
open CalibrationMixtureAttainment (Selector Report Attainable covered compute)
open CalibrationMixtureFamily (Generators generators hasPositive allZero Mixture mixedMass)
open CalibratedPosteriorMixture (WorldId)
open CalibratedPosteriorBounds (Contains)
open AffinePolygonMoments (Band)
open scoped BigOperators

def text? : Value → Option String
  | .string s =>
    let space (c : Char) := [9,10,11,12,13,28,29,30,31,32,133,160,5760,8192,8193,8194,
      8195,8196,8197,8198,8199,8200,8201,8202,8232,8233,8239,8287,12288].contains c.toNat
    if s.isEmpty || s.length > 160 || s.toList.head?.any space || s.toList.getLast?.any space then none else some s
  | _ => none

private def sameList {α : Type} (single : (a b : α) → Option (PLift (a = b))) :
    (xs ys : List α) → Option (PLift (xs = ys))
  | [],[] => some ⟨rfl⟩
  | x::xs,y::ys => do
    let head ← single x y
    let tail ← sameList single xs ys
    return ⟨by rw [head.down,tail.down]⟩
  | _,_ => none

private def sameField (single : (a b : Value) → Option (PLift (a = b))) (a b : String × Value) :
    Option (PLift (a = b)) := do
  if h : a.1 = b.1 then
    let v ← single a.2 b.2
    return ⟨Prod.ext h v.down⟩
  else none

/-- The canonical projected request has bounded nesting (prior/scenario/calibration/world).
Each successful comparison carries equality of the complete original decoded values. -/
def sameValue : (depth : Nat) → (a b : Value) → Option (PLift (a = b))
  | 0,_,_ => none
  | _+1,.null,.null => some ⟨rfl⟩
  | _+1,.string a,.string b => if h : a = b then some ⟨congrArg Value.string h⟩ else none
  | _+1,.integer a,.integer b => if h : a = b then some ⟨congrArg Value.integer h⟩ else none
  | _+1,.bool a,.bool b => if h : a = b then some ⟨congrArg Value.bool h⟩ else none
  | d+1,.array xs,.array ys => do
    let vs ← sameList (sameValue d) xs ys
    return ⟨congrArg Value.array vs.down⟩
  | d+1,.object xs,.object ys => do
    let vs ← sameList (sameField (sameValue d)) xs ys
    return ⟨congrArg Value.object vs.down⟩
  | _+1,_,_ => none

private def capture {α : Type} (o : Option α) : Option {v : α // o = some v} :=
  match h : o with
  | none => none
  | some v => some ⟨v,rfl⟩

def embeddedRequest (task : Value) : Option Value := do
  let .object fs := task | none
  field? fs "posterior_request"

def SameQuestion (task request : Value) (query : Selector) : Prop :=
  ∃ embedded base, embeddedRequest task = some embedded ∧
    CalibrationMixtureAttainment.baseRequest embedded = some base ∧
    CalibrationMixtureAttainment.baseRequest request = some base ∧
    CalibrationMixtureAttainment.readQuery embedded = some query ∧
    CalibrationMixtureAttainment.readQuery request = some query

structure Task (task request : Value) where
  id : String
  reference : String
  target : String
  query : Selector
  point : ℚ
  reward : ℚ
  original : SameQuestion task request query

/-- The selector and canonical complete /2 request jointly retain every field
of /3. Both requests are closed-schema decoded before comparing them. -/
def register (task request : Value) (protocolPin target : String) : Option (Task task request) := do
  let t ← object? ["format","task_id","kind","reference_digest","target_id","posterior_request","probability","rewards"] task
  literal? "scicert-identification-decision-task/8" (← field? t "format")
  literal? "classify-attainable-probability" (← field? t "kind")
  let id ← text? (← field? t "task_id")
  literal? protocolPin (← field? t "reference_digest")
  literal? target (← field? t "target_id")
  let embedded ← capture (embeddedRequest task)
  let .object r := request | none
  literal? protocolPin (← field? r "protocol_digest")
  literal? target (← field? r "target_id")
  let _ ← text? (.string target)
  let adopted ← capture (CalibrationMixtureAttainment.baseRequest embedded.val)
  let actual ← capture (CalibrationMixtureAttainment.baseRequest (.object r))
  let joined ← sameValue 8 adopted.val actual.val
  let selected ← capture (CalibrationMixtureAttainment.readQuery embedded.val)
  let query ← capture (CalibrationMixtureAttainment.readQuery (.object r))
  guard (Measures.digestSyntax protocolPin)
  let point ← rational? 256 (← field? t "probability")
  let f ← object? ["classify"] (← field? t "rewards")
  let reward ← rational? 128 (← field? f "classify")
  guard (0 ≤ point ∧ point ≤ 1 ∧ 0 ≤ reward)
  if hs : selected.val = query.val then
    return ⟨id,protocolPin,target,query.val,point,reward,embedded.val,actual.val,embedded.property,
      adopted.property.trans (congrArg some joined.down),actual.property,
      selected.property.trans (congrArg some hs),query.property⟩
  else none

inductive Verdict where
  | attainable | excluded | undefined | unresolved
  deriving DecidableEq

def inside (band : Option Band) (x : ℚ) : Bool :=
  band.any fun b => decide (b.1 ≤ x ∧ x ≤ b.2)

def outside (band : Option Band) (x : ℚ) : Bool :=
  band.any fun b => decide (x < b.1 ∨ b.2 < x)

def verdict (gs : Generators) (s : Selector) (x : ℚ) : Verdict :=
  let r := compute gs s
  if allZero gs then .undefined
  else if hasPositive gs then
    if outside r.upper x then .excluded else if inside r.lower x then .attainable else .unresolved
  else .unresolved

theorem inside_sound {band : Option Band} {x : ℚ} (hit : inside band x = true) :
    covered band (x : ℝ) := by
  cases band with
  | none => cases hit
  | some b =>
    have h : b.1 ≤ x ∧ x ≤ b.2 := of_decide_eq_true hit
    exact ⟨b,rfl,by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem outside_sound {band : Option Band} {x : ℚ} (miss : outside band x = true) :
    ¬ covered band (x : ℝ) := by
  rintro ⟨b,rfl,low,high⟩
  have h : x < b.1 ∨ b.2 < x := of_decide_eq_true miss
  rcases h with left | right
  · exact (not_lt_of_ge low) (by exact_mod_cast left)
  · exact (not_lt_of_ge high) (by exact_mod_cast right)

noncomputable def Meaning (q : Registration) (rows : List Row) (s : Selector) (k : CalibrationMixtureFamily.Quantity)
    (e a : WorldId → ℝ) (x : ℚ) : Verdict → Prop
  | .attainable => Attainable q rows e a k (x : ℝ)
  | .excluded => (∃ p : Mixture q, 0 < mixedMass rows p e) ∧ ¬ Attainable q rows e a k (x : ℝ)
  | .undefined => ∀ p : Mixture q, mixedMass rows p e = 0
  | .unresolved =>
    let gs := generators q rows
    let r := compute gs s
    allZero gs = false ∧ (hasPositive gs = false ∨ (outside r.upper x = false ∧ inside r.lower x = false))

theorem verdict_sound {q : Registration} {rows : List Row} {s : Selector} {k : CalibrationMixtureFamily.Quantity} {e a b : WorldId → ℝ}
    (family : CalibrationMixtureFamily.Conclusions q rows e a b)
    (range : CalibrationMixtureAttainment.Conclusions q rows e a b s k) (x : ℚ) :
    Meaning q rows s k e a x (verdict (generators q rows) s x) := by
  let gs := generators q rows
  let r := compute gs s
  change Meaning q rows s k e a x
    (if allZero gs then .undefined else if hasPositive gs then
      (if outside r.upper x then .excluded else if inside r.lower x then .attainable else .unresolved)
     else .unresolved)
  cases zero : allZero gs with
  | true =>
    simp only [if_true]
    intro p
    let z := fun i : Fin q.priors.length => trueMass rows (q.priors.get i).2 e
    have vanishes (i : Fin q.priors.length) : z i = 0 := by
      have member : ((q.priors.get i).1,CalibrationMixtureFamily.generator q rows (q.priors.get i).2) ∈ gs :=
        List.mem_map.mpr ⟨q.priors.get i,List.get_mem q.priors i,by cases q.priors.get i; rfl⟩
      exact (family.generator_band i k range.registration.2).1.zero_of_upper
        (of_decide_eq_true (List.all_eq_true.mp zero _ member))
    change (∑ i, p.value i * z i) = 0
    simp [vanishes]
  | false =>
    simp only [Bool.false_eq_true,if_false]
    cases positive : hasPositive gs with
    | false => exact ⟨zero,Or.inl positive⟩
    | true =>
      cases miss : outside r.upper x with
      | true => exact ⟨family.existence positive,fun actual => outside_sound miss (range.upper x actual)⟩
      | false =>
        cases hit : inside r.lower x with
        | true => exact range.lower x (inside_sound hit)
        | false => exact ⟨zero,Or.inr ⟨miss,hit⟩⟩

inductive Action where
  | classify (answer : Verdict)
  | other (mode : String)
  deriving DecidableEq

private def category? : Value → Option Verdict
  | .string "attainable" => some .attainable
  | .string "excluded" => some .excluded
  | .string "undefined" => some .undefined
  | _ => none

private def rationalLiteral? (v : Value) : Option ℚ := do
  let .string s := v | none
  rational? (4*s.length+1) v

private def band? : Value → Option Band
  | .array [lo,hi] => do
    let l ← rationalLiteral? lo
    let h ← rationalLiteral? hi
    guard (l ≤ h)
    return (l,h)
  | _ => none

private def names? (v : Value) (minimum : Nat) : Option Unit := do
  let xs ← array? text? v
  guard (minimum ≤ xs.length ∧ xs.length ≤ 64 ∧ xs.Nodup)

private def witness? (v : Value) : Option (String × ℚ) := do
  let f ← object? ["world","value"] v
  return (← text? (← field? f "world"),← rationalLiteral? (← field? f "value"))

/-- An alternative emitted by a shared checkpoint policy must still be a
well-formed action, including any submitted set, reading or world witnesses. -/
def action? (value : Value) : Option Action := do
  let .object f := value | none
  let .string mode ← field? f "action" | none
  match mode with
  | "classify" =>
    let _ ← object? ["action","status"] value
    let status ← field? f "status"
    if let some v := category? status then return .classify v
    let .string label := status | none
    guard (label ∈ ["compatible","minimal-conflict","nonminimal-conflict","attainment-enclosed","no-attainment","mixed-attainment",
      "within-acceptable-regions","outside-acceptable-regions"])
    return .other mode
  | "abstain" =>
    if (field? f "witnesses").isSome then
      let _ ← object? ["action","witnesses"] value
      let xs ← array? witness? (← field? f "witnesses")
      guard (xs.length = 2)
    else if (field? f "witness_worlds").isSome then
      let _ ← object? ["action","witness_worlds"] value
      let _ ← names? (← field? f "witness_worlds") 0
    else
      let _ ← object? ["action"] value
    return .other mode
  | "point" =>
    let _ ← object? ["action","value"] value
    let _ ← rationalLiteral? (← field? f "value")
    return .other mode
  | "set" =>
    if (field? f "intervals").isSome then
      let _ ← object? ["action","intervals"] value
      let xs ← array? band? (← field? f "intervals")
      guard (xs ≠ [])
    else
      let _ ← object? ["action","values"] value
      let xs ← array? rationalLiteral? (← field? f "values")
      guard (xs ≠ [])
    return .other mode
  | "reject" =>
    let _ ← text? (← field? f "world")
    if (field? f "observations").isSome then
      let _ ← object? ["action","world","observations"] value
      let _ ← names? (← field? f "observations") 2
    else
      let _ ← object? ["action","world","observation"] value
      let _ ← text? (← field? f "observation")
    return .other mode
  | "counterexample" =>
    let _ ← text? (← field? f "world")
    if (field? f "value").isSome then
      let _ ← object? ["action","world","value"] value
      let _ ← rationalLiteral? (← field? f "value")
    else
      let _ ← object? ["action","world"] value
    return .other mode
  | "propose-measurement" =>
    let _ ← object? ["action","observation"] value
    let _ ← text? (← field? f "observation")
    return .other mode
  | _ => none

structure Grade where
  criterion : Bool
  utility : Option ℚ
  deriving DecidableEq

structure Arm where
  answer : Action
  grade : Grade
  deriving DecidableEq

def score (reward : ℚ) (status : Verdict) (answer : Action) : Grade :=
  if status = .unresolved then ⟨false,none⟩ else
    let correct := decide (answer = .classify status)
    ⟨correct,some (if correct then reward else 0)⟩

def Agrees (reward : ℚ) (status : Verdict) (arm : Arm) : Prop :=
  if status = .unresolved then arm.grade.criterion = false ∧ arm.grade.utility = none
  else (arm.grade.criterion = true ↔ arm.answer = .classify status) ∧
    arm.grade.utility = some (if arm.answer = .classify status then reward else 0)

theorem score_sound (reward : ℚ) (status : Verdict) (arm : Arm)
    (compared : score reward status arm.answer = arm.grade) : Agrees reward status arm := by
  by_cases missing : status = .unresolved
  · simp [Agrees,← compared,score,missing]
  · by_cases right : arm.answer = .classify status <;> simp [Agrees,← compared,score,missing,right]

def arm? (v : Value) : Option Arm := do
  let fs ← object? ["answer","criterion_satisfied","task_utility"] v
  let answer ← action? (← field? fs "answer")
  let .bool correct ← field? fs "criterion_satisfied" | none
  let utility ← field? fs "task_utility"
  match utility with
  | .null => if correct then none else return ⟨answer,⟨false,none⟩⟩
  | _ => return ⟨answer,⟨correct,some (← rational? 128 utility)⟩⟩

def arms? (packet : Value) : Option (Arm × Arm) := do
  let fs ← object? ["baseline","candidate"] packet
  return (← arm? (← field? fs "baseline"),← arm? (← field? fs "candidate"))

def checked (task request packet : Value) (protocolPin target : String) (q : Registration)
    (rows : List Row) (s : Selector) (status : Verdict) : Bool :=
  match register task request protocolPin target, arms? packet with
  | some t, some (base,candidate) =>
    decide (t.query = s ∧ q.target = target ∧ verdict (generators q rows) s t.point = status ∧
      score t.reward status base.answer = base.grade ∧ score t.reward status candidate.answer = candidate.grade)
  | _,_ => false

structure Sound (task request packet : Value) (protocolPin target : String) (q : Registration)
    (rows : List Row) (s : Selector) (k : CalibrationMixtureFamily.Quantity) (status : Verdict) (e a b : WorldId → ℝ) : Prop where
  family : CalibrationMixtureFamily.Conclusions q rows e a b
  range : CalibrationMixtureAttainment.Conclusions q rows e a b s k
  graded : ∃ t base candidate, register task request protocolPin target = some t ∧
    arms? packet = some (base,candidate) ∧ SameQuestion task request s ∧ t.query = s ∧ q.target = target ∧
    verdict (generators q rows) s t.point = status ∧ Meaning q rows s k e a t.point status ∧
    Agrees t.reward status base ∧ Agrees t.reward status candidate

theorem certify {task request packet : Value} {protocolPin target : String} {q : Registration}
    {rows : List Row} {s : Selector} {k : CalibrationMixtureFamily.Quantity} {status : Verdict} {e a b : WorldId → ℝ}
    (family : CalibrationMixtureFamily.Conclusions q rows e a b)
    (range : CalibrationMixtureAttainment.Conclusions q rows e a b s k)
    (ok : checked task request packet protocolPin target q rows s status = true) :
    Sound task request packet protocolPin target q rows s k status e a b := by
  cases taskOK : register task request protocolPin target with
  | none => simp [checked,taskOK] at ok
  | some t =>
    cases packetOK : arms? packet with
    | none => simp [checked,taskOK,packetOK] at ok
    | some pair =>
      obtain ⟨base,candidate⟩ := pair
      have agreed : t.query = s ∧ q.target = target ∧ verdict (generators q rows) s t.point = status ∧
          score t.reward status base.answer = base.grade ∧ score t.reward status candidate.answer = candidate.grade := by
        simpa only [checked,taskOK,packetOK,decide_eq_true_eq] using ok
      obtain ⟨query,identity,classification,one,two⟩ := agreed
      exact ⟨family,range,t,base,candidate,taskOK,packetOK,query ▸ t.original,query,identity,classification,
        classification ▸ verdict_sound family range t.point,score_sound _ _ _ one,score_sound _ _ _ two⟩

#print axioms score_sound
#print axioms verdict_sound
#print axioms certify
end SciCert.UQ.CalibrationProbabilityDecision
