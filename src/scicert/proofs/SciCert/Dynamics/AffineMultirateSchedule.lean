import SciCert.Dynamics.AffineFlow

/-! Replay bounded, variable-ratio affine multirate schedules from wire data. -/
namespace SciCert.Dynamics.AffineMultirateSchedule

open Set SciCert.Wire SciCert.Wire.Fields SciCert.Nonlinear
open ForcedMultirateHistory

private abbrev Fields := List (String × Value)
private abbrev Band := ℚ × ℚ

private def rationalField (row : Fields) (name : String) : Option ℚ :=
  (field? row name).bind (rational? 4096)

private def range (value : Value) : Option Band := do
  let row ← object? ["lower", "upper"] value
  let lo ← rationalField row "lower"
  let hi ← rationalField row "upper"
  guard (lo ≤ hi)
  return (lo, hi)

private def rates (value : Value) : Option Rate := do
  let row ← object? ["self_rate", "other_rate", "offset"] value
  return ⟨← rationalField row "self_rate", ← rationalField row "other_rate", ← rationalField row "offset"⟩

private def decodeStage (value : Value) : Option Stage := do
  let row ← object? ["stage_digest", "state_digest", "start", "end", "micro_steps", "slow_state",
    "fast_states", "defect_bound", "roundoff_bound"] value
  let start ← rationalField row "start"
  let finish ← rationalField row "end"
  let microSteps ← natural? 64 (← field? row "micro_steps")
  let fast ← array? (rational? 4096) (← field? row "fast_states")
  let defect ← rationalField row "defect_bound"
  let roundoff ← rationalField row "roundoff_bound"
  guard (start < finish ∧ 0 < microSteps ∧ fast.length = microSteps + 1 ∧
    0 ≤ defect ∧ 0 ≤ roundoff)
  return ⟨start, finish, microSteps, ← rationalField row "slow_state", fast, defect, roundoff⟩

structure CheckedStage where
  start : ℚ
  finish : ℚ
  microSteps : Nat
  fast : List ℚ
  error : ℚ
  segments : List AffineSegment
  deriving DecidableEq

def CheckedStage.ofTrace (step : TraceStep) : CheckedStage :=
  ⟨step.stage.start, step.stage.finish, step.stage.ratio, step.stage.fastPoints,
    step.next.totalError, step.stage.segments step.previous.value⟩

structure CheckedSchedule where
  start : ℚ
  finish : ℚ
  error : ℚ
  accuracyMet : Bool
  stages : List CheckedStage
  deriving DecidableEq

structure OriginalSchedule where
  model : Model
  degree : Nat
  initialTime : ℚ
  initialPoint : Point
  initialError : ℚ
  stages : List Stage
  events : List (ℚ × ℚ)
  growthLimit : ℚ
  accuracyLimit : ℚ

def OriginalSchedule.initial (source : OriginalSchedule) : State :=
  ⟨source.initialTime, source.initialPoint, 1, source.initialError, 0⟩

def OriginalSchedule.entries (source : OriginalSchedule) : List (Stage × Forcing) :=
  source.stages.map fun stage =>
    (stage, ⟨stage.finish - stage.start, source.model.slow.offset, source.model.slow.offset⟩)

def OriginalSchedule.trace (source : OriginalSchedule) : Option (List TraceStep) :=
  checkChain source.model source.degree true source.initial source.entries

private def decodeEvent (value : Value) : Option (ℚ × ℚ) := do
  let row ← object? ["start", "end", "witness_digest"] value
  let start ← rationalField row "start"
  let finish ← rationalField row "end"
  let .string _ ← field? row "witness_digest" | none
  guard (start ≤ finish)
  return (start, finish)

def decodeSchedule (value : Value) : Option OriginalSchedule := do
  let row ← object? ["format", "scheme", "model_digest", "models", "domain", "initial_time",
    "initial_slow", "initial_fast", "initial_error", "stages", "events", "gronwall"] value
  literal? "scicert-multirate-coupling/0.1" (← field? row "format")
  literal? "frozen-slow-fast-micro-slow-macro/v1" (← field? row "scheme")
  let laws ← object? ["slow", "fast"] (← field? row "models")
  let domain ← object? ["slow", "fast"] (← field? row "domain")
  let slow ← rates (← field? laws "slow")
  let fast ← rates (← field? laws "fast")
  let slowDomain ← range (← field? domain "slow")
  let fastDomain ← range (← field? domain "fast")
  let t0 ← rationalField row "initial_time"
  let s0 ← rationalField row "initial_slow"
  let f0 ← rationalField row "initial_fast"
  let e0 ← rationalField row "initial_error"
  guard (slowDomain.1 ≤ s0 ∧ s0 ≤ slowDomain.2 ∧ fastDomain.1 ≤ f0 ∧ f0 ≤ fastDomain.2 ∧ 0 ≤ e0)
  let gronwall ← object? ["series_degree", "growth_bound", "accuracy_bound"] (← field? row "gronwall")
  let degree ← natural? 256 (← field? gronwall "series_degree")
  let growthBound ← rationalField gronwall "growth_bound"
  let accuracyBound ← rationalField gronwall "accuracy_bound"
  guard (0 ≤ growthBound ∧ 0 ≤ accuracyBound)
  let stages ← array? decodeStage (← field? row "stages")
  guard (0 < stages.length ∧ stages.length ≤ 512)
  let events ← array? decodeEvent (← field? row "events")
  let model : Model := ⟨slow, fast, ⟨⟨slowDomain.1, fastDomain.1⟩, ⟨slowDomain.2, fastDomain.2⟩⟩⟩
  return ⟨model, degree, t0, ⟨s0, f0⟩, e0, stages, events, growthBound, accuracyBound⟩

def OriginalSchedule.project (source : OriginalSchedule) (trace : List TraceStep) (last : TraceStep) :
    CheckedSchedule :=
  let error := last.next.totalError
  ⟨source.initialTime, last.next.time, error, decide (error ≤ source.accuracyLimit), trace.map CheckedStage.ofTrace⟩

def OriginalSchedule.report (source : OriginalSchedule) (trace : List TraceStep) (last : TraceStep) :
    Option CheckedSchedule :=
  if last.next.growth ≤ source.growthLimit ∧
      (source.events.all (fun (start, finish) => decide (source.initialTime ≤ start ∧ finish ≤ last.next.time))) = true
  then some (source.project trace last)
  else none

def schedule (value : Value) : Option CheckedSchedule := do
  let source ← decodeSchedule value
  let trace ← source.trace
  let last ← trace.getLast?
  source.report trace last

def OriginalSchedule.Follows (source : OriginalSchedule) (solution : ℝ → RealPoint) : Prop :=
  ∀ stage ∈ source.stages,
    ContinuousOn solution (Icc (stage.start : ℝ) (stage.finish : ℝ)) ∧
      ∀ t ∈ Ico (stage.start : ℝ) (stage.finish : ℝ),
        HasDerivWithinAt solution (source.model.field (solution t)) (Ici t) t

theorem OriginalSchedule.exists_solution (source : OriginalSchedule) (initial : RealPoint) :
    ∃ solution : ℝ → RealPoint, solution (source.initialTime : ℝ) = initial ∧ source.Follows solution := by
  obtain ⟨solution, initialized, derivative⟩ := AffineFlow.exists_affine_solution source.model true
    (source.model.slow.offset : ℝ) (source.initialTime : ℝ) initial
  refine ⟨solution, initialized, ?_⟩
  intro stage _
  refine ⟨fun t _ => (derivative t).continuousAt.continuousWithinAt, ?_⟩
  intro t _
  have equation : HasDerivAt solution (source.model.field (solution t)) t := by
    simpa [Model.forcedField, Model.nominalOffset, Model.field] using derivative t
  exact equation.hasDerivWithinAt

private theorem trace_step_checked {m : Model} {degree : Nat} {initial : State}
    {entries : List (Stage × Forcing)} {trace : List TraceStep}
    (replayed : checkChain m degree true initial entries = some trace)
    {step : TraceStep} (member : step ∈ trace) :
    checkStage m degree true step.previous (step.stage, step.forcing) = some step.next := by
  induction entries generalizing initial trace with
  | nil =>
    have empty : ([] : List TraceStep) = trace := Option.some.inj replayed
    subst trace
    simp at member
  | cons entry rest ih =>
    rcases entry with ⟨stage, forcing⟩
    cases examined : checkStage m degree true initial (stage, forcing) with
    | none => simp [checkChain, examined] at replayed
    | some next =>
      cases remaining : checkChain m degree true next rest with
      | none => simp [checkChain, examined, remaining] at replayed
      | some tail =>
        let first : TraceStep := ⟨initial, stage, forcing, next⟩
        have identified : first :: tail = trace := by
          simpa [checkChain, examined, remaining, first] using replayed
        subst trace
        rcases List.mem_cons.mp member with rfl | later
        · exact examined
        · exact ih remaining later

private theorem checked_path_covers {segments : List AffineSegment} {start finish : ℚ}
    {initial terminal : Point} {t : ℝ}
    (geometry : checkSegmentPath segments start initial finish terminal = true)
    (span : start < finish) (within : t ∈ Icc (start : ℝ) (finish : ℝ)) :
    ∃ segment ∈ segments, t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ) := by
  induction segments generalizing start initial with
  | nil =>
    have endpoint : start = finish ∧ initial = terminal := of_decide_eq_true geometry
    exact ((ne_of_lt span) endpoint.1).elim
  | cons segment rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp geometry
    have first : segment.start = start ∧ segment.initial = initial := of_decide_eq_true head
    by_cases early : t ≤ (segment.finish : ℝ)
    · exact ⟨segment, by simp, by simpa only [first.1] using within.1, early⟩
    · have after : (segment.finish : ℝ) < t := lt_of_not_ge early
      have positiveTail : segment.finish < finish := by exact_mod_cast after.trans_le within.2
      obtain ⟨found, member, inside⟩ := ih tail positiveTail ⟨after.le, within.2⟩
      exact ⟨found, List.mem_cons_of_mem _ member, inside⟩

def CheckedStage.Encloses (stage : CheckedStage) (solution : ℝ → RealPoint) : Prop :=
  (∀ segment ∈ stage.segments, ∀ t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ),
    t ≤ (stage.finish : ℝ) → dist (segment.realAt t) (solution t) ≤ (stage.error : ℝ)) ∧
  (∀ t ∈ Icc (stage.start : ℝ) (stage.finish : ℝ),
    ∃ segment ∈ stage.segments, t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ) ∧
      dist (segment.realAt t) (solution t) ≤ (stage.error : ℝ))

def ContinuousEnclosure (value : Value) (checked : CheckedSchedule) : Prop :=
  ∃ original trace last, decodeSchedule value = some original ∧ original.trace = some trace ∧
    trace.getLast? = some last ∧ original.report trace last = some checked ∧
    (∀ state : RealPoint, ∃ solution : ℝ → RealPoint,
      solution (original.initialTime : ℝ) = state ∧ original.Follows solution) ∧
    ∀ solution : ℝ → RealPoint, original.Follows solution →
      dist original.initialPoint.real (solution (original.initialTime : ℝ)) ≤ (original.initialError : ℝ) →
      dist last.next.value.real (solution (last.next.time : ℝ)) ≤ (checked.error : ℝ) ∧
      ∀ stage ∈ checked.stages, stage.Encloses solution

/-- An accepted report bounds each real microsegment and the terminal state of
    any one solution following the original autonomous affine equations. -/
theorem decoded_schedule_encloses {value : Value} {checked : CheckedSchedule}
    (accepted : schedule value = some checked) : ContinuousEnclosure value checked := by
  unfold schedule at accepted
  obtain ⟨original, decoded, traced⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨trace, executed, reported⟩ := Option.bind_eq_some_iff.mp traced
  obtain ⟨last, terminal, reproduced⟩ := Option.bind_eq_some_iff.mp reported
  refine ⟨original, trace, last, decoded, executed, terminal, reproduced, original.exists_solution, ?_⟩
  have published : original.project trace last = checked := by
    unfold OriginalSchedule.report at reproduced
    split at reproduced
    · exact Option.some.inj reproduced
    · simp at reproduced
  intro solution follows initial
  let forcing : ℝ → ℝ := fun _ => (original.model.slow.offset : ℝ)
  have laws : ∀ entry ∈ original.entries, FollowsStage original.model true entry.1 entry.2 solution forcing := by
    intro entry member
    unfold OriginalSchedule.entries at member
    obtain ⟨stage, sourceMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨continuous, equation⟩ := follows stage sourceMember
    refine ⟨continuous, ?_, ?_⟩
    · intro t ht
      simpa [forcing, Model.forcedField, Model.nominalOffset, Model.field] using equation t ht
    · intro t _
      exact ⟨le_rfl, le_rfl⟩
  have initialTotal : dist original.initial.value.real (solution (original.initial.time : ℝ)) ≤
      (original.initial.totalError : ℝ) := by
    simpa [OriginalSchedule.initial, State.totalError] using initial
  have allBounds : ∀ step ∈ trace, step.Encloses solution := checkChain_encloses executed laws initialTotal
  rw [← published]
  constructor
  · exact (allBounds last (List.mem_of_getLast? terminal)).1
  · intro publishedStage present
    change publishedStage ∈ trace.map CheckedStage.ofTrace at present
    obtain ⟨step, member, rfl⟩ := List.mem_map.mp present
    have bound := (allBounds step member).2
    refine ⟨bound, ?_⟩
    intro t within
    obtain ⟨_, _, conditions, _⟩ := checkStage_conditions (trace_step_checked executed member)
    obtain ⟨base, _, _, _, geometry, _, _⟩ := conditions
    have duration := sub_pos.mp base.2.1
    obtain ⟨segment, selected, inside⟩ := checked_path_covers geometry duration within
    exact ⟨segment, selected, inside, bound segment selected t inside within.2⟩

/-- The regularized rational recurrence checks a real exponential upper bound
    under the same nonnegative argument and tail condition. -/
theorem amplification_sound (degree : Nat) (argument : ℚ) (nonnegative : 0 ≤ argument)
    (tail : argument < (degree : ℚ) + 2) :
    Real.exp (argument : ℝ) ≤ (rationalExpUpper degree argument : ℝ) := by
  rw [rationalExpUpper_cast]
  apply exp_le_expUpper
  · exact_mod_cast nonnegative
  · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (degree : ℝ) + 2), one_mul]
    exact_mod_cast tail

#print axioms amplification_sound
#print axioms OriginalSchedule.exists_solution
#print axioms decoded_schedule_encloses
end SciCert.Dynamics.AffineMultirateSchedule
