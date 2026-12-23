import SciCert.Statistics.StagedContinuousOriginals

/-! The registered physical state exists on every enrolled stage. Closed
stages that meet at one time give the same state because the decoder carries
each final affine state into the next stage. -/
namespace SciCert.Statistics.StagedContinuousOriginals

open StagedContinuousBounds (stageState)

noncomputable def Stage.sample {n : Nat} (phase : Stage) (law : Segment)
    (point : Fin n → ℝ) (age : ℝ) : ℝ :=
  stageState (law.incoming.initial.value point) (law.rate.value point)
    law.curvature phase.start age

def Stage.Contains (phase : Stage) (age : ℝ) : Prop :=
  (phase.start : ℝ) ≤ age ∧ age ≤ (phase.finish : ℝ)

private theorem lookup_map_state {α β : Type} (key : String) (values : List (String × α))
    (f : α → β) :
    (values.map (fun (name, value) => (name, f value))).lookup key =
      (values.lookup key).map f := by
  induction values with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨name, value⟩ := row
    by_cases same : key = name
    · subst name
      simp [List.lookup_cons]
    · simpa [List.lookup_cons, same, Ne.symm same] using ih

private theorem segment_available {n : Nat} {initial : List (String × State)} {phases : List Stage}
    (carried : StateChain n initial phases) {phase : Stage} (member : phase ∈ phases)
    (name : String) (registered : initial.lookup name ≠ none) :
    ∃ segment, phase.segments.lookup name = some segment := by
  induction phases generalizing initial with
  | nil => cases member
  | cons head rest ih =>
    change head.incoming = initial ∧ StateChain n (head.outgoing n) rest at carried
    cases found : head.segments.lookup name with
    | none =>
      apply False.elim
      apply registered
      rw [← carried.1]
      unfold StagedContinuousOriginals.Stage.incoming
      rw [lookup_map_state, found]
      rfl
    | some segment =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨segment, found⟩
      · apply ih carried.2 later
        unfold StagedContinuousOriginals.Stage.outgoing
        rw [lookup_map_state, found]
        simp

theorem Trajectory.segment_available (t : Trajectory) {phase : Stage} (member : phase ∈ t.stages)
    (name : String) (registered : t.initial.lookup name ≠ none) :
    ∃ segment, phase.segments.lookup name = some segment :=
  segment_available t.stateChain member name registered

private theorem start_le_phase {start finish : ℚ} {phases : List Stage}
    (clocks : ClockChain start finish phases) {phase : Stage} (member : phase ∈ phases) :
    start ≤ phase.start := by
  induction phases generalizing start with
  | nil => cases member
  | cons head rest ih =>
    change start = head.start ∧ head.start < head.finish ∧ ClockChain head.finish finish rest at clocks
    rcases List.mem_cons.mp member with rfl | later
    · exact le_of_eq clocks.1
    · rw [clocks.1]
      exact clocks.2.1.le.trans (ih clocks.2.2 later)

private theorem start_le_finish {start finish : ℚ} {phases : List Stage}
    (clocks : ClockChain start finish phases) : start ≤ finish := by
  induction phases generalizing start with
  | nil =>
    change start = finish at clocks
    exact le_of_eq clocks
  | cons head rest ih =>
    change start = head.start ∧ head.start < head.finish ∧ ClockChain head.finish finish rest at clocks
    rw [clocks.1]
    exact clocks.2.1.le.trans (ih clocks.2.2)

private theorem phase_le_finish {start finish : ℚ} {phases : List Stage}
    (clocks : ClockChain start finish phases) {phase : Stage} (member : phase ∈ phases) :
    phase.finish ≤ finish := by
  induction phases generalizing start with
  | nil => cases member
  | cons head rest ih =>
    change start = head.start ∧ head.start < head.finish ∧ ClockChain head.finish finish rest at clocks
    rcases List.mem_cons.mp member with rfl | later
    · exact start_le_finish clocks.2.2
    · exact ih clocks.2.2 later

theorem Trajectory.within_clock (t : Trajectory) {phase : Stage} {age : ℝ}
    (member : phase ∈ t.stages) (within : phase.Contains age) :
    (t.start : ℝ) ≤ age ∧ age ≤ (t.finish : ℝ) := by
  have before := start_le_phase t.clockChain member
  have after := phase_le_finish t.clockChain member
  exact ⟨(show (t.start : ℝ) ≤ (phase.start : ℝ) by exact_mod_cast before).trans within.1,
    within.2.trans (by exact_mod_cast after)⟩

private theorem adjacent_samples {n : Nat} (first next : Stage) (name : String)
    (left right : Segment) (point : Fin n → ℝ) (clock : next.start = first.finish)
    (carry : next.incoming = first.outgoing n)
    (leftLaw : first.segments.lookup name = some left)
    (rightLaw : next.segments.lookup name = some right) :
    first.sample left point first.finish = next.sample right point first.finish := by
  have equal : right.incoming = left.advance n (first.finish - first.start) := by
    have found := congrArg (fun states : List (String × State) => states.lookup name) carry
    unfold StagedContinuousOriginals.Stage.incoming StagedContinuousOriginals.Stage.outgoing at found
    rw [lookup_map_state, lookup_map_state, leftLaw, rightLaw] at found
    exact Option.some.inj found
  have leftValue : first.sample left point first.finish =
      (left.advance n (first.finish - first.start)).initial.value point :=
    (advance_value left first.start first.finish point).symm
  rw [leftValue, ← equal]
  simp [Stage.sample, stageState, clock]

private theorem head_tail_samples {n : Nat} {head stage : Stage} {rest : List Stage} {finish : ℚ}
    (clocks : ClockChain head.finish finish rest)
    (carried : StateChain n (head.outgoing n) rest) (member : stage ∈ rest)
    (name : String) (a b : Segment) (x : Fin n → ℝ) (age : ℝ)
    (left : head.Contains age) (right : stage.Contains age)
    (leftLaw : head.segments.lookup name = some a) (rightLaw : stage.segments.lookup name = some b) :
    head.sample a x age = stage.sample b x age := by
  cases rest with
  | nil => cases member
  | cons next later =>
    change head.finish = next.start ∧ next.start < next.finish ∧
      ClockChain next.finish finish later at clocks
    change next.incoming = head.outgoing n ∧ StateChain n (next.outgoing n) later at carried
    rcases List.mem_cons.mp member with rfl | inTail
    · have lower : (head.finish : ℝ) ≤ age := by simpa only [clocks.1] using right.1
      rw [le_antisymm left.2 lower]
      exact adjacent_samples head _ name a b x clocks.1.symm carried.1 leftLaw rightLaw
    · have strict : head.finish < stage.start := by
        rw [clocks.1]
        exact clocks.2.1.trans_le (start_le_phase clocks.2.2 inTail)
      have lower : (head.finish : ℝ) < (stage.start : ℝ) := by exact_mod_cast strict
      exact False.elim ((not_lt_of_ge left.2) (lower.trans_le right.1))

private theorem overlapping_samples {n : Nat} {start finish : ℚ} {initial : List (String × State)}
    {phases : List Stage} (clocks : ClockChain start finish phases)
    (carried : StateChain n initial phases) {a b : Stage} (leftMember : a ∈ phases)
    (rightMember : b ∈ phases) (name : String) (left right : Segment) (point : Fin n → ℝ)
    (age : ℝ) (leftTime : a.Contains age) (rightTime : b.Contains age)
    (leftLaw : a.segments.lookup name = some left) (rightLaw : b.segments.lookup name = some right) :
    a.sample left point age = b.sample right point age := by
  induction phases generalizing start initial with
  | nil => cases leftMember
  | cons head rest ih =>
    change start = head.start ∧ head.start < head.finish ∧ ClockChain head.finish finish rest at clocks
    change head.incoming = initial ∧ StateChain n (head.outgoing n) rest at carried
    rcases List.mem_cons.mp leftMember with rfl | leftTail
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · rw [leftLaw] at rightLaw
        cases rightLaw
        rfl
      · exact head_tail_samples clocks.2.2 carried.2 rightTail name left right point age
          leftTime rightTime leftLaw rightLaw
    · rcases List.mem_cons.mp rightMember with rfl | rightTail
      · exact (head_tail_samples clocks.2.2 carried.2 leftTail name right left point age
          rightTime leftTime rightLaw leftLaw).symm
      · exact ih clocks.2.2 carried.2 leftTail rightTail

theorem Trajectory.samples_agree (t : Trajectory) {a b : Stage} (leftMember : a ∈ t.stages)
    (rightMember : b ∈ t.stages) (name : String) (left right : Segment)
    (point : Fin t.dimension → ℝ) (age : ℝ) (leftTime : a.Contains age)
    (rightTime : b.Contains age) (leftLaw : a.segments.lookup name = some left)
    (rightLaw : b.segments.lookup name = some right) :
    a.sample left point age = b.sample right point age :=
  overlapping_samples t.clockChain t.stateChain leftMember rightMember name left right point age
    leftTime rightTime leftLaw rightLaw

/-- A physical value at a particular age uses a registered stage and state. -/
def Trajectory.ValueAt (t : Trajectory) (name : String) (point : Fin t.dimension → ℝ)
    (age value : ℝ) : Prop :=
  ∃ stage ∈ t.stages, ∃ law, stage.segments.lookup name = some law ∧
    stage.Contains age ∧ stage.sample law point age = value

theorem Trajectory.value_exists (t : Trajectory) (name : String) (point : Fin t.dimension → ℝ)
    (age : ℝ) (registered : t.initial.lookup name ≠ none)
    (lo : (t.start : ℝ) ≤ age) (hi : age ≤ (t.finish : ℝ)) :
    ∃ value, t.ValueAt name point age value := by
  obtain ⟨stage, member, bounds⟩ :=
    StagedContinuousOriginals.stage_covers t age lo hi
  obtain ⟨law, found⟩ := t.segment_available member name registered
  exact ⟨_, stage, member, law, found, bounds, rfl⟩

theorem Trajectory.value_unique (t : Trajectory) {name : String} {point : Fin t.dimension → ℝ}
    {age a b : ℝ} (left : t.ValueAt name point age a) (right : t.ValueAt name point age b) : a = b := by
  obtain ⟨first, foundFirst, firstLaw, lawFirst, timeFirst, rfl⟩ := left
  obtain ⟨next, foundNext, nextLaw, lawNext, timeNext, rfl⟩ := right
  exact t.samples_agree foundFirst foundNext name firstLaw nextLaw point age
    timeFirst timeNext lawFirst lawNext

#print axioms Trajectory.value_exists
#print axioms Trajectory.value_unique
end SciCert.Statistics.StagedContinuousOriginals
