import SciCert.Scientific.CompartmentTrajectory
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/- Exact finite-memory reduction of a two-compartment, discrete-time system.
   A pair uses the order (selected retained compartment, other compartment). -/
namespace SciCert.CompartmentErrorBound

open SciCert.CompartmentTrajectory
abbrev Pair := Rat × Rat

structure System where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  h : Rat

abbrev PairLE (x y : Pair) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
abbrev Positive (m : System) := 0 ≤ m.a ∧ 0 ≤ m.b ∧ 0 ≤ m.c ∧ 0 ≤ m.d ∧ 0 ≤ m.h

def systemOf (d : Domain) (r : Nat) : System :=
  let z := 1-r
  let coeff := fun i j => ((d.transition.getD i []).getD j 0)
  ⟨coeff r r, coeff r z, coeff z r, coeff z z, d.step⟩

structure Bounds where
  low : Pair
  high : Pair

def boxOf (r : Nat) (box : Box) : Bounds :=
  let retained := box.getD r (0,0)
  let hidden := box.getD (1-r) (0,0)
  ⟨(retained.1,hidden.1),(retained.2,hidden.2)⟩

abbrev InBox (b : Bounds) (x : Pair) := PairLE b.low x ∧ PairLE x b.high

def fullStep (m : System) (x u : Pair) : Pair :=
  (m.a*x.1 + m.b*x.2 + m.h*u.1, m.c*x.1 + m.d*x.2 + m.h*u.2)

structure Reduced where
  y : Rat
  queue : List Rat

def reducedInitial (memory : Nat) (x : Pair) : Reduced :=
  ⟨x.1, [x.2].take memory⟩

/-- The youngest cohort contains new inflow and transfers from the retained
    compartment. Each older cohort retains its hidden-to-hidden survival. -/
def entries (m : System) (s : Reduced) (u : Pair) : List Rat :=
  (m.c*s.y + m.h*u.2) :: s.queue.map (m.d * ·)

def reducedStep (m : System) (memory : Nat) (s : Reduced) (u : Pair) : Reduced :=
  ⟨m.a*s.y + m.b*s.queue.sum + m.h*u.1, (entries m s u).take memory⟩

/-- Compare the explicit full and reduced systems using the same rates and
    initial inventories. Includes the initial knot and the final knot. -/
def AtKnots (m : System) (memory : Nat) (tol : Rat) :
    Pair → Reduced → List Pair → Prop
  | x, s, [] => |x.1-s.y| ≤ tol
  | x, s, u::us => |x.1-s.y| ≤ tol ∧ AtKnots m memory tol (fullStep m x u) (reducedStep m memory s u) us

def UniformBound (d : Domain) (retained memory : Nat) (tolerance : Rat) : Prop :=
  ∀ (initial : Pair) (rates : List Pair),
    InBox (boxOf retained d.initial) initial →
    List.Forall₂ InBox (d.schedule.map (boxOf retained)) rates →
    AtKnots (systemOf d retained) memory tolerance initial (reducedInitial memory initial) rates

/- The discarded hidden stock and the retained error evolve as a positive
   linear system driven by the surviving cohorts which were just truncated.
   This representation preserves common-input cancellation in the comparison. -/
/-- Select coordinates from the original ordered domain. -/
def coordinates (r : Nat) (xs : List Rat) : Pair := (xs.getD r 0, xs.getD (1-r) 0)

private theorem two {α : Type} (xs : List α) (size : xs.length = 2) :
    ∃ a b, xs = [a,b] := by
  match xs with
  | [a,b] => exact ⟨a,b,rfl⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at size

/-- The two-component formula is the original full-matrix advance under
    coordinate selection, including when the second component is retained. -/
theorem fullStep_advance (d : Domain) (r : Nat) (valid : d.WellFormed) (dim : d.initial.length = 2)
    (selected : r < 2) (x u : List Rat) (hx : x.length = 2) (hu : u.length = 2) :
    fullStep (systemOf d r) (coordinates r x) (coordinates r u) = coordinates r (advance d x u) := by
  rcases valid with ⟨_,_,_,_,_,height,rows,_,_⟩
  obtain ⟨row₁,row₂,hm⟩ := two _ (height.trans dim)
  have h₁ := (rows row₁ (by simp [hm])).1.trans dim
  have h₂ := (rows row₂ (by simp [hm])).1.trans dim
  obtain ⟨a,b,ha⟩ := two _ h₁
  obtain ⟨c,e,hc⟩ := two _ h₂
  obtain ⟨x₁,x₂,hx⟩ := two _ hx
  obtain ⟨u₁,u₂,hu⟩ := two _ hu
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl <;>
    simp [systemOf, fullStep, coordinates, advance, hm, ha, hc, hx, hu, List.getD, List.zipWith, add_comm]

private structure Aug where
  red : Reduced
  gap : Rat
  lost : Rat

private def liftedInitial (memory : Nat) (x : Pair) : Aug :=
  ⟨reducedInitial memory x, 0, ([x.2].drop memory).sum⟩

private def liftedStep (m : System) (memory : Nat) (s : Aug) (u : Pair) : Aug :=
  ⟨reducedStep m memory s.red u,
   m.a*s.gap + m.b*s.lost,
   m.c*s.gap + m.d*s.lost + ((entries m s.red u).drop memory).sum⟩

private def represented (s : Aug) : Pair := (s.red.y+s.gap, s.red.queue.sum+s.lost)

private theorem split_sum (n : Nat) (xs : List Rat) :
    (xs.take n).sum + (xs.drop n).sum = xs.sum := by
  rw [← List.sum_append, List.take_append_drop]

private theorem mul_sum (d : Rat) (xs : List Rat) : (xs.map (d * ·)).sum = d*xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private theorem initial_rep (n : Nat) (x : Pair) : represented (liftedInitial n x) = x := by
  apply Prod.ext
  · simp [represented, liftedInitial, reducedInitial]
  · change ([x.2].take n).sum + ([x.2].drop n).sum = x.2
    rw [split_sum]; simp

private theorem step_rep (m : System) (n : Nat) (s : Aug) (u : Pair) :
    represented (liftedStep m n s u) = fullStep m (represented s) u := by
  apply Prod.ext
  · change (m.a*s.red.y + m.b*s.red.queue.sum + m.h*u.1) + (m.a*s.gap+m.b*s.lost) = _
    unfold fullStep represented
    dsimp only
    ring
  · change ((entries m s.red u).take n).sum +
      (m.c*s.gap + m.d*s.lost + ((entries m s.red u).drop n).sum) = _
    rw [add_comm (m.c*s.gap + m.d*s.lost), ← add_assoc, split_sum]
    simp only [entries, List.sum_cons, mul_sum, fullStep, represented]
    ring

private abbrev Ordered (s t : Aug) :=
  s.red.y ≤ t.red.y ∧ List.Forall₂ (· ≤ ·) s.red.queue t.red.queue ∧ s.gap ≤ t.gap ∧ s.lost ≤ t.lost

private theorem sum_mono {xs ys : List Rat} (order : List.Forall₂ (· ≤ ·) xs ys) : xs.sum ≤ ys.sum := by
  induction order with
  | nil => exact le_refl _
  | cons h _ ih => exact add_le_add h ih

private theorem mul_mono {k : Rat} (hk : 0 ≤ k) {xs ys : List Rat}
    (order : List.Forall₂ (· ≤ ·) xs ys) : List.Forall₂ (· ≤ ·) (xs.map (k*·)) (ys.map (k*·)) := by
  induction order with
  | nil => exact .nil
  | cons h _ ih => exact .cons (mul_le_mul_of_nonneg_left h hk) ih

private theorem initial_order {x y : Pair} (h : PairLE x y) (memory : Nat) :
    Ordered (liftedInitial memory x) (liftedInitial memory y) := by
  have hz : List.Forall₂ (· ≤ ·) [x.2] [y.2] := .cons h.2 .nil
  exact ⟨h.1, List.forall₂_take memory hz, le_refl _, sum_mono (List.forall₂_drop memory hz)⟩

private theorem step_order {m : System} (hm : Positive m) (memory : Nat) {s t : Aug}
    (order : Ordered s t) {u v : Pair} (flow : PairLE u v) :
    Ordered (liftedStep m memory s u) (liftedStep m memory t v) := by
  rcases hm with ⟨ha,hb,hc,hd,hh⟩
  rcases order with ⟨hy,hq,he,hz⟩
  have en : List.Forall₂ (· ≤ ·) (entries m s.red u) (entries m t.red v) :=
    .cons (add_le_add (mul_le_mul_of_nonneg_left hy hc) (mul_le_mul_of_nonneg_left flow.2 hh)) (mul_mono hd hq)
  exact ⟨add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left (sum_mono hq) hb))
           (mul_le_mul_of_nonneg_left flow.1 hh),
         List.forall₂_take memory en,
         add_le_add (mul_le_mul_of_nonneg_left he ha) (mul_le_mul_of_nonneg_left hz hb),
         add_le_add (add_le_add (mul_le_mul_of_nonneg_left he hc) (mul_le_mul_of_nonneg_left hz hd))
           (sum_mono (List.forall₂_drop memory en))⟩

private def boundRun (m : System) (n : Nat) (tol : Rat) : List Bounds → Aug → Aug → Bool
  | [], lo, hi => decide (-tol ≤ lo.gap ∧ hi.gap ≤ tol)
  | b::bs, lo, hi => decide (-tol ≤ lo.gap ∧ hi.gap ≤ tol) &&
      boundRun m n tol bs (liftedStep m n lo b.low) (liftedStep m n hi b.high)

private theorem here {s lo hi : Aug} {tol : Rat} (a : Ordered lo s) (b : Ordered s hi)
    (bounds : -tol ≤ lo.gap ∧ hi.gap ≤ tol) : |(represented s).1 - s.red.y| ≤ tol := by
  have h : |s.gap| ≤ tol := abs_le.mpr ⟨le_trans bounds.1 a.2.2.1, le_trans b.2.2.1 bounds.2⟩
  simpa [represented] using h

private theorem run_sound {m : System} (hm : Positive m) (n : Nat) (tol : Rat) {boxes : List Bounds} {us : List Pair}
    (inputs : List.Forall₂ InBox boxes us) : ∀ {s lo hi : Aug}, Ordered lo s → Ordered s hi →
    boundRun m n tol boxes lo hi = true → AtKnots m n tol (represented s) s.red us := by
  induction inputs with
  | nil =>
    intro s lo hi h₁ h₂ ok
    exact here h₁ h₂ (of_decide_eq_true ok)
  | @cons b u bs us member _ ih =>
    intro s lo hi h₁ h₂ ok
    simp only [boundRun, Bool.and_eq_true] at ok
    obtain ⟨now, rest⟩ := ok
    refine ⟨here h₁ h₂ (of_decide_eq_true now), ?_⟩
    have future := ih (step_order hm n h₁ member.1) (step_order hm n h₂ member.2) rest
    rw [step_rep] at future
    exact future

def check (d : Domain) (retained memory : Nat) (tolerance : Rat) : Bool :=
  let m := systemOf d retained
  let b := boxOf retained d.initial
  decide (d.WellFormed ∧ d.initial.length = 2 ∧ retained < 2 ∧ 0 ≤ tolerance ∧
          d.finish = d.start + (d.schedule.length : Rat)*d.step ∧ Positive m) &&
  boundRun m memory tolerance (d.schedule.map (boxOf retained))
    (liftedInitial memory b.low) (liftedInitial memory b.high)

theorem checked_uniform (d : Domain) (retained memory : Nat) (tolerance : Rat)
    (accepted : check d retained memory tolerance = true) : UniformBound d retained memory tolerance := by
  simp only [check, Bool.and_eq_true] at accepted
  obtain ⟨well, run⟩ := accepted
  have hm := (of_decide_eq_true well).2.2.2.2.2
  intro x us hx hus
  have h := run_sound hm memory tolerance hus (initial_order hx.1 memory) (initial_order hx.2 memory) run
  rw [initial_rep] at h
  exact h

/-- Compare the reduced forecast to the stored, original-coordinate state
    at every knot of a trajectory admitted by the original domain semantics. -/
def StoredAtKnots (m : System) (r n : Nat) (tol : Rat) :
    List Rat → Reduced → List Move → Prop
  | x, s, [] => |(coordinates r x).1 - s.y| ≤ tol
  | x, s, move :: rest => |(coordinates r x).1 - s.y| ≤ tol ∧
      StoredAtKnots m r n tol move.state (reducedStep m n s (coordinates r move.rate)) rest

def OriginalTrajectoryBound (d : Domain) (r n : Nat) (tol : Rat) : Prop :=
  ∀ t : Trajectory, d.Realizes t → StoredAtKnots (systemOf d r) r n tol t.initial
      (reducedInitial n (coordinates r t.initial)) t.moves

private theorem box_link (r : Nat) (selected : r < 2) {xs : List Rat} {b : Box}
    (dim : b.length = 2) (inBox : Belongs xs b) : InBox (boxOf r b) (coordinates r xs) := by
  obtain ⟨u,v,rfl⟩ := two b dim
  obtain ⟨x,y,rfl⟩ := two xs (inBox.1.trans dim)
  have h₁ := inBox.2 (u,x) (by simp)
  have h₂ := inBox.2 (v,y) (by simp)
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl <;>
    simp_all [InBox, PairLE, coordinates, boxOf, List.getD]

private theorem allowed_rates (d : Domain) (r : Nat) (selected : r < 2) :
    ∀ (bs : List Box) (x : List Rat) (moves : List Move),
    (∀ b ∈ bs, b.length = 2) → Follows d bs x moves →
    List.Forall₂ InBox (bs.map (boxOf r)) (moves.map fun mv => coordinates r mv.rate)
  | [], _, [], _, _ => .nil
  | [], _, _::_, _, follows => False.elim follows
  | _::_, _, [], _, follows => False.elim follows
  | b::bs, _, mv::ms, dims, follows =>
    .cons (box_link r selected (dims b (by simp)) follows.1)
      (allowed_rates d r selected bs mv.state ms (fun b hb => dims b (List.mem_cons_of_mem _ hb)) follows.2.2.2)

private theorem stored_link (d : Domain) (r n : Nat) (tol : Rat) (well : d.WellFormed)
    (dim : d.initial.length = 2) (selected : r < 2) :
    ∀ (bs : List Box) (x : List Rat) (s : Reduced) (moves : List Move),
    (∀ b ∈ bs, b.length = 2) → x.length = 2 → Follows d bs x moves →
    AtKnots (systemOf d r) n tol (coordinates r x) s (moves.map fun mv => coordinates r mv.rate) →
    StoredAtKnots (systemOf d r) r n tol x s moves
  | [], _, _, [], _, _, _, h => h
  | [], _, _, _::_, _, _, follows, _ => False.elim follows
  | _::_, _, _, [], _, _, follows, _ => False.elim follows
  | b::bs, x, s, mv::ms, dims, size, follows, h => by
    have rateSize := follows.1.1.trans (dims b (by simp))
    have stateEq := fullStep_advance d r well dim selected x mv.rate size rateSize
    rw [← follows.2.1] at stateEq
    refine ⟨h.1, stored_link d r n tol well dim selected bs mv.state
      (reducedStep (systemOf d r) n s (coordinates r mv.rate)) ms
      (fun b hb => dims b (List.mem_cons_of_mem _ hb)) (follows.2.2.1.1.trans dim) follows.2.2.2 ?_⟩
    rw [← stateEq]
    exact h.2

theorem checked_original_trajectory (d : Domain) (retained memory : Nat) (tolerance : Rat)
    (accepted : check d retained memory tolerance = true) : OriginalTrajectoryBound d retained memory tolerance := by
  have uniform := checked_uniform d retained memory tolerance accepted
  simp only [check, Bool.and_eq_true] at accepted
  obtain ⟨well, dim, selected, _, _, _⟩ := of_decide_eq_true accepted.1
  have dims : ∀ b ∈ d.schedule, b.length = 2 := by
    intro b hb
    obtain ⟨stage, hs, repeated⟩ := List.mem_flatMap.mp hb
    have equal := (List.mem_replicate.mp repeated).2
    rw [equal]
    exact ((well.2.2.2.2.2.2.2.2 stage hs).2.1).trans dim
  intro t h
  obtain ⟨_, hinit, hstate, _, follows⟩ := h
  have rates := allowed_rates d retained selected d.schedule t.initial t.moves dims follows
  exact stored_link d retained memory tolerance well dim selected d.schedule t.initial _ t.moves dims
    (hstate.1.trans dim) follows (uniform _ _ (box_link retained selected dim hinit) rates)

end SciCert.CompartmentErrorBound
