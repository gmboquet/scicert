import SciCert.Scientific.CompartmentTrajectory
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Forall2
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Abel

/- Finite-memory reduction for nonnegative discrete compartment networks.
   Coordinates retain the order of the original domain; hidden cohorts
   include every compartment outside the requested retained set. -/
namespace SciCert.NetworkMemoryBound

open SciCert.CompartmentTrajectory

abbrev Vec := Nat → Rat

def view (xs : List Rat) : Vec := fun i => xs.getD i 0

private def dot : List Rat → Vec → Rat
  | [], _ => 0
  | a :: as, x => a * x 0 + dot as (fun i => x (i+1))

def transfer (d : Domain) (x : Vec) : Vec := fun i => dot (d.transition.getD i []) x
def flow (d : Domain) (u : Vec) : Vec := fun i => d.step * u i
def fullStep (d : Domain) (x u : Vec) : Vec := transfer d x + flow d u

def keep (r : List Nat) (x : Vec) : Vec := fun i => if i ∈ r then x i else 0
def hidden (r : List Nat) (x : Vec) : Vec := fun i => if i ∈ r then 0 else x i

private theorem split (r : List Nat) (x : Vec) : keep r x + hidden r x = x := by
  funext i
  by_cases h : i ∈ r <;> simp [keep, hidden, h]

private theorem hidden_add (r : List Nat) (x y : Vec) :
    hidden r (x+y) = hidden r x + hidden r y := by
  funext i
  by_cases h : i ∈ r <;> simp [hidden,h]

private theorem transfer_add (d : Domain) (x y : Vec) :
    transfer d (x+y) = transfer d x + transfer d y := by
  have linear (row : List Rat) : ∀ a b : Vec, dot row (a+b) = dot row a + dot row b := by
    induction row with
    | nil => simp [dot]
    | cons c cs ih =>
      intro a b
      have tail := ih (fun i => a (i+1)) (fun i => b (i+1))
      simp only [dot, Pi.add_apply, mul_add] at *
      change dot cs (fun i => a (i+1) + b (i+1)) = _ at tail
      rw [tail]
      abel
  funext i
  exact linear _ _ _

private theorem transfer_zero (d : Domain) : transfer d 0 = 0 := by
  have h := transfer_add d (0 : Vec) 0
  rw [add_zero] at h
  exact (add_left_cancel (a := transfer d 0) (show transfer d 0 + 0 = transfer d 0 + transfer d 0 by
    rw [add_zero]; exact h)).symm

private theorem hidden_zero (r : List Nat) : hidden r 0 = 0 := by
  funext i
  simp [hidden]

/-- Cohort entries store a vector whose hidden projection is the surviving
    stock. The retained coordinates of a cohort have no effect on the model. -/
structure Reduced where
  y : Vec
  cohorts : List Vec

def stock (r : List Nat) (qs : List Vec) : Vec := (qs.map (hidden r)).sum

def reducedInitial (r : List Nat) (memory : Nat) (x : Vec) : Reduced :=
  ⟨keep r x, [x].take memory⟩

def entries (d : Domain) (r : List Nat) (s : Reduced) (u : Vec) : List Vec :=
  fullStep d s.y u :: s.cohorts.map (fun q => transfer d (hidden r q))

def reducedStep (d : Domain) (r : List Nat) (memory : Nat) (s : Reduced) (u : Vec) : Reduced :=
  ⟨keep r (fullStep d (s.y + stock r s.cohorts) u), (entries d r s u).take memory⟩

private structure Aug where
  red : Reduced
  gap : Vec

private def init (r : List Nat) (n : Nat) (x : Vec) : Aug :=
  ⟨reducedInitial r n x, stock r ([x].drop n)⟩

private def step (d : Domain) (r : List Nat) (n : Nat) (s : Aug) (u : Vec) : Aug :=
  ⟨reducedStep d r n s.red u, transfer d s.gap + stock r ((entries d r s.red u).drop n)⟩

private def represented (r : List Nat) (s : Aug) : Vec := s.red.y + stock r s.red.cohorts + s.gap

private theorem split_stock (r : List Nat) (n : Nat) (qs : List Vec) :
    stock r (qs.take n) + stock r (qs.drop n) = stock r qs := by
  simp only [stock, ← List.sum_append, ← List.map_append, List.take_append_drop]

private theorem init_rep (r : List Nat) (n : Nat) (x : Vec) : represented r (init r n x) = x := by
  change keep r x + stock r ([x].take n) + stock r ([x].drop n) = x
  rw [add_assoc, split_stock]
  simpa [stock] using split r x

private theorem all_survivors (d : Domain) (r : List Nat) (qs : List Vec) :
    stock r (qs.map (fun q => transfer d (hidden r q))) = hidden r (transfer d (stock r qs)) := by
  induction qs with
  | nil => simp [stock, transfer_zero, hidden_zero]
  | cons q qs ih =>
    change hidden r (transfer d (hidden r q)) + stock r (qs.map _) =
      hidden r (transfer d (hidden r q + stock r qs))
    rw [transfer_add, hidden_add, ih]

private theorem entries_stock (d : Domain) (r : List Nat) (s : Reduced) (u : Vec) :
    stock r (entries d r s u) = hidden r (fullStep d (s.y + stock r s.cohorts) u) := by
  change hidden r (fullStep d s.y u) + stock r (s.cohorts.map _) = _
  rw [all_survivors, ← hidden_add]
  unfold fullStep
  rw [transfer_add]
  congr 1
  abel

private theorem step_rep (d : Domain) (r : List Nat) (n : Nat) (s : Aug) (u : Vec) :
    represented r (step d r n s u) = fullStep d (represented r s) u := by
  let q := entries d r s.red u
  let v := fullStep d (s.red.y + stock r s.red.cohorts) u
  change keep r v + stock r (q.take n) + (transfer d s.gap + stock r (q.drop n)) = _
  calc
    _ = (keep r v + (stock r (q.take n) + stock r (q.drop n))) + transfer d s.gap := by abel
    _ = v + transfer d s.gap := by rw [split_stock, entries_stock, split]
    _ = _ := by dsimp only [v, represented, fullStep]; rw [transfer_add d (_ + _)]; abel

private abbrev VLE (x y : Vec) := ∀ i, x i ≤ y i
private abbrev Ordered (s t : Aug) := VLE s.red.y t.red.y ∧
  List.Forall₂ VLE s.red.cohorts t.red.cohorts ∧ VLE s.gap t.gap

private theorem add_le {x y v w : Vec} (h : VLE x y) (g : VLE v w) : VLE (x+v) (y+w) :=
  fun i => add_le_add (h i) (g i)

private theorem keep_le (r : List Nat) {x y : Vec} (h : VLE x y) : VLE (keep r x) (keep r y) := by
  intro i
  by_cases selected : i ∈ r <;> simp [keep, selected, h i]

private theorem hidden_le (r : List Nat) {x y : Vec} (h : VLE x y) : VLE (hidden r x) (hidden r y) := by
  intro i
  by_cases selected : i ∈ r <;> simp [hidden, selected, h i]

private theorem stock_le (r : List Nat) {xs ys : List Vec} (h : List.Forall₂ VLE xs ys) :
    VLE (stock r xs) (stock r ys) := by
  induction h with
  | nil => exact fun _ => le_refl _
  | cons h _ ih => exact add_le (hidden_le r h) ih

private theorem transfer_le {d : Domain} (well : d.WellFormed) {x y : Vec} (le : VLE x y) :
    VLE (transfer d x) (transfer d y) := by
  have weighted (row : List Rat) : (∀ c ∈ row, 0 ≤ c) → ∀ {a b : Vec}, VLE a b → dot row a ≤ dot row b := by
    induction row with
    | nil => intro _ _ _ _; exact le_refl _
    | cons c cs ih =>
      intro nonneg a b h
      exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (nonneg c (by simp)))
        (ih (fun v hv => nonneg v (List.mem_cons_of_mem _ hv)) (a := fun i => a (i+1))
          (b := fun i => b (i+1)) (fun i => h (i+1)))
  intro i
  apply weighted _ _ le
  by_cases h : i < d.transition.length
  · have member : d.transition.getD i [] ∈ d.transition := by
      simp [List.getD, List.getElem?_eq_getElem h]
    exact (well.2.2.2.2.2.2.1 _ member).2
  · simp [List.getD, List.getElem?_eq_none (by omega : d.transition.length ≤ i)]

private theorem full_le {d : Domain} (well : d.WellFormed) {x y u v : Vec}
    (state : VLE x y) (input : VLE u v) : VLE (fullStep d x u) (fullStep d y v) :=
  add_le (transfer_le well state) (fun i => mul_le_mul_of_nonneg_left (input i) (le_of_lt well.2.1))

private theorem init_le (r : List Nat) (n : Nat) {x y : Vec} (h : VLE x y) : Ordered (init r n x) (init r n y) := by
  have hs : List.Forall₂ VLE [x] [y] := .cons h .nil
  exact ⟨keep_le r h, List.forall₂_take n hs, stock_le r (List.forall₂_drop n hs)⟩

private theorem step_le {d : Domain} (well : d.WellFormed) (r : List Nat) (n : Nat)
    {s t : Aug} (h : Ordered s t) {u v : Vec} (inp : VLE u v) :
    Ordered (step d r n s u) (step d r n t v) := by
  have survivors {xs ys : List Vec} (hs : List.Forall₂ VLE xs ys) :
      List.Forall₂ VLE (xs.map (fun q => transfer d (hidden r q))) (ys.map (fun q => transfer d (hidden r q))) := by
    induction hs with
    | nil => exact .nil
    | cons hd _ ih => exact .cons (transfer_le well (hidden_le r hd)) ih
  have en : List.Forall₂ VLE (entries d r s.red u) (entries d r t.red v) :=
    .cons (full_le well h.1 inp) (survivors h.2.1)
  exact ⟨keep_le r (full_le well (add_le h.1 (stock_le r h.2.1)) inp), List.forall₂_take n en,
    add_le (transfer_le well h.2.2) (stock_le r (List.forall₂_drop n en))⟩

private def low (box : Box) : Vec := view (box.map Prod.fst)
private def high (box : Box) : Vec := view (box.map Prod.snd)

private theorem box_order {xs : List Rat} {b : Box} (bel : Belongs xs b) :
    VLE (low b) (view xs) ∧ VLE (view xs) (high b) := by
  induction b generalizing xs with
  | nil =>
    have hx := bel.1
    simp at hx
    subst xs
    exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  | cons p ps ih =>
    cases xs with
    | nil => have h := bel.1; simp at h
    | cons x xs =>
      have here := bel.2 (p,x) (by simp)
      have tail : Belongs xs ps := ⟨by simpa using bel.1, fun pair hp => bel.2 pair (by simp [hp])⟩
      obtain ⟨a,b⟩ := ih tail
      constructor
      · intro i
        cases i with
        | zero => exact here.1
        | succ i => exact a i
      · intro i
        cases i with
        | zero => exact here.2
        | succ i => exact b i

private def boundedRun (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) : List Box → Aug → Aug → Bool
  | [], lo, hi => decide (-tol ≤ lo.gap j ∧ hi.gap j ≤ tol)
  | b::bs, lo, hi => decide (-tol ≤ lo.gap j ∧ hi.gap j ≤ tol) &&
    boundedRun d r j n tol bs (step d r n lo (low b)) (step d r n hi (high b))

/-- The same original inputs are applied to the full transport network and to
    the reduced evolution. The claimed coordinate is an original compartment index. -/
def AtKnots (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) :
    Vec → Reduced → List (List Rat) → Prop
  | x, s, [] => |x j - s.y j| ≤ tol
  | x, s, u::us => |x j - s.y j| ≤ tol ∧
    AtKnots d r j n tol (fullStep d x (view u)) (reducedStep d r n s (view u)) us

def UniformBound (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) : Prop :=
  ∀ (x : List Rat) (us : List (List Rat)), Belongs x d.initial →
    List.Forall₂ (fun b u => Belongs u b) d.schedule us →
    AtKnots d r j n tol (view x) (reducedInitial r n (view x)) us

private theorem selected_stock (r : List Nat) {j : Nat} (selected : j ∈ r) (qs : List Vec) : stock r qs j = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change hidden r q j + stock r qs j = 0
    simp [hidden, selected, ih]

private theorem now_ok {r : List Nat} {j : Nat} (selected : j ∈ r) {tol : Rat} {s lo hi : Aug}
    (a : Ordered lo s) (b : Ordered s hi) (bound : -tol ≤ lo.gap j ∧ hi.gap j ≤ tol) :
    |represented r s j - s.red.y j| ≤ tol := by
  have h := abs_le.mpr ⟨(bound.1.trans (a.2.2 j)), ((b.2.2 j).trans bound.2)⟩
  simpa [represented, selected_stock r selected] using h

private theorem run_sound {d : Domain} (well : d.WellFormed) {r : List Nat} {j n : Nat} (selected : j ∈ r)
    {tol : Rat} {bs : List Box} {us : List (List Rat)} (inputs : List.Forall₂ (fun b u => Belongs u b) bs us) :
    ∀ {s lo hi : Aug}, Ordered lo s → Ordered s hi → boundedRun d r j n tol bs lo hi = true →
    AtKnots d r j n tol (represented r s) s.red us := by
  induction inputs with
  | nil =>
    intro s lo hi a b ok
    exact now_ok selected a b (of_decide_eq_true ok)
  | cons member _ ih =>
    intro s lo hi a b ok
    simp only [boundedRun, Bool.and_eq_true] at ok
    obtain ⟨a',b'⟩ := box_order member
    have next := ih (step_le well r n a a') (step_le well r n b b') ok.2
    rw [step_rep] at next
    exact ⟨now_ok selected a b (of_decide_eq_true ok.1), next⟩

def check (d : Domain) (r : List Nat) (target memory : Nat) (bound : Rat) : Bool :=
  decide (d.WellFormed ∧ r.Nodup ∧ (∀ i ∈ r, i < d.initial.length) ∧ target ∈ r ∧
     r.length < d.initial.length ∧ 0 ≤ bound ∧ d.finish = d.start + (d.schedule.length : Rat) * d.step) &&
  boundedRun d r target memory bound d.schedule (init r memory (low d.initial)) (init r memory (high d.initial))

theorem checked_uniform (d : Domain) (r : List Nat) (target memory : Nat) (bound : Rat)
    (accepted : check d r target memory bound = true) : UniformBound d r target memory bound := by
  simp only [check, Bool.and_eq_true] at accepted
  obtain ⟨wf,_,_,selected,_,_,_⟩ := of_decide_eq_true accepted.1
  intro x us member inputs
  obtain ⟨a,b⟩ := box_order member
  have h := run_sound wf selected inputs (init_le r memory a) (init_le r memory b) accepted.2
  rw [init_rep] at h
  exact h

private theorem original_dot (row xs : List Rat) :
    dot row (view xs) = (row.zipWith (· * ·) xs).sum := by
  induction row generalizing xs with
  | nil => simp [dot]
  | cons c cs ih =>
    cases xs with
    | nil =>
      change c * 0 + dot cs (view []) = 0
      simp [ih]
    | cons x xs =>
      change c*x + dot cs (view xs) = c*x + (cs.zipWith (· * ·) xs).sum
      rw [ih]

/-- The full vector evolution in this theorem is the original domain matrix
    update, including every hidden coordinate in its original order. -/
theorem fullStep_advance (d : Domain) (x u : List Rat) (size : u.length = d.transition.length) :
    fullStep d (view x) (view u) = view (advance d x u) := by
  have rows_view (rows : List (List Rat)) (rates : List Rat) (eq : rates.length = rows.length) :
      ∀ i, dot (rows.getD i []) (view x) + d.step * view rates i =
      view (rows.zipWith (fun row rate => (row.zipWith (· * ·) x).sum + d.step*rate) rates) i := by
    induction rows generalizing rates with
    | nil =>
      have hr : rates = [] := by simpa using eq
      subst rates
      intro i
      simp [List.getD, dot, view]
    | cons row rows ih =>
      cases rates with
      | nil => simp at eq
      | cons u us =>
        intro i
        cases i with
        | zero => exact congrArg (· + d.step*u) (original_dot row x)
        | succ i => exact ih us (by simpa using eq) i
  funext i
  exact rows_view _ _ size i

/-- Compare the reduced retained prediction with the original stored
    compartment, including the initial inventory and the final scheduled move. -/
def StoredAtKnots (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) :
    List Rat → Reduced → List Move → Prop
  | x, s, [] => |x.getD j 0 - s.y j| ≤ tol
  | x, s, mv :: ms => |x.getD j 0 - s.y j| ≤ tol ∧
    StoredAtKnots d r j n tol mv.state (reducedStep d r n s (view mv.rate)) ms

def OriginalTrajectoryBound (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) : Prop :=
  ∀ t : Trajectory, d.Realizes t →
    StoredAtKnots d r j n tol t.initial (reducedInitial r n (view t.initial)) t.moves

private theorem allowed_inputs (d : Domain) :
    ∀ (bs : List Box) (x : List Rat) (moves : List Move), Follows d bs x moves →
      List.Forall₂ (fun b u => Belongs u b) bs (moves.map Move.rate)
  | [], _, [], _ => .nil
  | [], _, _::_, follows => False.elim follows
  | _::_, _, [], follows => False.elim follows
  | _::bs, _, mv::ms, follows =>
    .cons follows.1 (allowed_inputs d bs mv.state ms follows.2.2.2)

private theorem stored_link (d : Domain) (r : List Nat) (j n : Nat) (tol : Rat) :
    ∀ (bs : List Box) (x : List Rat) (s : Reduced) (moves : List Move),
    (∀ b ∈ bs, b.length = d.transition.length) → Follows d bs x moves →
    AtKnots d r j n tol (view x) s (moves.map Move.rate) →
    StoredAtKnots d r j n tol x s moves
  | [], _, _, [], _, _, h => h
  | [], _, _, _::_, _, follows, _ => False.elim follows
  | _::_, _, _, [], _, follows, _ => False.elim follows
  | b::bs, _, s, mv::ms, dims, follows, h => by
    have next := h.2
    rw [fullStep_advance d _ _ (follows.1.1.trans (dims b (by simp))), ← follows.2.1] at next
    exact ⟨h.1, stored_link d r j n tol bs mv.state (reducedStep d r n s (view mv.rate)) ms
      (fun z hz => dims z (List.mem_cons_of_mem _ hz)) follows.2.2.2 next⟩

theorem checked_original_trajectory (d : Domain) (r : List Nat) (target memory : Nat) (bound : Rat)
    (accepted : check d r target memory bound = true) : OriginalTrajectoryBound d r target memory bound := by
  intro t realized
  obtain ⟨well, member, _, _, follows⟩ := realized
  have dims : ∀ b ∈ d.schedule, b.length = d.transition.length := by
    intro b hb
    obtain ⟨stage, hs, repeated⟩ := List.mem_flatMap.mp hb
    rw [(List.mem_replicate.mp repeated).2]
    exact (well.2.2.2.2.2.2.2.2 stage hs).2.1.trans well.2.2.2.2.2.1.symm
  have uniform := checked_uniform d r target memory bound accepted _ _ member
    (allowed_inputs d d.schedule t.initial t.moves follows)
  exact stored_link d r target memory bound _ _ _ _ dims follows uniform

end SciCert.NetworkMemoryBound
