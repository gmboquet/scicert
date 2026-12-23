import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-! Exact one-sided inversion for a fixed-size sample without replacement.
A count outcome is the number of marked units in the sample. Its multiplicity
is the number of ways to choose the marked and unmarked portions. -/
namespace SciCert.Statistics.FiniteSamplingConfidence

open Finset
open scoped BigOperators

/-- Use descending factorials for kernel reduction, with a cheap out-of-support case. -/
def fastChoose (N k : Nat) : Nat :=
  if k ≤ N then Nat.fast_choose N (min k (N-k)) else 0

theorem fastChoose_eq_choose (N k : Nat) : fastChoose N k = N.choose k := by
  unfold fastChoose
  split
  next hk =>
    rw [← Nat.choose_eq_fast_choose]
    by_cases h : k ≤ N-k
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), Nat.choose_symm hk]
  next hk => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def mass (N K n x : Nat) : Nat := fastChoose K x * fastChoose (N-K) (n-x)

def total (N n : Nat) : Nat := fastChoose N n

theorem mass_eq_choose (N K n x : Nat) :
    mass N K n x = K.choose x * (N-K).choose (n-x) := by simp [mass, fastChoose_eq_choose]

theorem total_eq_choose (N n : Nat) : total N n = N.choose n := fastChoose_eq_choose _ _

def eventCount (N K n : Nat) (p : Nat → Bool) : Nat :=
  ∑ x ∈ range (n+1), if p x then mass N K n x else 0

def tail (N K n x : Nat) : Rat :=
  (eventCount N K n (fun y => decide (x ≤ y)) : Rat) / total N n

/-- First retained count in [start,start+fuel), or start+fuel when the set is empty.
Stopping on strict inequality rejects a tail equal to the registered test level. -/
private def firstRetained (retain : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel+1 => if retain start then start else firstRetained retain (start+1) fuel

def lowerCount (N n x : Nat) (alpha : Rat) : Nat :=
  firstRetained (fun k => decide (alpha < tail N k n x)) 0 (N+1)

private theorem firstRetained_ge (retain : Nat → Bool) (start fuel : Nat) :
    start ≤ firstRetained retain start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    simp only [firstRetained]
    split
    · exact le_rfl
    · exact Nat.le_trans (by omega : start ≤ start+1) (ih _)

private theorem below_first (retain : Nat → Bool) (start fuel k : Nat)
    (lo : start ≤ k) (hi : k < start+fuel) :
    k < firstRetained retain start fuel ↔ ∀ j, start ≤ j → j ≤ k → retain j = false := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [firstRetained]
    split
    next h =>
      constructor
      · omega
      · intro hall
        have := hall start le_rfl lo
        simp_all
    next h =>
      have hfalse : retain start = false := by simpa using h
      by_cases heq : start = k
      · subst k
        exact ⟨fun _ j h₁ h₂ => (le_antisymm h₁ h₂) ▸ hfalse,
               fun _ => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (firstRetained_ge ..)⟩
      · rw [ih (start+1) (by omega) (by omega)]
        constructor
        · intro hall j hj hjk
          by_cases hj' : j = start
          · simpa [hj'] using hfalse
          · exact hall j (by omega) hjk
        · intro hall j hj hjk
          exact hall j (by omega) hjk

/-- Every count strictly below the reported limit was rejected, including exact ties.
Conversely the reported limit is the first count whose tail strictly exceeds the level. -/
theorem lowerCount_spec {N n x k : Nat} (hk : k ≤ N) (alpha : Rat) :
    k < lowerCount N n x alpha ↔ ∀ j ≤ k, tail N j n x ≤ alpha := by
  unfold lowerCount
  rw [below_first _ _ _ _ (Nat.zero_le _) (by omega)]
  simp

/-- A tail above the number of marked units is impossible. -/
theorem tail_impossible {N K n x : Nat} (h : K < x) : tail N K n x = 0 := by
  have zero : eventCount N K n (fun y => decide (x ≤ y)) = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases hy : x ≤ y
    · simp [hy, mass_eq_choose, Nat.choose_eq_zero_of_lt (h.trans_le hy)]
    · simp [hy]
  simp [tail, zero]

theorem observed_le_lower {N n x : Nat} {alpha : Rat} (hx : x ≤ N) (ha : 0 ≤ alpha) :
    x ≤ lowerCount N n x alpha := by
  by_contra! low
  let k := lowerCount N n x alpha
  have hk : k ≤ N := (Nat.le_of_lt low).trans hx
  have impossible := (lowerCount_spec (n := n) (x := x) hk alpha).mpr (by
    intro j hj
    rw [tail_impossible (lt_of_le_of_lt hj low)]
    exact ha)
  exact Nat.lt_irrefl _ impossible

/-- If every population unit is marked, every possible draw has count exactly n. -/
theorem tail_all {N n x : Nat} (hn : n ≤ N) (hx : x ≤ n) : tail N N n x = 1 := by
  have atN : eventCount N N n (fun y => decide (x ≤ y)) = total N n := by
    unfold eventCount
    rw [Finset.sum_eq_single n]
    · simp [hx, mass_eq_choose, total_eq_choose]
    · intro y hy hne
      have hsub : 0 < n-y := by have := Finset.mem_range.mp hy; omega
      have hz := Nat.choose_eq_zero_of_lt hsub
      simp [mass_eq_choose, hz]
    · simp
  have hpos : 0 < total N n := by rw [total_eq_choose]; exact Nat.choose_pos hn
  unfold tail
  rw [atN, div_self]
  exact ne_of_gt (Nat.cast_pos.mpr hpos)

/-- Every valid observation at a level below one has a retained population count.
The selected count itself is retained, and all smaller counts were rejected. -/
theorem first_retained {N n x : Nat} {alpha : Rat} (hn : n ≤ N) (hx : x ≤ n) (ha : alpha < 1) :
    lowerCount N n x alpha ≤ N ∧ alpha < tail N (lowerCount N n x alpha) n x ∧
      ∀ j < lowerCount N n x alpha, tail N j n x ≤ alpha := by
  let L := lowerCount N n x alpha
  have hL : L ≤ N := by
    by_contra! h
    have impossible := (lowerCount_spec (k := N) (le_refl _) alpha).mp h N le_rfl
    rw [tail_all hn hx] at impossible
    exact ha.not_ge impossible
  have prev : ∀ j < L, tail N j n x ≤ alpha := by
    intro j hj
    exact (lowerCount_spec (by omega : j ≤ N) alpha).mp hj j le_rfl
  refine ⟨hL, ?_, prev⟩
  by_contra! rejected
  have impossible := (lowerCount_spec hL alpha).mpr (by
    intro j hj
    rcases lt_or_eq_of_le hj with h | rfl
    · exact prev j h
    · exact rejected)
  exact Nat.lt_irrefl _ impossible

def noncoverage (N K n : Nat) (alpha : Rat) : Rat :=
  (eventCount N K n (fun x => decide (K < lowerCount N n x alpha)) : Rat) / total N n

/-- The failure set is contained in the upper tail starting at its smallest outcome.
Inverting the tests ensures that this tail has mass at most alpha. -/
theorem coverage {N K n : Nat} {alpha : Rat} (hK : K ≤ N) (hn : n ≤ N) (ha : 0 ≤ alpha) :
    noncoverage N K n alpha ≤ alpha := by
  let bad := (range (n+1)).filter (fun x => K < lowerCount N n x alpha)
  by_cases h : bad.Nonempty
  · let b := bad.min' h
    have hb : b ∈ bad := bad.min'_mem h
    have cutoff := (lowerCount_spec hK alpha).mp (mem_filter.mp hb).2 K le_rfl
    have count : eventCount N K n (fun x => decide (K < lowerCount N n x alpha)) ≤
        eventCount N K n (fun x => decide (b ≤ x)) := by
      unfold eventCount
      apply sum_le_sum
      intro i hi
      by_cases fail : K < lowerCount N n i alpha
      · have bound : b ≤ i := bad.min'_le _ (mem_filter.mpr ⟨hi, fail⟩)
        simp [fail, bound]
      · simp [fail]
    have positive : 0 < total N n := by rw [total_eq_choose]; exact Nat.choose_pos hn
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_pos.mpr positive).le).trans cutoff
  · have count : eventCount N K n (fun x => decide (K < lowerCount N n x alpha)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have : ¬ K < lowerCount N n i alpha := fun f => h ⟨i, mem_filter.mpr ⟨hi, f⟩⟩
      simp [this]
    simpa [noncoverage, count] using ha

end SciCert.Statistics.FiniteSamplingConfidence

#print axioms SciCert.Statistics.FiniteSamplingConfidence.mass_eq_choose
#print axioms SciCert.Statistics.FiniteSamplingConfidence.total_eq_choose
#print axioms SciCert.Statistics.FiniteSamplingConfidence.first_retained
#print axioms SciCert.Statistics.FiniteSamplingConfidence.lowerCount_spec
#print axioms SciCert.Statistics.FiniteSamplingConfidence.coverage
