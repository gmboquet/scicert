import SciCert.Statistics.FiniteSamplingConfidence
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SciCert.Statistics.UniformSubsetConfidence
open Finset

/-- Split every draw uniquely into its winning and nonwinning labelled blocks. -/
theorem count_exact {A : Type*} [DecidableEq A] (population winners : Finset A)
    (n x : Nat) (subset : winners ⊆ population) (hx : x ≤ n) :
    ((population.powersetCard n).filter (fun draw => (draw ∩ winners).card = x)).card =
      winners.card.choose x * (population.card - winners.card).choose (n - x) := by
  let splits := (winners.powersetCard x) ×ˢ ((population \ winners).powersetCard (n-x))
  have recover (a b : Finset A) (ha : a ⊆ winners) (hb : b ⊆ population \ winners) :
      (a ∪ b) ∩ winners = a ∧ (a ∪ b) \ winners = b := by
    constructor <;> ext i <;> simp only [mem_inter, mem_union, mem_sdiff]
    all_goals
      have left : i ∈ a → i ∈ winners := fun hi => ha hi
      have right : i ∈ b → i ∉ winners := fun hi => (mem_sdiff.mp (hb hi)).2
      grind
  calc
    _ = splits.card := by
      apply card_bij' (fun s _ => (s ∩ winners, s \ winners)) (fun pair _ => pair.1 ∪ pair.2)
      · intro s hs
        obtain ⟨hs, hits⟩ := mem_filter.mp hs
        obtain ⟨inside, size⟩ := mem_powersetCard.mp hs
        apply mem_product.mpr
        refine ⟨mem_powersetCard.mpr ⟨inter_subset_right, hits⟩, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
        · intro i hi
          exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp hi).1, (mem_sdiff.mp hi).2⟩
        · rw [card_sdiff, inter_comm, size, hits]
      · rintro ⟨a,b⟩ h
        obtain ⟨ha, hb⟩ := mem_product.mp h
        obtain ⟨ia, ca⟩ := mem_powersetCard.mp ha
        obtain ⟨ib, cb⟩ := mem_powersetCard.mp hb
        have disjoint : Disjoint a b := disjoint_left.mpr (fun i ha hb => (mem_sdiff.mp (ib hb)).2 (ia ha))
        apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨union_subset (ia.trans subset) (ib.trans sdiff_subset), ?_⟩, ?_⟩
        · rw [card_union_of_disjoint disjoint, ca, cb]; omega
        · rw [(recover a b ia ib).1, ca]
      · intro s _
        ext i
        simp only [mem_union, mem_inter, mem_sdiff]
        grind
      · rintro ⟨a,b⟩ h
        obtain ⟨ha, hb⟩ := mem_product.mp h
        obtain ⟨left, right⟩ := recover a b (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1
        exact Prod.ext left right
    _ = _ := by simp [splits, card_sdiff_of_subset subset]


/-- Count any event on the observed number of winners by partitioning all possible draws. -/
theorem count_by_wins {A : Type*} [DecidableEq A] (population winners : Finset A)
    (n : Nat) (event : Nat → Bool) (subset : winners ⊆ population) :
    ((population.powersetCard n).filter (fun draw => event (draw ∩ winners).card)).card =
      ∑ x ∈ range (n+1), if event x then
        winners.card.choose x * (population.card - winners.card).choose (n-x) else 0 := by
  let draws := population.powersetCard n
  let count := fun d : Finset A => (d ∩ winners).card
  let hits := (range (n+1)).filter (fun x => event x)
  have eq_event : draws.filter (fun d => event (count d)) = draws.filter (fun d => count d ∈ hits) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, he⟩
      have bound : count d ≤ n := (card_le_card (inter_subset_left : d ∩ winners ⊆ d)).trans
        (mem_powersetCard.mp hd).2.le
      exact ⟨hd, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩⟩
    · rintro ⟨hd, hm⟩
      exact ⟨hd, (mem_filter.mp hm).2⟩
  change (draws.filter (fun d => event (count d))).card = _
  rw [eq_event, ← sum_card_fiberwise_eq_card_filter draws hits count]
  unfold hits
  rw [sum_filter]
  apply sum_congr rfl
  intro x hx
  split_ifs <;> try rfl
  exact count_exact population winners n x subset (by have := mem_range.mp hx; omega)

open FiniteSamplingConfidence

/-- Under equal-probability sampling of labelled blocks, count probabilities have the declared law. -/
theorem uniform_event_count {A : Type*} [DecidableEq A] (population winners : Finset A)
    (n : Nat) (event : Nat → Bool) (subset : winners ⊆ population) :
    ((population.powersetCard n).filter (fun draw => event (draw ∩ winners).card)).card =
      eventCount population.card winners.card n event := by
  simpa only [eventCount, mass_eq_choose] using count_by_wins population winners n event subset

theorem all_counts_normalized {A : Type*} [DecidableEq A] (population winners : Finset A)
    (n : Nat) (subset : winners ⊆ population) :
    eventCount population.card winners.card n (fun _ => true) = total population.card n := by
  simpa [total_eq_choose] using (uniform_event_count population winners n (fun _ => true) subset).symm

/-- Couple two hypothetical winner counts by marking nested subsets of the same labelled population. -/
theorem tail_mono {N K J n x : Nat} (le : K ≤ J) (inside : J ≤ N) : tail N K n x ≤ tail N J n x := by
  let event := fun m => decide (x ≤ m)
  have linked (k : Nat) (hk : k ≤ N) :
      (((range N).powersetCard n).filter (fun d => event (d ∩ range k).card)).card = eventCount N k n event := by
    simpa using uniform_event_count (range N) (range k) n event (range_mono hk)
  have incl : (((range N).powersetCard n).filter (fun d => event (d ∩ range K).card)) ⊆
      (((range N).powersetCard n).filter (fun d => event (d ∩ range J).card)) := by
    intro d hd
    obtain ⟨hn, hx⟩ := mem_filter.mp hd
    apply mem_filter.mpr
    refine ⟨hn, decide_eq_true ?_⟩
    exact (of_decide_eq_true hx).trans (card_le_card (inter_subset_inter_left (range_mono le)))
  have h := card_le_card incl
  rw [linked K (le.trans inside), linked J inside] at h
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

/-- Verify the proposed exact inversion using its boundary and the preceding tail.
The witness lets native replay avoid a linear search over candidate population counts. -/
def checkedLower (N n x k : Nat) (a : Rat) : Bool :=
  decide (k ≤ N ∧ a < tail N k n x ∧ (k = 0 ∨ tail N (k-1) n x ≤ a))

theorem checkedLower_sound {N n x k : Nat} {a : Rat} (h : checkedLower N n x k a = true) :
    lowerCount N n x a = k := by
  obtain ⟨inside, retained, previous⟩ := of_decide_eq_true h
  apply le_antisymm
  · by_contra! later
    exact (not_lt_of_ge ((lowerCount_spec inside a).mp later k le_rfl)) retained
  · rcases previous with rfl | rejected
    · exact Nat.zero_le _
    · by_cases zero : k = 0
      · simp [zero]
      · have hprev : k-1 < lowerCount N n x a :=
          (lowerCount_spec (by omega : k-1 ≤ N) a).mpr (fun j hj => (tail_mono hj (by omega)).trans rejected)
        omega

/-- Actual fraction of size-n draws for which the inferred count exceeds the fixed roster's count. -/
def failureFraction {A : Type*} [DecidableEq A] (population winners : Finset A) (n : Nat) (alpha : Rat) : Rat :=
  (((population.powersetCard n).filter (fun draw =>
    decide (winners.card < lowerCount population.card n (draw ∩ winners).card alpha))).card : Rat) /
      (population.powersetCard n).card

theorem uniform_subset_coverage {A : Type*} [DecidableEq A] (population winners : Finset A)
    (n : Nat) (alpha : Rat) (subset : winners ⊆ population) (sample : n ≤ population.card) (sign : 0 ≤ alpha) :
    failureFraction population winners n alpha ≤ alpha := by
  let bad := fun x => decide (winners.card < lowerCount population.card n x alpha)
  have numerator := uniform_event_count population winners n bad subset
  change (((population.powersetCard n).filter (fun draw => bad (draw ∩ winners).card)).card : Rat) /
    (population.powersetCard n).card ≤ alpha
  rw [numerator, card_powersetCard, ← total_eq_choose]
  exact coverage (card_le_card subset) sample sign

end SciCert.Statistics.UniformSubsetConfidence

#print axioms SciCert.Statistics.UniformSubsetConfidence.count_exact
#print axioms SciCert.Statistics.UniformSubsetConfidence.all_counts_normalized
#print axioms SciCert.Statistics.UniformSubsetConfidence.uniform_event_count
#print axioms SciCert.Statistics.UniformSubsetConfidence.uniform_subset_coverage

#print axioms SciCert.Statistics.UniformSubsetConfidence.checkedLower_sound
