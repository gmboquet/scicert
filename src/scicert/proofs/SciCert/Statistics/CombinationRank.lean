import SciCert.Statistics.FiniteSamplingConfidence
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin

/-! An index into the fixed-size subsets of a labelled roster. At each item,
the subsets containing that item precede those skipping it. The computation
follows one branch per roster item and returns the items in roster order. -/
namespace SciCert.Statistics.CombinationRank

open FiniteSamplingConfidence (fastChoose fastChoose_eq_choose)

def unrank {α : Type*} : List α → Nat → Nat → List α
  | [], _, _ => []
  | _ :: _, 0, _ => []
  | a :: rest, n + 1, r =>
    let including := fastChoose rest.length n
    if r < including then a :: unrank rest n r else unrank rest (n+1) (r-including)

theorem unrank_sublist {α : Type*} (roster : List α) (n r : Nat) :
    (unrank roster n r).Sublist roster := by
  induction roster generalizing n r with
  | nil => simp [unrank]
  | cons a rest ih =>
    cases n with
    | zero => simp [unrank]
    | succ n =>
      simp only [unrank]
      split
      · exact (ih _ _).cons_cons a
      · exact (ih _ _).cons a

theorem unrank_length {α : Type*} (roster : List α) (n r : Nat)
    (valid : r < roster.length.choose n) : (unrank roster n r).length = n := by
  induction roster generalizing n r with
  | nil =>
    cases n <;> simp_all [unrank]
  | cons a rest ih =>
    cases n with
    | zero => simp [unrank]
    | succ n =>
      simp only [List.length_cons, Nat.choose_succ_succ, Nat.succ_eq_add_one] at valid
      simp only [unrank, fastChoose_eq_choose]
      split
      next included => simp [ih _ _ included]
      next skipped => exact ih _ _ (by omega)

/-- The inverse removes a selected head, or passes all the combinations
containing it when the head is absent. -/
def rank {α : Type*} [DecidableEq α] : List α → Nat → Finset α → Nat
  | [], _, _ => 0
  | _ :: _, 0, _ => 0
  | a :: rest, n+1, chosen =>
    if a ∈ chosen then rank rest n (chosen.erase a)
    else fastChoose rest.length n + rank rest (n+1) chosen

theorem rank_unrank {α : Type*} [DecidableEq α] (roster : List α) (n r : Nat)
    (nd : roster.Nodup) (valid : r < roster.length.choose n) :
    rank roster n (unrank roster n r).toFinset = r := by
  induction roster generalizing n r with
  | nil =>
    cases n <;> simp_all [rank]
  | cons a rest ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh (m k : Nat) : a ∉ (unrank rest m k).toFinset :=
      fun h => hnd.1 ((unrank_sublist rest m k).subset (List.mem_toFinset.mp h))
    cases n with
    | zero =>
      simp [rank]
      simp at valid
      omega
    | succ n =>
      simp only [List.length_cons, Nat.choose_succ_succ, Nat.succ_eq_add_one] at valid
      simp only [unrank, fastChoose_eq_choose]
      split
      next included =>
        simp only [rank, List.toFinset_cons, Finset.mem_insert_self, if_true, Finset.erase_insert (fresh _ _)]
        exact ih _ _ hnd.2 included
      next skipped =>
        simp only [rank, fresh, if_false, fastChoose_eq_choose]
        rw [ih _ _ hnd.2 (by omega)]
        omega

private def decode {α : Type*} [DecidableEq α] (roster : List α) (n : Nat) (nd : roster.Nodup)
    (r : Fin (roster.length.choose n)) : {s : Finset α // s ∈ roster.toFinset.powersetCard n} :=
  ⟨(unrank roster n r).toFinset, Finset.mem_powersetCard.mpr ⟨
    fun _ h => List.mem_toFinset.mpr ((unrank_sublist roster n r).subset (List.mem_toFinset.mp h)),
    (List.toFinset_card_of_nodup ((unrank_sublist roster n r).nodup nd)).trans (unrank_length roster n r r.isLt)⟩⟩

/-- Every size-n subset occurs at exactly one valid rank. -/
noncomputable def rankEquiv {α : Type*} [DecidableEq α] (roster : List α) (n : Nat) (nd : roster.Nodup) :
    Fin (roster.length.choose n) ≃ {s : Finset α // s ∈ roster.toFinset.powersetCard n} := by
  apply Equiv.ofBijective (decode roster n nd)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro r t h
    have ranks := congrArg (fun a => rank roster n a.val) h
    change rank roster n (unrank roster n r).toFinset = rank roster n (unrank roster n t).toFinset at ranks
    simpa only [rank_unrank roster n r nd r.isLt, rank_unrank roster n t nd t.isLt, Fin.val_inj] using ranks
  · simp [List.toFinset_card_of_nodup nd]

theorem rankEquiv_apply {α : Type*} [DecidableEq α] (roster : List α) (n : Nat) (nd : roster.Nodup)
    (r : Fin (roster.length.choose n)) :
    (rankEquiv roster n nd r).val = (unrank roster n r).toFinset := rfl

/-- Uniform probability on valid ranks gives exactly the uniform subset count for every event. -/
theorem event_count {α : Type*} [DecidableEq α] (roster : List α) (n : Nat) (nd : roster.Nodup)
    (event : Finset α → Bool) :
    ((Finset.univ : Finset (Fin (roster.length.choose n))).filter (fun (r : Fin _) => event (unrank roster n r.val).toFinset)).card =
      ((roster.toFinset.powersetCard n).filter (fun s => event s)).card := by
  let e := rankEquiv roster n nd
  apply Finset.card_bij (fun r _ => (e r).val)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨(e r).property, (Finset.mem_filter.mp hr).2⟩
  · intro r hr t ht heq
    exact e.injective (Subtype.ext heq)
  · intro s hs
    obtain ⟨size, hit⟩ := Finset.mem_filter.mp hs
    let t : {a : Finset α // a ∈ roster.toFinset.powersetCard n} := ⟨s, size⟩
    refine ⟨e.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hval := congrArg Subtype.val (e.apply_symm_apply t)
      change (e (e.symm t)).val = s at hval
      change event (e (e.symm t)).val = true
      rw [hval]; exact hit
    · exact congrArg Subtype.val (e.apply_symm_apply t)

end SciCert.Statistics.CombinationRank

#print axioms SciCert.Statistics.CombinationRank.rankEquiv_apply
#print axioms SciCert.Statistics.CombinationRank.event_count
