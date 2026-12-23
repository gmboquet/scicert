import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Positivity

namespace SciCert.Statistics.DrawEntropy

/-- Enough whole bytes for ranks from zero through choices-1. The singleton uses none. -/
def byteWidth (choices : Nat) : Nat :=
  if choices ≤ 1 then 0 else (choices-1).log2 / 8 + 1

def readWord : List Nat → Nat
  | [] => 0
  | b :: bs => 256 ^ bs.length * b + readWord bs

def wordValid (width : Nat) (bs : List Nat) : Prop :=
  bs.length = width ∧ bs.all (fun b => decide (b < 256)) = true

instance (width : Nat) (bs : List Nat) : Decidable (wordValid width bs) := by
  unfold wordValid; infer_instance

private def writeWord : Nat → Nat → List Nat
  | 0, _ => []
  | w+1, x => (x / 256^w) :: writeWord w (x % 256^w)

private theorem write_valid {x w : Nat} (h : x < 256^w) : wordValid w (writeWord w x) := by
  induction w generalizing x with
  | zero => simp [wordValid, writeWord]
  | succ w ih =>
    obtain ⟨length, valid⟩ := ih (Nat.mod_lt x (by positivity))
    have byte : x / 256^w < 256 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ, Nat.mul_comm] using h)
    simp [wordValid, writeWord, length, valid, byte]

private theorem read_write {x w : Nat} (h : x < 256^w) : readWord (writeWord w x) = x := by
  induction w generalizing x with
  | zero => simp at h; simp [writeWord, readWord, h]
  | succ w ih =>
    have small := Nat.mod_lt x (show 0 < 256^w by positivity)
    simp only [writeWord, readWord, (write_valid small).1, ih small, Nat.div_add_mod]

private theorem word_bound {xs : List Nat} (valid : wordValid xs.length xs) :
    readWord xs < 256^xs.length := by
  induction xs with
  | nil => simp [readWord]
  | cons b bs ih =>
    obtain ⟨byte, rest⟩ : b < 256 ∧ bs.all (fun i => decide (i < 256)) = true := by
      simpa using valid.2
    have small := ih ⟨rfl, rest⟩
    have bound : 256^bs.length * (b+1) ≤ 256^bs.length * 256 := Nat.mul_le_mul_left _ byte
    simp only [readWord, List.length_cons, pow_succ]
    rw [Nat.mul_add, Nat.mul_one] at bound
    omega

private theorem write_read (xs : List Nat) (valid : wordValid xs.length xs) :
    writeWord xs.length (readWord xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    have rest : wordValid bs.length bs := ⟨rfl, (Bool.and_eq_true_iff.mp (by simpa only [List.all_cons] using valid.2)).2⟩
    have small := word_bound rest
    simp only [List.length_cons, readWord, writeWord, Nat.mul_add_div (by positivity : 0 < 256^bs.length),
      Nat.div_eq_of_lt small, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt small, ih rest]

/-- Each rank has exactly the same number of accepting byte words, including leading-zero words. -/
def acceptedEquiv (choices width : Nat) (pos : 0 < choices) (r : Fin choices) :
    Fin (256^width / choices) ≃
      {bs : List Nat // wordValid width bs ∧ readWord bs < (256^width / choices) * choices ∧
                         readWord bs % choices = r.val} := by
  let value := fun (q : Fin (256^width / choices)) => choices * q.val + r.val
  have below (q) : value q < (256^width / choices) * choices := by
    have h := Nat.mul_le_mul_left choices (show q.val + 1 ≤ 256^width / choices from q.isLt)
    simp only [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.mul_comm (256^width / choices) choices]
    unfold value
    have hr := r.isLt
    omega
  have fits (q) := (below q).trans_le (Nat.div_mul_le_self (256^width) choices)
  refine {
    toFun := fun q => ⟨writeWord width (value q), write_valid (fits q), ?_, ?_⟩
    invFun := fun b => ⟨readWord b.val / choices, (Nat.div_lt_iff_lt_mul pos).mpr b.property.2.1⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [read_write (fits q)]; exact below q
  · rw [read_write (fits q)]; simp [value, Nat.mod_eq_of_lt r.isLt]
  · intro q
    apply Fin.ext
    simp [value, read_write (fits q), Nat.mul_add_div pos, Nat.div_eq_of_lt r.isLt]
  · rintro ⟨bs, valid, _, residue⟩
    apply Subtype.ext
    change writeWord width (choices * (readWord bs / choices) + r.val) = bs
    rw [← residue, Nat.div_add_mod, ← valid.1]
    exact write_read bs ⟨rfl, valid.2⟩

/-- Every preceding word was rejected. The final word was the first acceptable one. -/
def FirstAccepted (choices : Nat) (words : List (List Nat)) (rank : Nat) : Prop :=
  0 < choices ∧ choices ≤ 256^(byteWidth choices) ∧ rank < choices ∧
    if choices = 1 then words = [] ∧ rank = 0 else
      match words.reverse with
      | [] => False
      | last :: earlier =>
        let w := byteWidth choices
        let cutoff := (256^w / choices) * choices
        wordValid w last ∧ readWord last < cutoff ∧ readWord last % choices = rank ∧
          earlier.all (fun b => decide (wordValid w b ∧ cutoff ≤ readWord b)) = true

instance (choices words rank) : Decidable (FirstAccepted choices words rank) := by
  unfold FirstAccepted; split <;> try infer_instance
  next => cases words.reverse <;> infer_instance

def check (choices : Nat) (words : List (List Nat)) (rank : Nat) : Bool :=
  decide (FirstAccepted choices words rank)

def Guarantees (choices : Nat) (words : List (List Nat)) (rank : Nat) : Prop :=
  FirstAccepted choices words rank ∧ ∀ r : Fin choices,
    Nonempty (Fin (256^(byteWidth choices) / choices) ≃
      {bs : List Nat // wordValid (byteWidth choices) bs ∧
        readWord bs < (256^(byteWidth choices) / choices) * choices ∧ readWord bs % choices = r.val})

theorem sound {choices words rank} (h : check choices words rank = true) : Guarantees choices words rank := by
  have trace : FirstAccepted choices words rank := of_decide_eq_true h
  exact ⟨trace, fun r => ⟨acceptedEquiv choices (byteWidth choices) trace.1 r⟩⟩

end SciCert.Statistics.DrawEntropy

#print axioms SciCert.Statistics.DrawEntropy.acceptedEquiv
#print axioms SciCert.Statistics.DrawEntropy.sound
