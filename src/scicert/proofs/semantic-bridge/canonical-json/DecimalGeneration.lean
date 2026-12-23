import GrammarCompleteness

/- Exact owned decimal generation. No native Nat.repr implementation override
   is used by decimal: the protocol's signed-64-bit domain needs at most 20
   decimal digits, and the guard still rejects all unsupported Values. -/
namespace SciCert.Wire.Canonical
open Grammar

def decimal (n : Nat) : List Char := Nat.toDigitsCore 10 20 n []

theorem digitChar_spec (n : Nat) (bound : n < 10) :
    ('0' ≤ Nat.digitChar n ∧ Nat.digitChar n ≤ '9') ∧
    (Nat.digitChar n).toNat - 48 = n := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h|h <;> subst n <;> decide

theorem digitChar_roundtrip {c : Char} (bound : '0' ≤ c ∧ c ≤ '9') :
    Nat.digitChar (c.toNat-48) = c := by
  have boundNat : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := bound
  have spec := digitChar_spec (c.toNat-48) (by change c.toNat-48<10; omega)
  have printedNat : 48 ≤ (Nat.digitChar (c.toNat-48)).toNat ∧
      (Nat.digitChar (c.toNat-48)).toNat ≤ 57 := spec.1
  apply Char.ext
  apply UInt32.toNat.inj
  change (Nat.digitChar (c.toNat-48)).toNat = c.toNat
  have number := spec.2
  omega

theorem decimalValue_append_digit (front : List Char) (c : Char) :
    DecimalValue (front++[c]) = DecimalValue front * 10 + (c.toNat-48) := by
  simp [DecimalValue,List.foldl_append]

private theorem fold_decimal_lower (digits : List Char) (initial : Nat) :
    initial ≤ digits.foldl (fun n c => n*10+(c.toNat-48)) initial := by
  induction digits generalizing initial with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have more := ih (initial*10+(c.toNat-48))
    simp only [List.foldl_cons]
    omega

theorem digits_positive {digits : List Char} (valid : Digits digits)
    (nonzero : digits.head? ≠ some '0') : 0 < DecimalValue digits := by
  cases digits with
  | nil => exact False.elim (valid.1 rfl)
  | cons c cs =>
    have range : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := valid.2.1 c (by simp)
    have neq : c ≠ '0' := by simpa using nonzero
    have cNat : c.toNat ≠ 48 := by
      intro same
      apply neq
      apply Char.ext
      apply UInt32.toNat.inj
      exact same
    have lower := fold_decimal_lower cs (c.toNat-48)
    simp only [DecimalValue,List.foldl_cons,Nat.zero_mul,Nat.zero_add]
    change 0 < cs.foldl (fun n c => n*10+(c.toNat-48)) (c.toNat-48)
    omega

theorem digits_prefix {front : List Char} {last : Char}
    (valid : Digits (front++[last])) (nonempty : front ≠ []) : Digits front := by
  refine ⟨nonempty,fun c member => valid.2.1 c (List.mem_append_left _ member),?_⟩
  rcases valid.2.2 with single | first
  · have positive := List.length_pos_iff.mpr nonempty
    simp only [List.length_append,List.length_singleton] at single
    omega
  · right
    cases front with
    | nil => contradiction
    | cons c cs => simpa using first

theorem digits_prefix_nonzero {front : List Char} {last : Char}
    (valid : Digits (front++[last])) (nonempty : front ≠ []) : front.head? ≠ some '0' := by
  rcases valid.2.2 with single | first
  · have positive := List.length_pos_iff.mpr nonempty
    simp only [List.length_append,List.length_singleton] at single
    omega
  · cases front with
    | nil => contradiction
    | cons c cs => simpa using first

private theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (step : ∀ tail last, P tail → P (tail++[last])) : ∀ values, P values := by
  have reverse : ∀ values : List α, P values.reverse := by
    intro values
    induction values with
    | nil => exact nil
    | cons head tail ih => simpa using step tail.reverse head ih
  intro values
  simpa using reverse values.reverse

theorem toDigitsCore_of_digits (digits : List Char) (valid : Digits digits)
    (fuel : Nat) (enough : digits.length ≤ fuel) (acc : List Char) :
    Nat.toDigitsCore 10 fuel (DecimalValue digits) acc = digits++acc := by
  apply snoc_induction (P:=fun ds => ∀ valid : Digits ds, ∀ fuel, ds.length ≤ fuel → ∀ acc,
    Nat.toDigitsCore 10 fuel (DecimalValue ds) acc = ds++acc) _ _ digits valid fuel enough acc
  · intro impossible; exact False.elim (impossible.1 rfl)
  · intro front c ih valid fuel enough acc
    have range := valid.2.1 c (by simp)
    have rangeNat : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := range
    have remainderBound : c.toNat-48 < 10 := by change c.toNat-48<10; omega
    have expand := decimalValue_append_digit front c
    have quotient : DecimalValue (front++[c])/10=DecimalValue front := by rw [expand]; omega
    have remainder : DecimalValue (front++[c])%10=c.toNat-48 := by rw [expand]; omega
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      rw [Nat.toDigitsCore,quotient,remainder,digitChar_roundtrip range]
      by_cases empty : front=[]
      · subst front
        simp [DecimalValue]
      · have prefixValid := digits_prefix valid empty
        have positive := digits_positive prefixValid (digits_prefix_nonzero valid empty)
        simp only [show DecimalValue front ≠ 0 by omega,if_false]
        rw [ih prefixValid fuel (by simp only [List.length_append,List.length_singleton] at enough; omega)]
        simp only [List.append_assoc,List.singleton_append]

theorem decimal_of_digits {digits : List Char} (valid : Digits digits) (width : digits.length ≤ 20) :
    decimal (DecimalValue digits) = digits := by
  simpa [decimal] using toDigitsCore_of_digits digits valid 20 width []

#print axioms digitChar_spec
#print axioms digitChar_roundtrip
#print axioms decimalValue_append_digit
#print axioms digits_positive
#print axioms digits_prefix
#print axioms toDigitsCore_of_digits
#print axioms decimal_of_digits
end SciCert.Wire.Canonical
