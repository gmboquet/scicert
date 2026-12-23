import SciCert.Wire.FormalGrammar
namespace SciCert.Wire.Grammar

private theorem printable_nat_roundtrip (n : Nat) (bound : n ≤ 126) :
    (Char.ofNat n).toNat = n := by
  have valid : Nat.isValidChar n := Or.inl (by omega)
  simp [Char.ofNat, valid, Char.ofNatAux, Char.toNat]

theorem character_printable {token : List Char} {c : Char} (h : Character token c) :
    AsciiPrintable c := by
  cases h with
  | direct c printable notQuote notSlash => exact printable
  | quote => unfold AsciiPrintable; decide
  | backslash => unfold AsciiPrintable; decide
  | slash => unfold AsciiPrintable; decide
  | unicode a b c d na nb nc nd ha hb hc hd printable =>
    unfold AsciiPrintable
    rw [printable_nat_roundtrip _ printable.2]
    exact printable

theorem characters_printable {token chars : List Char} (h : Characters token chars) :
    ∀ c ∈ chars, AsciiPrintable c := by
  induction h with
  | nil => simp
  | cons head tail c cs character rest ih =>
    intro found member
    rcases List.mem_cons.mp member with same | member
    · subst found; exact character_printable character
    · exact ih found member

theorem stringToken_printable {token : List Char} {value : String}
    (h : StringToken token value) : ∀ c ∈ value.toList, AsciiPrintable c := by
  obtain ⟨body,chars,grammar,original,rfl⟩ := h
  exact characters_printable grammar

theorem integer_bounds {input : List Char} {v : Int} (h : IntegerToken input v) :
    -(2^63 : Int) ≤ v ∧ v < (2^63 : Int) := by
  cases h with
  | nonnegative digits hd width bound =>
    simp only [Nat.reducePow] at bound
    change (-9223372036854775808 : Int) ≤ (DecimalValue input : Int) ∧
      (DecimalValue input : Int) < (9223372036854775808 : Int)
    omega
  | negative digits hd width nonzero bound =>
    simp only [Nat.reducePow] at bound
    change (-9223372036854775808 : Int) ≤ -(DecimalValue digits : Int) ∧
      -(DecimalValue digits : Int) < (9223372036854775808 : Int)
    omega

theorem members_unique {input : List Char} {fields : List (String × Value)}
    (h : Members input fields) : (fields.map Prod.fst).Nodup := by
  apply Members.recOn
    (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True) (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ fields _ => (fields.map Prod.fst).Nodup) h
  all_goals try (intros; exact True.intro)
  · intro input white; exact List.nodup_nil
  · intro input field item ih; simp
  · intro head tail field next fields hp tp fresh ignored ih
    apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨kv, member, same⟩ := List.mem_map.mp member
      exact fresh kv member same
    · exact ih

#print axioms integer_bounds
#print axioms members_unique
#print axioms character_printable
#print axioms stringToken_printable
end SciCert.Wire.Grammar
