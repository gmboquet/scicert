import SciCert.Wire.FormalGrammar
namespace SciCert.Wire.Canonical
open Grammar

def AsciiChars (input : List Char) : Prop := ∀ c ∈ input, c.toNat ≤ 127

private theorem ascii_cons {c : Char} {tail : List Char} (head : c.toNat ≤ 127) (rest : AsciiChars tail) :
    AsciiChars (c::tail) := by
  intro found member
  rcases List.mem_cons.mp member with same | member
  · subst found; exact head
  · exact rest found member

private theorem ascii_append {a b : List Char} (ha : AsciiChars a) (hb : AsciiChars b) : AsciiChars (a++b) := by
  intro c member
  rcases List.mem_append.mp member with member | member
  · exact ha c member
  · exact hb c member

private theorem ascii_nil : AsciiChars [] := by simp [AsciiChars]

private theorem white_ascii {input : List Char} (h : White input) : AsciiChars input := by
  induction h with
  | nil => exact ascii_nil
  | cons c rest allowed tail ih =>
    apply ascii_cons _ ih
    rcases allowed with rfl|rfl|rfl|rfl <;> decide

private theorem hex_ascii {c : Char} {n : Nat} (h : HexDigit c n) : c.toNat ≤ 127 := by
  cases h with
  | decimal lo hi => have bound : c.toNat ≤ 57 := hi; omega
  | lower lo hi => have bound : c.toNat ≤ 102 := hi; omega
  | upper lo hi => have bound : c.toNat ≤ 70 := hi; omega

private theorem character_ascii {input : List Char} {c : Char} (h : Character input c) : AsciiChars input := by
  cases h with
  | direct c printable notQuote notSlash => exact ascii_cons (by have bound := printable.2; omega) ascii_nil
  | quote => exact ascii_cons (by decide) (ascii_cons (by decide) ascii_nil)
  | backslash => exact ascii_cons (by decide) (ascii_cons (by decide) ascii_nil)
  | slash => exact ascii_cons (by decide) (ascii_cons (by decide) ascii_nil)
  | unicode a b c d na nb nc nd ha hb hc hd printable =>
    exact ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (hex_ascii ha)
      (ascii_cons (hex_ascii hb) (ascii_cons (hex_ascii hc) (ascii_cons (hex_ascii hd) ascii_nil)))))

private theorem characters_ascii {input chars : List Char} (h : Characters input chars) : AsciiChars input := by
  induction h with
  | nil => exact ascii_nil
  | cons head tail c cs h t ih => exact ascii_append (character_ascii h) ih

private theorem stringToken_ascii {input : List Char} {value : String} (h : StringToken input value) : AsciiChars input := by
  obtain ⟨body,chars,grammar,rfl,same⟩ := h
  exact ascii_cons (by decide) (ascii_append (characters_ascii grammar) (ascii_cons (by decide) ascii_nil))

private theorem digits_ascii {digits : List Char} (h : Digits digits) : AsciiChars digits := by
  intro c member
  have bound : c.toNat ≤ 57 := (h.2.1 c member).2
  omega

private theorem integerToken_ascii {input : List Char} {value : Int} (h : IntegerToken input value) : AsciiChars input := by
  cases h with
  | nonnegative digits valid width bound => exact digits_ascii valid
  | negative digits valid width positive bound => exact ascii_cons (by decide) (digits_ascii valid)

theorem document_ascii {input : List Char} {value : Value} (h : Document input value) : AsciiChars input := by
  apply Document.recOn
    (motive_1:=fun input _ _ => AsciiChars input)
    (motive_2:=fun input _ _ => AsciiChars input)
    (motive_3:=fun input _ _ => AsciiChars input)
    (motive_4:=fun input _ _ => AsciiChars input)
    (motive_5:=fun input _ _ => AsciiChars input) h
  · intro left body right value l b r ih; exact ascii_append (ascii_append (white_ascii l) ih) (white_ascii r)
  · exact ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) ascii_nil)))
  · exact ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) ascii_nil)))
  · exact ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) (ascii_cons (by decide) ascii_nil))))
  · intro input n token; exact integerToken_ascii token
  · intro input s token; exact stringToken_ascii token
  · intro input vs items ih; exact ascii_cons (by decide) (ascii_append ih (ascii_cons (by decide) ascii_nil))
  · intro input fs items ih; exact ascii_cons (by decide) (ascii_append ih (ascii_cons (by decide) ascii_nil))
  · intro input white; exact white_ascii white
  · intro input v item ih; exact ih
  · intro head tail v next vs item remaining ih it; exact ascii_append (ascii_append ih (ascii_cons (by decide) ascii_nil)) it
  · intro left key middle input name value l kt m vt ih
    exact ascii_append (ascii_append (ascii_append (ascii_append (white_ascii l) (stringToken_ascii kt)) (white_ascii m))
      (ascii_cons (by decide) ascii_nil)) ih
  · intro input white; exact white_ascii white
  · intro input field item ih; exact ih
  · intro head tail field next fs item remaining fresh ih it; exact ascii_append (ascii_append ih (ascii_cons (by decide) ascii_nil)) it

def toBytes (input : List Char) : List UInt8 := input.map (fun c => UInt8.ofNat c.toNat)

theorem ascii_byte_roundtrip {c : Char} (h : c.toNat ≤ 127) : Char.ofNat (UInt8.ofNat c.toNat).toNat = c := by
  rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega),Char.ofNat_toNat]

theorem ascii_bytes_roundtrip {input : List Char} (h : AsciiChars input) :
    (toBytes input).map (fun b => Char.ofNat b.toNat) = input := by
  induction input with
  | nil => rfl
  | cons c cs ih =>
    simp only [toBytes,List.map_cons]
    rw [ascii_byte_roundtrip (h c (by simp))]
    exact congrArg (List.cons c) (ih (fun c hc => h c (by simp [hc])))

theorem document_toBytes {input : List Char} {value : Value} (h : Document input value) : ByteDocument (toBytes input) value := by
  have ascii := document_ascii h
  constructor
  · intro b member
    unfold toBytes at member
    obtain ⟨c,hc,same⟩ := List.mem_map.mp member
    subst b
    have bound := ascii c hc
    rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    exact bound
  · rw [ascii_bytes_roundtrip ascii]; exact h

#print axioms document_ascii
#print axioms ascii_byte_roundtrip
#print axioms ascii_bytes_roundtrip
#print axioms document_toBytes
end SciCert.Wire.Canonical
