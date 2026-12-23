import ResourceSoundness

/- Completeness directions for independent lexical grammar. Full packet
   completeness and the global fuel bound are proved in GrammarCompleteness. -/
namespace SciCert.Wire.Grammar

theorem hex_complete {c : Char} {n : Nat} (h : HexDigit c n) : hex c = some n := by
  cases h with
  | decimal lo hi => simp [hex,lo,hi]
  | lower lo hi =>
    have notDecimal : ¬ ('0' ≤ c ∧ c ≤ '9') := by
      intro decimal
      have impossible : ¬ ('a' ≤ '9') := by decide
      exact impossible (Char.le_trans lo decimal.2)
    simp [hex,notDecimal,lo,hi]
  | upper lo hi =>
    have notDecimal : ¬ ('0' ≤ c ∧ c ≤ '9') := by
      intro decimal
      have impossible : ¬ ('A' ≤ '9') := by decide
      exact impossible (Char.le_trans lo decimal.2)
    have notLower : ¬ ('a' ≤ c ∧ c ≤ 'f') := by
      intro lower
      have impossible : ¬ ('a' ≤ 'F') := by decide
      exact impossible (Char.le_trans lower.1 hi)
    simp [hex,notDecimal,notLower,lo,hi]

theorem character_scan_step {token : List Char} {c : Char} (h : Character token c)
    (limit fuel count : Nat) (acc rest : List Char) (room : count < limit) :
    stringLoop limit (fuel+1) (token++rest) acc count =
      stringLoop limit fuel rest (c::acc) (count+1) := by
  have space : ¬ count ≥ limit := by omega
  cases h with
  | direct c range notQuote notSlash =>
    have printableEq : printable c = true := by simpa [printable,AsciiPrintable] using range
    simp [stringLoop,printableEq,space]
  | quote => simp [stringLoop,escape,space]; rfl
  | backslash => simp [stringLoop,escape,space]; rfl
  | slash => simp [stringLoop,escape,space]; rfl
  | unicode a b c d na nb nc nd ha hb hc hd range =>
    simp [stringLoop,escape,hex_complete ha,hex_complete hb,hex_complete hc,hex_complete hd,range,space]
    rfl

/-- Every independent string-body derivation is accepted with enough decoded
    character capacity and fuel; suffix bytes remain completely arbitrary. -/
theorem stringLoop_complete {token chars : List Char} (grammar : Characters token chars)
    (limit fuel count : Nat) (acc rest : List Char)
    (capacity : count+chars.length ≤ limit) (enough : chars.length+1 ≤ fuel) :
    stringLoop limit fuel (token++('"'::rest)) acc count =
      .ok (String.mk (acc.reverse++chars),rest) := by
  induction grammar generalizing fuel count acc with
  | nil =>
    cases fuel with
    | zero => simp at enough
    | succ fuel => simp [stringLoop]
  | cons head tail c cs character remaining ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have room : count < limit := by simp only [List.length_cons] at capacity; omega
      rw [List.append_assoc,character_scan_step character limit fuel count acc _ room]
      rw [ih fuel (count+1) (c::acc) (by simp only [List.length_cons] at capacity; omega)
        (by simp only [List.length_cons] at enough; omega)]
      simp [List.reverse_cons,List.append_assoc]

theorem string_token_complete {token : List Char} {value : String}
    (grammar : StringToken token value) (limit fuel : Nat) (rest : List Char)
    (capacity : value.length ≤ limit) (enough : value.length+1 ≤ fuel) :
    ∃ body, token = '"'::(body++['"']) ∧
      stringLoop limit fuel (body++('"'::rest)) [] 0 = .ok (value,rest) := by
  obtain ⟨body,chars,derivation,original,rfl⟩ := grammar
  refine ⟨body,original,?_⟩
  simpa using stringLoop_complete derivation limit fuel 0 [] rest (by simpa using capacity) (by simpa using enough)

/-- A lexical stopping condition independent of executable digit/float checks.
    This is weaker than a JSON separator; whole documents must supply the latter.
    An integer followed immediately by another digit has no lexical boundary. -/
def IntegerBoundary : List Char → Prop
  | [] => True
  | c :: _ => ¬ ('0' ≤ c ∧ c ≤ '9') ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

theorem boundary_not_float {rest : List Char} (h : IntegerBoundary rest) :
    ¬ (rest.head? == some '.' || rest.head? == some 'e' || rest.head? == some 'E') = true := by
  cases rest with
  | nil => simp
  | cons c cs => simpa [IntegerBoundary,and_assoc] using h.2

theorem take_drop_digits (digits rest : List Char)
    (valid : ∀ c ∈ digits, '0' ≤ c ∧ c ≤ '9') (boundary : IntegerBoundary rest) :
    (digits++rest).takeWhile digit = digits ∧ (digits++rest).dropWhile digit = rest := by
  induction digits with
  | nil =>
    cases rest with
    | nil => simp
    | cons c cs =>
      have stop : digit c = false := by simpa [digit] using boundary.1
      simp [stop]
  | cons c cs ih =>
    have head : digit c = true := by simpa [digit] using valid c (by simp)
    have tail : ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9' := fun c member => valid c (List.mem_cons_of_mem _ member)
    simpa [List.takeWhile_cons,List.dropWhile_cons,head] using ih tail

private theorem canonical_digits_guard {digits : List Char} (valid : Digits digits) :
    ¬ (decide (digits.length > 1) && digits.head? == some '0') = true := by
  rcases valid.2.2 with length | first
  · simp [length]
  · simp [first]

private theorem decimal_fold_eq (digits : List Char) :
    digits.foldl (fun n c => n*10 + (c.toNat - '0'.toNat)) 0 = DecimalValue digits := rfl

theorem integer_nonnegative_complete (digits rest : List Char) (valid : Digits digits)
    (width : digits.length ≤ 20) (bound : DecimalValue digits < 2^63)
    (boundary : IntegerBoundary rest) :
    integer (digits++rest) = .ok (Int.ofNat (DecimalValue digits),rest) := by
  cases digits with
  | nil => simp [Digits] at valid
  | cons c cs =>
    have notMinus : c ≠ '-' := by
      intro same
      subst c
      have lower := (valid.2.1 '-' (by simp)).1
      have impossible : ¬ ('0' ≤ '-') := by decide
      exact impossible lower
    have splitDigits := take_drop_digits (c::cs) rest valid.2.1 boundary
    have canonical := canonical_digits_guard valid
    have notFloat := boundary_not_float boundary
    unfold integer
    split
    rename_i selected negative body selection
    have sign : negative = false ∧ body = (c::cs)++rest := by
      split at selection <;> simp_all
    obtain ⟨rfl,rfl⟩ := sign
    simp only [splitDigits.1,splitDigits.2]
    simp only [decimal_fold_eq]
    have noWide : ¬ 20 < cs.length+1 := by simp only [List.length_cons] at width; omega
    have noZero : ¬ (0 < cs.length ∧ c = '0') := by
      intro zero
      apply canonical
      simp [zero.1,zero.2]
    have noOverflow : ¬ DecimalValue (c::cs) ≥ 2^63 := by omega
    simp [notFloat,noWide,noZero,noOverflow]

theorem integer_negative_complete (digits rest : List Char) (valid : Digits digits)
    (width : digits.length+1 ≤ 20) (nonzero : 0 < DecimalValue digits)
    (bound : DecimalValue digits ≤ 2^63) (boundary : IntegerBoundary rest) :
    integer (('-'::digits)++rest) = .ok (-(Int.ofNat (DecimalValue digits)),rest) := by
  have splitDigits := take_drop_digits digits rest valid.2.1 boundary
  have canonical := canonical_digits_guard valid
  have notFloat := boundary_not_float boundary
  have noWide : ¬ digits.length+1 > 20 := by omega
  have noOverflow : ¬ DecimalValue digits > 2^63 := by omega
  have notZero : DecimalValue digits ≠ 0 := by omega
  simp only [List.cons_append,integer,splitDigits.1,splitDigits.2,decimal_fold_eq]
  simp [valid.1,canonical,notFloat,noWide,noOverflow,notZero]

theorem integer_complete {token : List Char} {value : Int} (grammar : IntegerToken token value)
    (rest : List Char) (boundary : IntegerBoundary rest) :
    integer (token++rest) = .ok (value,rest) := by
  cases grammar with
  | nonnegative digits valid width bound => exact integer_nonnegative_complete _ rest valid width bound boundary
  | negative digits valid width nonzero bound => exact integer_negative_complete _ rest valid width nonzero bound boundary

def JsonSeparator : List Char → Prop
  | [] => True
  | c :: _ => c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' ∨ c = ',' ∨ c = ']' ∨ c = '}'

theorem json_separator_integer_boundary {rest : List Char} (h : JsonSeparator rest) : IntegerBoundary rest := by
  cases rest with
  | nil => trivial
  | cons c cs =>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [IntegerBoundary]; decide)

theorem integer_at_json_separator_complete {token : List Char} {value : Int}
    (grammar : IntegerToken token value) (rest : List Char) (boundary : JsonSeparator rest) :
    integer (token++rest) = .ok (value,rest) :=
  integer_complete grammar rest (json_separator_integer_boundary boundary)

theorem white_ws_append {left : List Char} (grammar : White left) (rest : List Char) :
    ws (left++rest) = ws rest := by
  induction grammar with
  | nil => rfl
  | cons c tail allowed remaining ih =>
    have space : whitespace c = true := by simpa [whitespace,or_assoc] using allowed
    simpa [ws,space] using ih

theorem character_nonempty {token : List Char} {c : Char} (h : Character token c) :
    0 < token.length := by cases h <;> simp

theorem characters_length_le {token chars : List Char} (h : Characters token chars) :
    chars.length ≤ token.length := by
  induction h with
  | nil => simp
  | cons head tail c cs character remaining ih =>
    have positive := character_nonempty character
    simp only [List.length_cons,List.length_append]
    omega

theorem string_body_complete_by_input_length {token chars : List Char} (grammar : Characters token chars)
    (limit fuel count : Nat) (acc rest : List Char)
    (capacity : count+chars.length ≤ limit) (enough : token.length+1 ≤ fuel) :
    stringLoop limit fuel (token++('"'::rest)) acc count =
      .ok (String.mk (acc.reverse++chars),rest) := by
  have size := characters_length_le grammar
  exact stringLoop_complete grammar limit fuel count acc rest capacity (by omega)

theorem integer_token_deterministic {token : List Char} {first second : Int}
    (h1 : IntegerToken token first) (h2 : IntegerToken token second) : first = second := by
  have p1 := integer_complete h1 [] True.intro
  have p2 := integer_complete h2 [] True.intro
  rw [p1] at p2
  exact (Prod.mk.inj (Except.ok.inj p2)).1

theorem string_token_deterministic {token : List Char} {first second : String}
    (h1 : StringToken token first) (h2 : StringToken token second) : first = second := by
  let limit := max first.length second.length
  obtain ⟨body1,original1,p1⟩ := string_token_complete h1 limit (limit+1) [] (by omega) (by omega)
  obtain ⟨body2,original2,p2⟩ := string_token_complete h2 limit (limit+1) [] (by omega) (by omega)
  have tails : body1++['"'] = body2++['"'] := (List.cons.inj (original1.symm.trans original2)).2
  have same : body1 = body2 := List.append_cancel_right tails
  rw [← same,p1] at p2
  exact (Prod.mk.inj (Except.ok.inj p2)).1

#print axioms hex_complete
#print axioms character_scan_step
#print axioms stringLoop_complete
#print axioms string_token_complete
#print axioms take_drop_digits
#print axioms integer_complete
#print axioms integer_at_json_separator_complete
#print axioms white_ws_append
#print axioms characters_length_le
#print axioms string_body_complete_by_input_length
#print axioms integer_token_deterministic
#print axioms string_token_deterministic
#check stringLoop_complete
#check string_token_complete
#check integer_complete
#check integer_at_json_separator_complete
end SciCert.Wire.Grammar
