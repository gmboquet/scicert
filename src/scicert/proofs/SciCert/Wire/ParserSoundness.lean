import SciCert.Wire.GrammarLemmas

/- Universal lemmas about the actual executable parser. These do not assume
   DecoderSound/DecoderComplete and do not promote the experimental backend. -/
namespace SciCert.Wire.Grammar

theorem hex_sound {c : Char} {n : Nat} (success : hex c = some n) : HexDigit c n := by
  unfold hex at success
  split at success
  · rename_i bounds
    simp only [Option.some.injEq] at success
    rw [← success]
    exact HexDigit.decimal c bounds.1 bounds.2
  · split at success
    · rename_i bounds
      simp only [Option.some.injEq] at success
      rw [← success]
      exact HexDigit.lower c bounds.1 bounds.2
    · split at success
      · rename_i bounds
        simp only [Option.some.injEq] at success
        rw [← success]
        exact HexDigit.upper c bounds.1 bounds.2
      · simp at success

/-- Escape decoding preserves the exact source suffix and derives precisely one
    printable character of the independent grammar, including the backslash. -/
theorem escape_sound {input : List Char} {c : Char} {rest : List Char}
    (success : escape input = .ok (c, rest)) :
    ∃ token, input = token ++ rest ∧ Character ('\\' :: token) c := by
  unfold escape at success
  split at success
  · simp only [Except.ok.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    exact ⟨['"'], rfl, Character.quote⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    exact ⟨['\\'], rfl, Character.backslash⟩
  · simp only [Except.ok.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    exact ⟨['/'], rfl, Character.slash⟩
  · rename_i a b d e tail
    split at success
    · rename_i na nb nd ne ha hb hd he
      dsimp only at success
      split at success
      · rename_i bounds
        simp only [Except.ok.injEq, Prod.mk.injEq] at success
        obtain ⟨rfl, rfl⟩ := success
        exact ⟨['u',a,b,d,e], rfl,
          Character.unicode a b d e na nb nd ne
            (hex_sound ha) (hex_sound hb) (hex_sound hd) (hex_sound he) bounds⟩
      · simp at success
    · simp at success
  all_goals simp at success

private theorem taken_digits (body : List Char)
    (nonempty : body.takeWhile digit ≠ [])
    (canonical : ¬ ((body.takeWhile digit).length > 1 ∧
      (body.takeWhile digit).head? = some '0')) :
    Digits (body.takeWhile digit) := by
  have ne : body.takeWhile digit ≠ [] := by simpa using nonempty
  refine ⟨ne, ?_, ?_⟩
  · intro c member
    have all := List.all_eq_true.mp (List.all_takeWhile (p := digit) (l := body)) c member
    simpa only [digit, Bool.and_eq_true, decide_eq_true_eq] using all
  · by_cases one : (body.takeWhile digit).length = 1
    · exact Or.inl one
    · right
      intro leadingZero
      have pos := List.length_pos_iff.mpr ne
      have longer : (body.takeWhile digit).length > 1 := by omega
      exact canonical ⟨longer, leadingZero⟩

/-- Successful string scanning preserves an exact grammar prefix and suffix.
    The accumulator may be arbitrary; callers establish its initial invariant. -/
theorem stringLoop_sound {limit fuel : Nat} {input acc : List Char} {count : Nat}
    {value : String} {rest : List Char} (initialBound : count ≤ limit)
    (success : stringLoop limit fuel input acc count = .ok (value, rest)) :
    ∃ token chars, input = token ++ ('"' :: rest) ∧ Characters token chars ∧
      value = String.mk (acc.reverse ++ chars) ∧ count + chars.length ≤ limit := by
  induction fuel generalizing input acc count with
  | zero => simp [stringLoop] at success
  | succ fuel ih =>
    simp only [stringLoop] at success
    split at success
    · simp at success
    · simp only [Except.ok.injEq, Prod.mk.injEq] at success
      obtain ⟨rfl, rfl⟩ := success
      exact ⟨[], [], rfl, Characters.nil, by simp, by simpa using initialBound⟩
    · rename_i tail
      cases escaped : escape tail with
      | error error =>
        rw [escaped] at success
        change Except.error error = Except.ok (value, rest) at success
        contradiction
      | ok result =>
        obtain ⟨c,next⟩ := result
        rw [escaped] at success
        change (if count ≥ limit then Except.error Error.stringLimit
          else stringLoop limit fuel next (c::acc) (count+1)) = .ok (value,rest) at success
        split at success
        · simp at success
        · rename_i room
          obtain ⟨token,chars,suffix,grammar,decoded,bound⟩ :=
            ih (acc := c::acc) (count := count+1) (by omega) success
          obtain ⟨escapedToken,original,character⟩ := escape_sound escaped
          refine ⟨('\\'::escapedToken) ++ token, c::chars, ?_, ?_, ?_, ?_⟩
          · simp [original, suffix, List.append_assoc]
          · exact Characters.cons _ _ c chars character grammar
          · simpa [List.reverse_cons, List.append_assoc] using decoded
          · simp only [List.length_cons]; omega
    · rename_i c tail notQuote notSlash
      split at success
      · simp at success
      · rename_i printableCheck
        split at success
        · simp at success
        · rename_i room
          have good : AsciiPrintable c := by
            simpa [printable, AsciiPrintable] using printableCheck
          obtain ⟨token,chars,suffix,grammar,decoded,bound⟩ :=
            ih (acc := c::acc) (count := count+1) (by omega) success
          refine ⟨c::token, c::chars, ?_, ?_, ?_, ?_⟩
          · simp [suffix]
          · exact Characters.cons [c] token c chars (Character.direct c good notQuote notSlash) grammar
          · simpa [List.reverse_cons, List.append_assoc] using decoded
          · simp only [List.length_cons]; omega

/-- Initializing the scanner with an empty accumulator produces an independent
    string-token derivation with the exact decoded-character bound. -/
theorem string_token_sound {limit fuel : Nat} {input : List Char}
    {value : String} {rest : List Char}
    (success : stringLoop limit fuel input [] 0 = .ok (value,rest)) :
    ∃ token, input = token ++ ('"' :: rest) ∧
      StringToken ('"' :: (token ++ ['"'])) value ∧ value.length ≤ limit := by
  obtain ⟨token,chars,original,grammar,decoded,bound⟩ := stringLoop_sound (Nat.zero_le _) success
  have encoded : value = String.mk chars := by simpa using decoded
  refine ⟨token,original,⟨token,chars,grammar,rfl,encoded⟩,?_⟩
  rw [encoded, String.length_mk]
  simpa using bound

theorem decoded_string_invariants {limit fuel : Nat} {input : List Char}
    {value : String} {rest : List Char}
    (success : stringLoop limit fuel input [] 0 = .ok (value,rest)) :
    value.length ≤ limit ∧ ∀ c ∈ value.toList, AsciiPrintable c := by
  obtain ⟨token,original,grammar,bound⟩ := string_token_sound success
  exact ⟨bound,stringToken_printable grammar⟩

theorem consumeWord_sound {expected input rest : List Char}
    (success : consumeWord expected input = some rest) : input = expected ++ rest := by
  induction expected generalizing input with
  | nil => simpa [consumeWord] using success
  | cons c chars ih =>
    cases input with
    | nil => simp [consumeWord] at success
    | cons found tail =>
      simp only [consumeWord] at success
      split at success
      · rename_i same
        have equal : c = found := by simpa using same
        subst found
        exact congrArg (List.cons c) (ih success)
      · simp at success

theorem consumeWord_complete (expected rest : List Char) :
    consumeWord expected (expected ++ rest) = some rest := by
  induction expected with
  | nil => rfl
  | cons c chars ih => simpa [consumeWord] using ih

theorem white_takeWhile (input : List Char) : White (input.takeWhile whitespace) := by
  induction input with
  | nil => exact White.nil
  | cons c chars ih =>
    rw [List.takeWhile_cons]
    split
    · rename_i accepted
      apply White.cons c _ ?_ ih
      simpa [whitespace, or_assoc] using accepted
    · exact White.nil

theorem ws_prefix (input : List Char) :
    ∃ token, input = token ++ ws input ∧ White token :=
  ⟨input.takeWhile whitespace, List.takeWhile_append_dropWhile.symm, white_takeWhile input⟩

/-- Every successful integer decode consumes exactly one canonical token prefix
    with the exact declared signed value. The unconsumed suffix is preserved. -/
theorem integer_sound {input : List Char} {value : Int} {rest : List Char}
    (success : integer input = .ok (value, rest)) :
    ∃ token, input = token ++ rest ∧ IntegerToken token value := by
  unfold integer at success
  split at success
  rename_i selected negative body selection
  have original : input = (if negative then ['-'] else []) ++ body := by
    split at selection <;> simp_all
  cases negative with
  | false =>
    simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or] at success original
    repeat first | (simp at success) | (split at success)
    rename_i nonempty width canonical notFloat bound
    obtain ⟨valueEq, restEq⟩ := success
    subst input
    refine ⟨body.takeWhile digit, ?_, ?_⟩
    · rw [← restEq]
      exact List.takeWhile_append_dropWhile.symm
    · rw [← valueEq]
      apply IntegerToken.nonnegative _ (taken_digits body nonempty canonical)
      · omega
      · simpa only [decide_eq_true_eq, Nat.not_le, DecimalValue] using bound
  | true =>
    simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, ite_true] at success original
    repeat first | (simp at success) | (split at success)
    rename_i nonempty width canonical notFloat nonzero bound
    obtain ⟨valueEq, restEq⟩ := success
    subst input
    refine ⟨'-' :: body.takeWhile digit, ?_, ?_⟩
    · rw [← restEq]
      exact congrArg (List.cons '-') List.takeWhile_append_dropWhile.symm
    · rw [← valueEq]
      apply IntegerToken.negative _ (taken_digits body nonempty canonical)
      · omega
      · have nz : DecimalValue (body.takeWhile digit) ≠ 0 := by
          simpa only [beq_iff_eq, DecimalValue] using nonzero
        omega
      · simpa only [decide_eq_true_eq, Nat.not_lt, DecimalValue] using bound

#print axioms integer_sound
#print axioms hex_sound
#print axioms escape_sound
#print axioms stringLoop_sound
#print axioms string_token_sound
#print axioms decoded_string_invariants
#print axioms consumeWord_sound
#print axioms consumeWord_complete
#print axioms ws_prefix
#check integer_sound
#check escape_sound
#check stringLoop_sound
#check string_token_sound
#check decoded_string_invariants
#check consumeWord_sound
#check consumeWord_complete
#check ws_prefix
end SciCert.Wire.Grammar
