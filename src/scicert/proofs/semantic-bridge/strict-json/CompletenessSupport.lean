import LexicalCompleteness

namespace SciCert.Wire.Grammar

theorem ws_idempotent (input : List Char) : ws (ws input) = ws input := by
  induction input with
  | nil => rfl
  | cons c tail ih =>
    cases accepted : whitespace c with
    | false => simp [ws,accepted]
    | true => simpa [ws,List.dropWhile_cons,accepted] using ih

theorem parseValue_ws (limits : Limits) (fuel depth nodes : Nat) (input : List Char) :
    parseValue limits fuel depth nodes (ws input) = parseValue limits fuel depth nodes input := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [parseValue,ws_idempotent]

theorem parseArray_ws (limits : Limits) (fuel depth nodes : Nat) (input : List Char) (acc : List Value) :
    parseArray limits fuel depth nodes (ws input) acc = parseArray limits fuel depth nodes input acc := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [parseArray,parseValue_ws]

theorem parseObject_ws (limits : Limits) (fuel depth nodes : Nat) (input : List Char)
    (acc : List (String × Value)) :
    parseObject limits fuel depth nodes (ws input) acc = parseObject limits fuel depth nodes input acc := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [parseObject,ws_idempotent]

theorem parseValue_white_prefix {left : List Char} (white : White left)
    (limits : Limits) (fuel depth nodes : Nat) (input : List Char) :
    parseValue limits fuel depth nodes (left++input) = parseValue limits fuel depth nodes input := by
  calc
    _ = parseValue limits fuel depth nodes (ws (left++input)) := (parseValue_ws _ _ _ _ _).symm
    _ = parseValue limits fuel depth nodes (ws input) := by rw [white_ws_append white]
    _ = _ := parseValue_ws _ _ _ _ _

theorem white_json_separator {left : List Char} (white : White left) {rest : List Char}
    (boundary : JsonSeparator rest) : JsonSeparator (left++rest) := by
  cases white with
  | nil => exact boundary
  | cons c tail allowed remaining =>
    rcases allowed with rfl | rfl | rfl | rfl <;> simp [JsonSeparator]

theorem shape_nodes_positive {value : Value} {n d c : Nat} (shape : Shape value n d c) : 0 < n := by
  cases shape <;> omega

theorem digit_ne {c other : Char} (h : digit c = true) (notDigit : digit other = false) : c ≠ other := by
  intro same
  rw [same,notDigit] at h
  contradiction

theorem digit_not_white {c : Char} (h : digit c = true) : whitespace c = false := by
  cases white : whitespace c with
  | false => rfl
  | true =>
    have alternatives : c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
      simpa [whitespace,or_assoc] using white
    rcases alternatives with rfl | rfl | rfl | rfl <;> simp [digit] at h

def NumericHead (c : Char) : Prop := digit c = true ∨ c = '-'

theorem numeric_not_white {c : Char} (h : NumericHead c) : whitespace c = false := by
  rcases h with numeric | rfl
  · exact digit_not_white numeric
  · rfl

theorem numeric_not_keywords {c : Char} (h : NumericHead c) :
    c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ 'n' := by
  rcases h with numeric | rfl
  · exact ⟨digit_ne numeric rfl,digit_ne numeric rfl,digit_ne numeric rfl,
      digit_ne numeric rfl,digit_ne numeric rfl,digit_ne numeric rfl⟩
  · decide

theorem integer_token_head {token : List Char} {value : Int} (h : IntegerToken token value) :
    ∃ head tail, token = head::tail ∧ NumericHead head := by
  cases h with
  | nonnegative digits valid width bound =>
    cases token with
    | nil => simp [Digits] at valid
    | cons c cs =>
      refine ⟨c,cs,rfl,Or.inl ?_⟩
      simpa [digit] using valid.2.1 c (by simp)
  | negative digits valid width nonzero bound => exact ⟨'-',digits,rfl,Or.inr rfl⟩

def CoreAcceptance (input : List Char) (value : Value) : Prop :=
  ∀ (limits : Limits) n d c depth nodes fuel rest,
    Shape value n d c → n ≤ nodes → depth+d ≤ limits.depth → c ≤ limits.stringChars →
    2*input.length+2 ≤ fuel → JsonSeparator rest →
    parseValue limits fuel depth nodes (input++rest) = .ok ⟨value,rest,nodes-n⟩

def DocumentAcceptance (input : List Char) (value : Value) : Prop :=
  ∀ (limits : Limits) n d c depth nodes fuel rest,
    Shape value n d c → n ≤ nodes → depth+d ≤ limits.depth → c ≤ limits.stringChars →
    2*input.length+2 ≤ fuel → JsonSeparator rest →
    ∃ remaining, parseValue limits fuel depth nodes (input++rest) = .ok ⟨value,remaining,nodes-n⟩ ∧
      ws remaining = ws rest

theorem document_acceptance_framed {left body right : List Char} {value : Value}
    (l : White left) (r : White right) (core : CoreAcceptance body value) :
    DocumentAcceptance (left++body++right) value := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  have parse := core limits n d c depth nodes fuel (right++rest) shape count bound chars
    (by simp only [List.length_append] at enough; omega) (white_json_separator r separator)
  refine ⟨right++rest,?_,white_ws_append r rest⟩
  simpa only [List.append_assoc,parseValue_white_prefix l] using parse

theorem integer_core_acceptance {input : List Char} {value : Int}
    (grammar : IntegerToken input value) : CoreAcceptance input (.integer value) := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | integer =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    have parsed := integer_at_json_separator_complete grammar rest separator
    obtain ⟨head,tail,original,numeric⟩ := integer_token_head grammar
    have notWhite := numeric_not_white numeric
    obtain ⟨notQuote,notSquare,notBrace,notTrue,notFalse,notNull⟩ := numeric_not_keywords numeric
    have guard : digit head = true ∨ head = '-' := numeric
    rw [original] at parsed
    simp only [List.cons_append] at parsed
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp [parseValue,depthValid,notZero,original,ws,notWhite,guard]
      rw [parsed]
      rfl

theorem string_core_acceptance {input : List Char} {value : String}
    (grammar : StringToken input value) : CoreAcceptance input (.string value) := by
  intro limits n d c depth nodes fuel rest shape count bound capacity enough separator
  cases shape with
  | string =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    obtain ⟨body,letters,derivation,original,rfl⟩ := grammar
    have size := characters_length_le derivation
    rw [original] at enough
    simp only [List.length_cons,List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      have scanned := stringLoop_complete derivation limits.stringChars (fuel+1) 0 [] rest
        (by simpa using capacity) (by omega)
      simp [original,List.append_assoc,parseValue,depthValid,notZero,ws,whitespace,scanned]
      rfl

theorem true_core_acceptance : CoreAcceptance ['t','r','u','e'] (.bool true) := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | bool =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    cases fuel with
    | zero => omega
    | succ fuel => simp [parseValue,depthValid,notZero,ws,whitespace,consumeWord]

theorem false_core_acceptance : CoreAcceptance ['f','a','l','s','e'] (.bool false) := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | bool =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    cases fuel with
    | zero => omega
    | succ fuel => simp [parseValue,depthValid,notZero,ws,whitespace,consumeWord]

theorem null_core_acceptance : CoreAcceptance ['n','u','l','l'] .null := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | null =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    cases fuel with
    | zero => omega
    | succ fuel => simp [parseValue,depthValid,notZero,ws,whitespace,consumeWord]

#print axioms parseValue_ws
#print axioms parseArray_ws
#print axioms parseObject_ws
#print axioms document_acceptance_framed
#print axioms integer_core_acceptance
#print axioms string_core_acceptance
end SciCert.Wire.Grammar
