import CompletenessSupport

namespace SciCert.Wire.Grammar

def ArrayAcceptance (input : List Char) (values : List Value) : Prop :=
  ∀ (limits : Limits) n d c depth nodes fuel rest acc,
    Shapes values n d c → values ≠ [] → n ≤ nodes → depth+d ≤ limits.depth → c ≤ limits.stringChars →
    2*input.length+3 ≤ fuel →
    parseArray limits fuel depth nodes (input++(']'::rest)) acc =
      .ok ⟨.array (acc.reverse++values),rest,nodes-n⟩

def MembersAcceptance (input : List Char) (fields : List (String × Value)) : Prop :=
  ∀ (limits : Limits) n d c depth nodes fuel rest acc,
    FieldShapes fields n d c → fields ≠ [] → FreshAgainst fields acc →
    n ≤ nodes → depth+d ≤ limits.depth → c ≤ limits.stringChars → 2*input.length+3 ≤ fuel →
    parseObject limits fuel depth nodes (input++('}'::rest)) acc =
      .ok ⟨.object (acc.reverse++fields),rest,nodes-n⟩

def FieldRun (input : List Char) (field : String × Value) : Prop :=
  ∀ (limits : Limits) n d c depth nodes fuel rest acc,
    Shape field.2 n d c → n+1 ≤ nodes → depth+d ≤ limits.depth →
    field.1.length ≤ limits.stringChars → c ≤ limits.stringChars →
    2*input.length+3 ≤ fuel → JsonSeparator rest →
    (∀ prior ∈ acc, field.1 ≠ prior.1) →
    parseObject limits fuel depth nodes (input++rest) acc =
      match ws rest with
      | '}'::tail => .ok ⟨.object (field::acc).reverse,tail,nodes-(n+1)⟩
      | ','::tail => parseObject limits (fuel-1) depth (nodes-(n+1)) tail (field::acc)
      | _ => .error .syntax

theorem shapes_singleton {value : Value} {n d c : Nat} (h : Shapes [value] n d c) :
    Shape value n d c := by
  cases h with
  | cons v vs nv dv cv ns ds cs head tail =>
    cases tail with
    | nil => simpa using head

theorem elements_empty_acceptance (input : List Char) : ArrayAcceptance input [] := by
  intro limits n d c depth nodes fuel rest acc shape nonempty
  contradiction

theorem elements_one_acceptance {input : List Char} {value : Value}
    (item : DocumentAcceptance input value) : ArrayAcceptance input [value] := by
  intro limits n d c depth nodes fuel rest acc shape nonempty count bound chars enough
  have valueShape := shapes_singleton shape
  cases fuel with
  | zero => omega
  | succ fuel =>
    obtain ⟨remaining,parsed,ending⟩ := item limits n d c depth nodes fuel (']'::rest)
      valueShape count bound chars (by omega) (by simp [JsonSeparator])
    have ending' : ws remaining = ']'::rest := by simpa [ws,whitespace] using ending
    rw [parseArray,parsed]
    change (match ws remaining with
      | ']'::tail => Except.ok (⟨.array (value::acc).reverse,tail,nodes-n⟩ : Parsed)
      | ','::tail => parseArray limits fuel depth (nodes-n) tail (value::acc)
      | _ => .error .syntax) = .ok _
    rw [ending']
    simp [List.reverse_cons]

theorem elements_more_acceptance {head tail : List Char} {value next : Value} {values : List Value}
    (item : DocumentAcceptance head value) (remaining : ArrayAcceptance tail (next::values)) :
    ArrayAcceptance (head++[',']++tail) (value::next::values) := by
  intro limits n d c depth nodes fuel rest acc shape nonempty count bound chars enough
  cases shape with
  | cons v vs nv dv cv ns ds cs headShape tailShape =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_append,List.length_singleton] at enough
      obtain ⟨after,parsed,ending⟩ := item limits nv dv cv depth nodes fuel (','::(tail++(']'::rest)))
        headShape (by omega) (by omega) (by omega) (by omega) (by simp [JsonSeparator])
      have ending' : ws after = ','::(tail++(']'::rest)) := by simpa [ws,whitespace] using ending
      have recurse := remaining limits ns ds cs depth (nodes-nv) fuel rest (value::acc)
        tailShape (by simp) (by omega) (by omega) (by omega) (by omega)
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      rw [parseArray,parsed]
      change (match ws after with
        | ']'::tail => Except.ok (⟨.array (value::acc).reverse,tail,nodes-nv⟩ : Parsed)
        | ','::tail => parseArray limits fuel depth (nodes-nv) tail (value::acc)
        | _ => .error .syntax) = .ok _
      simp only [ending']
      rw [recurse]
      simp [List.reverse_cons,List.append_assoc,Nat.sub_sub]

theorem parseObject_white_prefix {left : List Char} (white : White left)
    (limits : Limits) (fuel depth nodes : Nat) (input : List Char) (acc : List (String × Value)) :
    parseObject limits fuel depth nodes (left++input) acc = parseObject limits fuel depth nodes input acc := by
  calc
    _ = parseObject limits fuel depth nodes (ws (left++input)) acc := (parseObject_ws _ _ _ _ _ _).symm
    _ = parseObject limits fuel depth nodes (ws input) acc := by rw [white_ws_append white]
    _ = _ := parseObject_ws _ _ _ _ _ _

theorem string_token_encoded_length {input : List Char} {value : String}
    (grammar : StringToken input value) : value.length+2 ≤ input.length := by
  obtain ⟨body,chars,derivation,original,rfl⟩ := grammar
  have length := characters_length_le derivation
  rw [original]
  simp only [String.length_mk,List.length_cons,List.length_append]
  omega

theorem key_no_duplicate {key : String} {acc : List (String × Value)}
    (fresh : ∀ prior ∈ acc, key ≠ prior.1) : acc.any (fun entry => entry.1 == key) = false := by
  cases result : acc.any (fun entry => entry.1 == key) with
  | false => rfl
  | true =>
    obtain ⟨prior,member,same⟩ := List.any_eq_true.mp result
    have equal : prior.1 = key := by simpa using same
    exact False.elim (fresh prior member equal.symm)

theorem field_run_framed {left key middle input : List Char} {name : String} {value : Value}
    (leftWhite : White left) (keyGrammar : StringToken key name) (middleWhite : White middle)
    (item : DocumentAcceptance input value) :
    FieldRun (left++key++middle++[':']++input) (name,value) := by
  intro limits n d c depth nodes fuel rest acc shape count bound keyBound chars enough separator fresh
  have depthValid : ¬ depth > limits.depth := by omega
  have notZero : nodes ≠ 0 := by omega
  have noDuplicate := key_no_duplicate fresh
  have keyLength := string_token_encoded_length keyGrammar
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [List.length_append,List.length_singleton] at enough
    obtain ⟨remaining,parsed,ending⟩ := item limits n d c depth (nodes-1) fuel rest shape
      (by omega) bound chars (by omega) separator
    obtain ⟨body,original,scanned⟩ := string_token_complete keyGrammar limits.stringChars (fuel+1)
      (middle++(':'::(input++rest))) keyBound (by omega)
    have colon : ws (middle++(':'::(input++rest))) = ':'::(input++rest) := by
      rw [white_ws_append middleWhite]
      rfl
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [parseObject_white_prefix leftWhite,original]
    simp only [List.cons_append,List.append_assoc,List.nil_append]
    rw [parseObject]
    simp only [depthValid,notZero,beq_iff_eq,if_false]
    change (do
      let (key,tail) ← stringLoop limits.stringChars (fuel+1) (body++('"'::(middle++(':'::(input++rest))))) [] 0
      if acc.any (fun entry => entry.1 == key) then Except.error Error.duplicateKey
      else match ws tail with
        | ':'::valueInput => do
          let next ← parseValue limits fuel depth (nodes-1) valueInput
          match ws next.rest with
          | '}'::tail => .ok (⟨.object ((key,next.value)::acc).reverse,tail,next.nodesLeft⟩ : Parsed)
          | ','::tail => parseObject limits fuel depth next.nodesLeft tail ((key,next.value)::acc)
          | _ => .error .syntax
        | _ => .error .syntax) = _
    rw [scanned]
    change (if acc.any (fun entry => entry.1 == name) then Except.error Error.duplicateKey
      else match ws (middle++(':'::(input++rest))) with
        | ':'::valueInput => do
          let next ← parseValue limits fuel depth (nodes-1) valueInput
          match ws next.rest with
          | '}'::tail => .ok (⟨.object ((name,next.value)::acc).reverse,tail,next.nodesLeft⟩ : Parsed)
          | ','::tail => parseObject limits fuel depth next.nodesLeft tail ((name,next.value)::acc)
          | _ => .error .syntax
        | _ => .error .syntax) = _
    simp only [noDuplicate,Bool.false_eq_true,if_false,colon]
    rw [parsed]
    change (match ws remaining with
      | '}'::tail => Except.ok (⟨.object ((name,value)::acc).reverse,tail,nodes-1-n⟩ : Parsed)
      | ','::tail => parseObject limits fuel depth (nodes-1-n) tail ((name,value)::acc)
      | _ => .error .syntax) = _
    rw [ending]
    simp [Nat.sub_sub,Nat.add_comm]

theorem members_empty_acceptance (input : List Char) : MembersAcceptance input [] := by
  intro limits n d c depth nodes fuel rest acc shape nonempty
  contradiction

theorem members_one_acceptance {input : List Char} {field : String × Value}
    (item : FieldRun input field) : MembersAcceptance input [field] := by
  intro limits n d c depth nodes fuel rest acc shape nonempty fresh count bound chars enough
  cases shape with
  | cons k v vs nv dv cv ns ds cs valueShape tailShape =>
    cases tailShape with
    | nil =>
      have parsed := item limits nv dv cv depth nodes fuel ('}'::rest) acc valueShape
        (by omega) (by omega) (by dsimp only; omega) (by omega) enough (by simp [JsonSeparator])
        (fun prior member => fresh (k,v) (by simp) prior member)
      simpa [ws,whitespace,List.reverse_cons] using parsed

theorem members_more_acceptance {head tail : List Char} {field next : String × Value} {fields : List (String × Value)}
    (item : FieldRun head field) (remaining : MembersAcceptance tail (next::fields))
    (unique : ∀ entry ∈ next::fields, entry.1 ≠ field.1) :
    MembersAcceptance (head++[',']++tail) (field::next::fields) := by
  intro limits n d c depth nodes fuel rest acc shape nonempty fresh count bound chars enough
  cases shape with
  | cons key value vs nv dv cv ns ds cs valueShape tailShape =>
    have currentFresh : ∀ prior ∈ acc, key ≠ prior.1 := fun prior member => fresh (key,value) (by simp) prior member
    have tailFresh : FreshAgainst (next::fields) ((key,value)::acc) := by
      intro entry member prior before
      rcases List.mem_cons.mp before with rfl | before
      · exact unique entry member
      · exact fresh entry (List.mem_cons_of_mem _ member) prior before
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_append,List.length_singleton] at enough
      have parsed := item limits nv dv cv depth nodes (fuel+1) (','::(tail++('}'::rest))) acc valueShape
        (by omega) (by omega) (by dsimp only; omega) (by omega) (by omega) (by simp [JsonSeparator]) currentFresh
      have recurse := remaining limits ns ds cs depth (nodes-(nv+1)) fuel rest ((key,value)::acc)
        tailShape (by simp) tailFresh (by omega) (by omega) (by omega) (by omega)
      simp only [List.append_assoc,List.cons_append,List.nil_append]
      simp [ws,whitespace] at parsed
      rw [parsed,recurse]
      simp [List.reverse_cons,List.append_assoc,Nat.sub_sub,Nat.add_assoc]

theorem square_value_rejects (limits : Limits) (fuel depth nodes : Nat) (rest : List Char) (result : Parsed) :
    parseValue limits fuel depth nodes (']'::rest) ≠ .ok result := by
  intro success
  cases fuel with
  | zero => simp [parseValue] at success
  | succ fuel =>
    simp [parseValue,ws,whitespace,digit] at success
    repeat first | (simp at success) | (split at success)

theorem square_array_rejects (limits : Limits) (fuel depth nodes : Nat) (rest : List Char)
    (acc : List Value) (result : Parsed) : parseArray limits fuel depth nodes (']'::rest) acc ≠ .ok result := by
  intro success
  cases fuel with
  | zero => simp [parseArray] at success
  | succ fuel =>
    rw [parseArray] at success
    cases parsed : parseValue limits fuel depth nodes (']'::rest) with
    | error error =>
      rw [parsed] at success
      change Except.error error = Except.ok result at success
      contradiction
    | ok value => exact square_value_rejects limits fuel depth nodes rest value parsed

theorem brace_object_rejects (limits : Limits) (fuel depth nodes : Nat) (rest : List Char)
    (acc : List (String × Value)) (result : Parsed) :
    parseObject limits fuel depth nodes ('}'::rest) acc ≠ .ok result := by
  intro success
  cases fuel with
  | zero => simp [parseObject] at success
  | succ fuel =>
    simp [parseObject,ws,whitespace] at success
    repeat first | (simp at success) | (split at success)

theorem array_core_acceptance {input : List Char} {values : List Value}
    (grammar : Elements input values) (item : ArrayAcceptance input values) :
    CoreAcceptance ('['::(input++[']'])) (.array values) := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | array values nc dc cc children =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notDeep : ¬ depth ≥ limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    have opening : ws ('['::(input++(']'::rest))) = '['::(input++(']'::rest)) := rfl
    simp only [List.length_cons,List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.cons_append,List.append_assoc,List.nil_append]
      rw [parseValue]
      simp only [depthValid,notZero,beq_iff_eq,if_false,opening,notDeep]
      cases values with
      | nil =>
        cases children with
        | nil =>
          cases grammar with
          | empty input white =>
            have ending : ws (input++(']'::rest)) = ']'::rest := by rw [white_ws_append white]; rfl
            simp only [ending]
      | cons first values =>
        have parsed := item limits nc dc c (depth+1) (nodes-1) fuel rest [] children
          (by simp) (by omega) (by omega) chars (by omega)
        have trimmed : parseArray limits fuel (depth+1) (nodes-1) (ws (input++(']'::rest))) [] =
            .ok ⟨.array (first::values),rest,nodes-1-nc⟩ := by
          rw [parseArray_ws]
          simpa using parsed
        split
        · rename_i tail ending
          rw [ending] at trimmed
          exact False.elim (square_array_rejects _ _ _ _ _ _ _ trimmed)
        · simpa [Nat.sub_sub,Nat.add_comm] using trimmed

theorem object_core_acceptance {input : List Char} {fields : List (String × Value)}
    (grammar : Members input fields) (item : MembersAcceptance input fields) :
    CoreAcceptance ('{'::(input++['}'])) (.object fields) := by
  intro limits n d c depth nodes fuel rest shape count bound chars enough separator
  cases shape with
  | object fields nc dc cc children =>
    have depthValid : ¬ depth > limits.depth := by omega
    have notDeep : ¬ depth ≥ limits.depth := by omega
    have notZero : nodes ≠ 0 := by omega
    have opening : ws ('{'::(input++('}'::rest))) = '{'::(input++('}'::rest)) := rfl
    simp only [List.length_cons,List.length_append] at enough
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.cons_append,List.append_assoc,List.nil_append]
      rw [parseValue]
      simp only [depthValid,notZero,beq_iff_eq,if_false,opening,notDeep]
      cases fields with
      | nil =>
        cases children with
        | nil =>
          cases grammar with
          | empty input white =>
            have ending : ws (input++('}'::rest)) = '}'::rest := by rw [white_ws_append white]; rfl
            simp only [ending]
      | cons first fields =>
        have parsed := item limits nc dc c (depth+1) (nodes-1) fuel rest [] children
          (by simp) (by simp [FreshAgainst]) (by omega) (by omega) chars (by omega)
        have trimmed : parseObject limits fuel (depth+1) (nodes-1) (ws (input++('}'::rest))) [] =
            .ok ⟨.object (first::fields),rest,nodes-1-nc⟩ := by
          rw [parseObject_ws]
          simpa using parsed
        split
        · rename_i tail ending
          rw [ending] at trimmed
          exact False.elim (brace_object_rejects _ _ _ _ _ _ _ trimmed)
        · simpa [Nat.sub_sub,Nat.add_comm] using trimmed

#print axioms elements_one_acceptance
#print axioms elements_more_acceptance
#print axioms field_run_framed
#print axioms members_one_acceptance
#print axioms members_more_acceptance
#print axioms array_core_acceptance
#print axioms object_core_acceptance
end SciCert.Wire.Grammar
