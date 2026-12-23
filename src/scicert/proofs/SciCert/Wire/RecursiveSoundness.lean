import SciCert.Wire.ParserSoundness

/- Prefix semantics for the actual mutually recursive parser. Structural limits
   are proved in ResourceSoundness; completeness is a separate obligation. -/
namespace SciCert.Wire.Grammar

def ValuePrefix (input : List Char) (result : Parsed) : Prop :=
  ∃ token, input = token ++ result.rest ∧ Document token result.value

def ArrayPrefix (input : List Char) (acc : List Value) (result : Parsed) : Prop :=
  ∃ token values, input = token ++ (']' :: result.rest) ∧ Elements token values ∧
    values ≠ [] ∧ result.value = .array (acc.reverse ++ values)

def FreshAgainst (fields acc : List (String × Value)) : Prop :=
  ∀ field ∈ fields, ∀ prior ∈ acc, field.1 ≠ prior.1

def ObjectPrefix (input : List Char) (acc : List (String × Value)) (result : Parsed) : Prop :=
  ∃ token fields, input = token ++ ('}' :: result.rest) ∧ Members token fields ∧
    fields ≠ [] ∧ result.value = .object (acc.reverse ++ fields) ∧ FreshAgainst fields acc

def ValueSyntax (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input result,
    parseValue limits fuel depth nodes input = .ok result → ValuePrefix input result

def ArraySyntax (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input acc result,
    parseArray limits fuel depth nodes input acc = .ok result → ArrayPrefix input acc result

def ObjectSyntax (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input acc result,
    parseObject limits fuel depth nodes input acc = .ok result → ObjectPrefix input acc result

theorem white_append {left right : List Char} (h : White left) (t : White right) :
    White (left ++ right) := by
  induction h with
  | nil => exact t
  | cons c rest allowed tail ih => exact White.cons c _ allowed ih

theorem document_white_left {token white : List Char} {value : Value}
    (h : Document token value) (w : White white) : Document (white ++ token) value := by
  cases h with
  | framed left body right v l b r =>
    simpa [List.append_assoc] using Document.framed (white++left) body right value (white_append w l) b r

theorem document_white_right {token white : List Char} {value : Value}
    (h : Document token value) (w : White white) : Document (token ++ white) value := by
  cases h with
  | framed left body right v l b r =>
    simpa [List.append_assoc] using Document.framed left body (right++white) value l b (white_append r w)

theorem document_core {white body : List Char} {value : Value}
    (w : White white) (h : Core body value) : Document (white ++ body) value := by
  simpa using Document.framed white body [] value w h White.nil

theorem elements_white_left {token white : List Char} {values : List Value}
    (h : Elements token values) (w : White white) : Elements (white ++ token) values := by
  cases h with
  | empty token t => exact Elements.empty _ (white_append w t)
  | one token v item => exact Elements.one _ v (document_white_left item w)
  | more head tail v next vs hp tp =>
    simpa [List.append_assoc] using Elements.more (white++head) tail v next vs (document_white_left hp w) tp

theorem field_white_left {token white : List Char} {field : String × Value}
    (h : Field token field) (w : White white) : Field (white ++ token) field := by
  cases h with
  | entry left key middle value k v l kt m vt =>
    simpa [List.append_assoc] using Field.entry (white++left) key middle value k v (white_append w l) kt m vt

theorem members_white_left {token white : List Char} {fields : List (String × Value)}
    (h : Members token fields) (w : White white) : Members (white ++ token) fields := by
  cases h with
  | empty token t => exact Members.empty _ (white_append w t)
  | one token field item => exact Members.one _ field (field_white_left item w)
  | more head tail field next fields hp tp fresh =>
    simpa [List.append_assoc] using Members.more (white++head) tail field next fields (field_white_left hp w) tp fresh

theorem array_syntax_step {limits : Limits} {fuel : Nat}
    (pv : ValueSyntax limits fuel) (pa : ArraySyntax limits fuel) :
    ArraySyntax limits (fuel+1) := by
  intro depth nodes input acc result success
  rw [parseArray] at success
  cases parsed : parseValue limits fuel depth nodes input with
  | error error =>
    rw [parsed] at success
    change Except.error error = Except.ok result at success
    contradiction
  | ok next =>
    rw [parsed] at success
    change (match ws next.rest with
      | ']' :: tail => Except.ok (⟨.array (next.value::acc).reverse,tail,next.nodesLeft⟩ : Parsed)
      | ',' :: tail => parseArray limits fuel depth next.nodesLeft tail (next.value::acc)
      | _ => .error .syntax) = .ok result at success
    obtain ⟨headToken,headOriginal,headGrammar⟩ := pv depth nodes input next parsed
    obtain ⟨white,whiteOriginal,whiteGrammar⟩ := ws_prefix next.rest
    have headWithWhite := document_white_right headGrammar whiteGrammar
    split at success
    · rename_i tail ending
      rw [ending] at whiteOriginal
      simp only [Except.ok.injEq] at success
      subst result
      refine ⟨headToken++white,[next.value],?_,Elements.one _ _ headWithWhite,by simp,?_⟩
      · simp [headOriginal,whiteOriginal,List.append_assoc]
      · simp [List.reverse_cons]
    · rename_i tail ending
      rw [ending] at whiteOriginal
      obtain ⟨tailToken,values,tailOriginal,tailGrammar,nonempty,decoded⟩ :=
        pa depth next.nodesLeft tail (next.value::acc) result success
      cases values with
      | nil => contradiction
      | cons v vs =>
        refine ⟨(headToken++white)++[',']++tailToken,next.value::v::vs,?_,?_,by simp,?_⟩
        · simp [headOriginal,whiteOriginal,tailOriginal,List.append_assoc]
        · exact Elements.more _ _ next.value v vs headWithWhite tailGrammar
        · simpa [List.reverse_cons,List.append_assoc] using decoded
    · simp at success

theorem object_syntax_step {limits : Limits} {fuel : Nat}
    (pv : ValueSyntax limits fuel) (po : ObjectSyntax limits fuel) :
    ObjectSyntax limits (fuel+1) := by
  intro depth nodes input acc result success
  rw [parseObject] at success
  split at success
  · simp at success
  · split at success
    · simp at success
    · split at success
      · rename_i keyInput opening
        cases scanned : stringLoop limits.stringChars (fuel+1) keyInput [] 0 with
        | error error =>
          rw [scanned] at success
          change Except.error error = Except.ok result at success
          contradiction
        | ok decodedKey =>
          obtain ⟨key,keyRest⟩ := decodedKey
          rw [scanned] at success
          change (if acc.any (fun entry => entry.1 == key) then Except.error Error.duplicateKey
            else match ws keyRest with
              | ':' :: valueInput => do
                let next ← parseValue limits fuel depth (nodes-1) valueInput
                match ws next.rest with
                | '}' :: tail => .ok ⟨.object ((key,next.value)::acc).reverse,tail,next.nodesLeft⟩
                | ',' :: tail => parseObject limits fuel depth next.nodesLeft tail ((key,next.value)::acc)
                | _ => .error .syntax
              | _ => .error .syntax) = .ok result at success
          split at success
          · simp at success
          · rename_i uniqueCheck
            have keyFresh : ∀ prior ∈ acc, key ≠ prior.1 := by
              intro prior member same
              apply uniqueCheck
              exact List.any_eq_true.mpr ⟨prior,member,by simp [same]⟩
            split at success
            · rename_i valueInput colon
              cases parsed : parseValue limits fuel depth (nodes-1) valueInput with
              | error error =>
                rw [parsed] at success
                change Except.error error = Except.ok result at success
                contradiction
              | ok next =>
                rw [parsed] at success
                change (match ws next.rest with
                  | '}' :: tail => Except.ok (⟨.object ((key,next.value)::acc).reverse,tail,next.nodesLeft⟩ : Parsed)
                  | ',' :: tail => parseObject limits fuel depth next.nodesLeft tail ((key,next.value)::acc)
                  | _ => .error .syntax) = .ok result at success
                obtain ⟨keyBody,keyOriginal,keyGrammar,keyBound⟩ := string_token_sound scanned
                obtain ⟨left,leftOriginal,leftGrammar⟩ := ws_prefix input
                rw [opening] at leftOriginal
                obtain ⟨middle,middleOriginal,middleGrammar⟩ := ws_prefix keyRest
                rw [colon] at middleOriginal
                obtain ⟨valueToken,valueOriginal,valueGrammar⟩ := pv depth (nodes-1) valueInput next parsed
                obtain ⟨right,rightOriginal,rightGrammar⟩ := ws_prefix next.rest
                let token := left ++ ('"'::(keyBody++['"'])) ++ middle ++ [':'] ++ (valueToken++right)
                have fieldGrammar : Field token (key,next.value) :=
                  Field.entry left _ middle _ key next.value leftGrammar keyGrammar middleGrammar
                    (document_white_right valueGrammar rightGrammar)
                split at success
                · rename_i tail ending
                  rw [ending] at rightOriginal
                  simp only [Except.ok.injEq] at success
                  subst result
                  refine ⟨token,[(key,next.value)],?_,Members.one _ _ fieldGrammar,by simp,?_,?_⟩
                  · simp [token,leftOriginal,keyOriginal,middleOriginal,valueOriginal,rightOriginal,List.append_assoc]
                  · simp [List.reverse_cons]
                  · intro field member prior memberPrior
                    simp only [List.mem_singleton] at member
                    subst field
                    exact keyFresh prior memberPrior
                · rename_i tail ending
                  rw [ending] at rightOriginal
                  obtain ⟨tailToken,fields,tailOriginal,tailGrammar,nonempty,decoded,tailFresh⟩ :=
                    po depth next.nodesLeft tail ((key,next.value)::acc) result success
                  cases fields with
                  | nil => contradiction
                  | cons first fields =>
                    refine ⟨token++[',']++tailToken,(key,next.value)::first::fields,?_,?_,by simp,?_,?_⟩
                    · simp [token,leftOriginal,keyOriginal,middleOriginal,valueOriginal,rightOriginal,tailOriginal,List.append_assoc]
                    · apply Members.more _ _ (key,next.value) first fields fieldGrammar tailGrammar
                      intro field member
                      exact tailFresh field member (key,next.value) (by simp)
                    · simpa [List.reverse_cons,List.append_assoc] using decoded
                    · intro field member prior memberPrior
                      rcases List.mem_cons.mp member with same | member
                      · subst field; exact keyFresh prior memberPrior
                      · exact tailFresh field member prior (List.mem_cons_of_mem _ memberPrior)
                · simp at success
            · simp at success
      · simp at success

theorem value_syntax_step {limits : Limits} {fuel : Nat}
    (pa : ArraySyntax limits fuel) (po : ObjectSyntax limits fuel) :
    ValueSyntax limits (fuel+1) := by
  intro depth nodes input result success
  rw [parseValue] at success
  split at success
  · simp at success
  · split at success
    · simp at success
    · dsimp only at success
      obtain ⟨white,whiteOriginal,whiteGrammar⟩ := ws_prefix input
      split at success
      · simp at success
      · rename_i tail opening
        rw [opening] at whiteOriginal
        cases scanned : stringLoop limits.stringChars (fuel+1) tail [] 0 with
        | error error =>
          rw [scanned] at success
          change Except.error error = Except.ok result at success
          contradiction
        | ok pair =>
          obtain ⟨value,rest⟩ := pair
          rw [scanned] at success
          change Except.ok (⟨.string value,rest,nodes-1⟩ : Parsed) = .ok result at success
          simp only [Except.ok.injEq] at success
          subst result
          obtain ⟨body,original,grammar,bound⟩ := string_token_sound scanned
          refine ⟨white++('"'::(body++['"'])),?_,document_core whiteGrammar (Core.string _ value grammar)⟩
          simp [whiteOriginal,original,List.append_assoc]
      · rename_i tail opening
        rw [opening] at whiteOriginal
        split at success
        · simp at success
        · obtain ⟨innerWhite,innerOriginal,innerGrammar⟩ := ws_prefix tail
          split at success
          · rename_i rest ending
            rw [ending] at innerOriginal
            simp only [Except.ok.injEq] at success
            subst result
            refine ⟨white++('['::(innerWhite++[']'])),?_,
              document_core whiteGrammar (Core.array _ [] (Elements.empty _ innerGrammar))⟩
            simp [whiteOriginal,innerOriginal,List.append_assoc]
          · obtain ⟨token,values,original,grammar,nonempty,decoded⟩ := pa _ _ _ _ _ success
            rw [original] at innerOriginal
            unfold ValuePrefix
            rw [decoded]
            refine ⟨white++('['::((innerWhite++token)++[']'])),?_,
              document_core whiteGrammar (Core.array _ values (elements_white_left grammar innerGrammar))⟩
            simp [whiteOriginal,innerOriginal,List.append_assoc]
      · rename_i tail opening
        rw [opening] at whiteOriginal
        split at success
        · simp at success
        · obtain ⟨innerWhite,innerOriginal,innerGrammar⟩ := ws_prefix tail
          split at success
          · rename_i rest ending
            rw [ending] at innerOriginal
            simp only [Except.ok.injEq] at success
            subst result
            refine ⟨white++('{'::(innerWhite++['}'])),?_,
              document_core whiteGrammar (Core.object _ [] (Members.empty _ innerGrammar))⟩
            simp [whiteOriginal,innerOriginal,List.append_assoc]
          · obtain ⟨token,fields,original,grammar,nonempty,decoded,fresh⟩ := po _ _ _ _ _ success
            rw [original] at innerOriginal
            unfold ValuePrefix
            rw [decoded]
            refine ⟨white++('{'::((innerWhite++token)++['}'])),?_,
              document_core whiteGrammar (Core.object _ fields (members_white_left grammar innerGrammar))⟩
            simp [whiteOriginal,innerOriginal,List.append_assoc]
      · rename_i tail opening
        rw [opening] at whiteOriginal
        split at success
        · rename_i rest consumed
          simp only [Except.ok.injEq] at success
          subst result
          have original := consumeWord_sound consumed
          refine ⟨white++['t','r','u','e'],?_,document_core whiteGrammar Core.true⟩
          simp [whiteOriginal,original,List.append_assoc]
        · simp at success
      · rename_i tail opening
        rw [opening] at whiteOriginal
        split at success
        · rename_i rest consumed
          simp only [Except.ok.injEq] at success
          subst result
          have original := consumeWord_sound consumed
          refine ⟨white++['f','a','l','s','e'],?_,document_core whiteGrammar Core.false⟩
          simp [whiteOriginal,original,List.append_assoc]
        · simp at success
      · rename_i tail opening
        rw [opening] at whiteOriginal
        split at success
        · rename_i rest consumed
          simp only [Except.ok.injEq] at success
          subst result
          have original := consumeWord_sound consumed
          refine ⟨white++['n','u','l','l'],?_,document_core whiteGrammar Core.null⟩
          simp [whiteOriginal,original,List.append_assoc]
        · simp at success
      · split at success
        · cases scanned : integer (ws input) with
          | error error =>
            rw [scanned] at success
            change Except.error error = Except.ok result at success
            contradiction
          | ok pair =>
            obtain ⟨value,rest⟩ := pair
            rw [scanned] at success
            change Except.ok (⟨.integer value,rest,nodes-1⟩ : Parsed) = .ok result at success
            simp only [Except.ok.injEq] at success
            subst result
            obtain ⟨token,original,grammar⟩ := integer_sound scanned
            rw [original] at whiteOriginal
            refine ⟨white++token,?_,document_core whiteGrammar (Core.integer _ value grammar)⟩
            simpa [List.append_assoc] using whiteOriginal
        · simp at success

theorem recursive_syntax_sound (limits : Limits) (fuel : Nat) :
    ValueSyntax limits fuel ∧ ArraySyntax limits fuel ∧ ObjectSyntax limits fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro depth nodes input result success; simp [parseValue] at success
    · intro depth nodes input acc result success; simp [parseArray] at success
    · intro depth nodes input acc result success; simp [parseObject] at success
  | succ fuel ih =>
    exact ⟨value_syntax_step ih.2.1 ih.2.2,
      array_syntax_step ih.1 ih.2.1,object_syntax_step ih.1 ih.2.2⟩

theorem parseValue_syntax_sound {limits : Limits} {fuel depth nodes : Nat}
    {input : List Char} {result : Parsed}
    (success : parseValue limits fuel depth nodes input = .ok result) : ValuePrefix input result :=
  (recursive_syntax_sound limits fuel).1 depth nodes input result success

theorem parseArray_syntax_sound {limits : Limits} {fuel depth nodes : Nat}
    {input : List Char} {acc : List Value} {result : Parsed}
    (success : parseArray limits fuel depth nodes input acc = .ok result) : ArrayPrefix input acc result :=
  (recursive_syntax_sound limits fuel).2.1 depth nodes input acc result success

theorem parseObject_syntax_sound {limits : Limits} {fuel depth nodes : Nat}
    {input : List Char} {acc : List (String × Value)} {result : Parsed}
    (success : parseObject limits fuel depth nodes input acc = .ok result) : ObjectPrefix input acc result :=
  (recursive_syntax_sound limits fuel).2.2 depth nodes input acc result success

theorem parseBytes_grammar_sound {bytes : List UInt8} {limits : Limits} {value : Value}
    (success : parseBytes bytes limits = .ok value) : ByteDocument bytes value := by
  unfold parseBytes at success
  split at success
  · simp at success
  · split at success
    · simp at success
    · split at success
      · simp at success
      · split at success
        · simp at success
        · rename_i asciiCheck
          dsimp only at success
          cases decoded : parseValue limits (2*bytes.length+4) 0 limits.nodes
              (bytes.map fun b => Char.ofNat b.toNat) with
          | error error =>
            rw [decoded] at success
            change Except.error error = Except.ok value at success
            contradiction
          | ok result =>
            rw [decoded] at success
            change (if (ws result.rest).isEmpty then Except.ok result.value else .error Error.syntax) = .ok value at success
            split at success
            · rename_i endOfInput
              simp only [Except.ok.injEq] at success
              rw [← success]
              obtain ⟨token,original,grammar⟩ := parseValue_syntax_sound decoded
              obtain ⟨trailing,trailingOriginal,trailingGrammar⟩ := ws_prefix result.rest
              have empty : ws result.rest = [] := by simpa using endOfInput
              rw [empty,List.append_nil] at trailingOriginal
              refine ⟨?_,?_⟩
              · simpa [List.all_eq_true] using asciiCheck
              · rw [original,trailingOriginal]
                exact document_white_right grammar trailingGrammar
            · simp at success

theorem document_object_keys_unique {input : List Char} {fields : List (String × Value)}
    (h : Document input (.object fields)) : (fields.map Prod.fst).Nodup := by
  cases h with
  | framed left body right v l core r =>
    cases core with
    | object body fields items => exact members_unique items

theorem decoded_object_keys_unique {bytes : List UInt8} {limits : Limits}
    {fields : List (String × Value)} (success : parseBytes bytes limits = .ok (.object fields)) :
    (fields.map Prod.fst).Nodup :=
  document_object_keys_unique (parseBytes_grammar_sound success).2

#print axioms recursive_syntax_sound
#print axioms parseValue_syntax_sound
#print axioms parseArray_syntax_sound
#print axioms parseObject_syntax_sound
#print axioms parseBytes_grammar_sound
#print axioms decoded_object_keys_unique
#check parseValue_syntax_sound
#check parseArray_syntax_sound
#check parseObject_syntax_sound
#check parseBytes_grammar_sound
#check decoded_object_keys_unique
end SciCert.Wire.Grammar
