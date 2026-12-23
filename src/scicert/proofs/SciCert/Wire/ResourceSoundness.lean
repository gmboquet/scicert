import SciCert.Wire.RecursiveSoundness

/- Universal structural JSON limits and complete DecoderSound. This proves no
   CPU/memory bound, completeness, object identity or scientific typing claim. -/
namespace SciCert.Wire.Grammar

theorem shapes_append {xs ys : List Value} {n d c ns ds cs : Nat}
    (h : Shapes xs n d c) (t : Shapes ys ns ds cs) :
    Shapes (xs++ys) (n+ns) (max d ds) (max c cs) := by
  apply Shapes.recOn
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun xs n d c _ => ∀ ys ns ds cs, Shapes ys ns ds cs →
      Shapes (xs++ys) (n+ns) (max d ds) (max c cs))
    (motive_3 := fun _ _ _ _ _ => True) h
  all_goals try (intros; exact True.intro)
  · intro ys ns ds cs t
    simpa using t
  · intro v vs nv dv cv nr dr cr vh vt ignored ih ys ns ds cs t
    simpa [Nat.add_assoc,Nat.max_assoc] using
      Shapes.cons v (vs++ys) nv dv cv (nr+ns) (max dr ds) (max cr cs) vh (ih ys ns ds cs t)
  · exact t

theorem fieldShapes_append {xs ys : List (String × Value)} {n d c ns ds cs : Nat}
    (h : FieldShapes xs n d c) (t : FieldShapes ys ns ds cs) :
    FieldShapes (xs++ys) (n+ns) (max d ds) (max c cs) := by
  apply FieldShapes.recOn
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun xs n d c _ => ∀ ys ns ds cs, FieldShapes ys ns ds cs →
      FieldShapes (xs++ys) (n+ns) (max d ds) (max c cs)) h
  all_goals try (intros; exact True.intro)
  · intro ys ns ds cs t
    simpa using t
  · intro k v vs nv dv cv nr dr cr vh vt ignored ih ys ns ds cs t
    simpa [Nat.add_assoc,Nat.max_assoc] using
      FieldShapes.cons k v (vs++ys) nv dv cv (nr+ns) (max dr ds) (max cr cs) vh (ih ys ns ds cs t)
  · exact t

def ValueResources (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input result,
    parseValue limits fuel depth nodes input = .ok result →
    ∃ n d c, Shape result.value n d c ∧ n+result.nodesLeft=nodes ∧
      depth+d ≤ limits.depth ∧ c ≤ limits.stringChars

def ArrayResources (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input acc result na da ca,
    Shapes acc.reverse na da ca → depth+da ≤ limits.depth → ca ≤ limits.stringChars →
    parseArray limits fuel depth nodes input acc = .ok result →
    ∃ values n d c, result.value = .array values ∧ Shapes values n d c ∧
      n+result.nodesLeft=na+nodes ∧ depth+d ≤ limits.depth ∧ c ≤ limits.stringChars

def ObjectResources (limits : Limits) (fuel : Nat) : Prop :=
  ∀ depth nodes input acc result na da ca,
    FieldShapes acc.reverse na da ca → depth+da ≤ limits.depth → ca ≤ limits.stringChars →
    parseObject limits fuel depth nodes input acc = .ok result →
    ∃ fields n d c, result.value = .object fields ∧ FieldShapes fields n d c ∧
      n+result.nodesLeft=na+nodes ∧ depth+d ≤ limits.depth ∧ c ≤ limits.stringChars

theorem array_resources_step {limits : Limits} {fuel : Nat}
    (pv : ValueResources limits fuel) (pa : ArrayResources limits fuel) :
    ArrayResources limits (fuel+1) := by
  intro depth nodes input acc result na da ca accShape accDepth accChars success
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
    obtain ⟨nv,dv,cv,valueShape,valueNodes,valueDepth,valueChars⟩ := pv _ _ _ _ parsed
    have singletonShape : Shapes [next.value] nv dv cv := by
      simpa using Shapes.cons next.value [] nv dv cv 0 0 0 valueShape Shapes.nil
    have combined : Shapes (next.value::acc).reverse (na+nv) (max da dv) (max ca cv) := by
      simpa [List.reverse_cons] using shapes_append accShape singletonShape
    have combinedDepth : depth+max da dv ≤ limits.depth := by omega
    have combinedChars : max ca cv ≤ limits.stringChars := by omega
    split at success
    · simp only [Except.ok.injEq] at success
      subst result
      exact ⟨_,_,_,_,rfl,combined,by (try dsimp only); omega,combinedDepth,combinedChars⟩
    · obtain ⟨values,n,d,c,decoded,shape,count,bound,chars⟩ :=
        pa _ _ _ _ _ _ _ _ combined combinedDepth combinedChars success
      exact ⟨values,n,d,c,decoded,shape,by omega,bound,chars⟩
    · simp at success

theorem object_resources_step {limits : Limits} {fuel : Nat}
    (pv : ValueResources limits fuel) (po : ObjectResources limits fuel) :
    ObjectResources limits (fuel+1) := by
  intro depth nodes input acc result na da ca accShape accDepth accChars success
  rw [parseObject] at success
  split at success
  · simp at success
  · split at success
    · simp at success
    · rename_i nodesAvailable
      have positive : 0 < nodes := by
        have ne : nodes ≠ 0 := by simpa using nodesAvailable
        omega
      split at success
      · rename_i keyInput opening
        cases scanned : stringLoop limits.stringChars (fuel+1) keyInput [] 0 with
        | error error =>
          rw [scanned] at success
          change Except.error error = Except.ok result at success
          contradiction
        | ok pair =>
          obtain ⟨key,keyRest⟩ := pair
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
          · split at success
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
                have keyBound := (decoded_string_invariants scanned).1
                obtain ⟨nv,dv,cv,valueShape,valueNodes,valueDepth,valueChars⟩ := pv _ _ _ _ parsed
                have singletonShape : FieldShapes [(key,next.value)] (nv+1) dv (max key.length cv) := by
                  simpa using FieldShapes.cons key next.value [] nv dv cv 0 0 0 valueShape FieldShapes.nil
                have combined : FieldShapes ((key,next.value)::acc).reverse
                    (na+(nv+1)) (max da dv) (max ca (max key.length cv)) := by
                  simpa [List.reverse_cons] using fieldShapes_append accShape singletonShape
                have combinedDepth : depth+max da dv ≤ limits.depth := by omega
                have combinedChars : max ca (max key.length cv) ≤ limits.stringChars := by omega
                split at success
                · simp only [Except.ok.injEq] at success
                  subst result
                  exact ⟨_,_,_,_,rfl,combined,by (try dsimp only); omega,combinedDepth,combinedChars⟩
                · obtain ⟨fields,n,d,c,decoded,shape,count,bound,chars⟩ :=
                    po _ _ _ _ _ _ _ _ combined combinedDepth combinedChars success
                  exact ⟨fields,n,d,c,decoded,shape,by omega,bound,chars⟩
                · simp at success
            · simp at success
      · simp at success

theorem value_resources_step {limits : Limits} {fuel : Nat}
    (pa : ArrayResources limits fuel) (po : ObjectResources limits fuel) :
    ValueResources limits (fuel+1) := by
  intro depth nodes input result success
  rw [parseValue] at success
  split at success
  · simp at success
  · rename_i depthAllowed
    have depthBound : depth ≤ limits.depth := by omega
    split at success
    · simp at success
    · rename_i nodesAvailable
      have positive : 0 < nodes := by
        have ne : nodes ≠ 0 := by simpa using nodesAvailable
        omega
      dsimp only at success
      split at success
      · simp at success
      · rename_i tail opening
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
          have chars := (decoded_string_invariants scanned).1
          exact ⟨1,0,value.length,Shape.string value,by (try dsimp only); omega,by (try dsimp only); omega,chars⟩
      · split at success
        · simp at success
        · split at success
          · simp only [Except.ok.injEq] at success
            subst result
            exact ⟨1,1,0,Shape.array [] 0 0 0 Shapes.nil,
              by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
          · obtain ⟨values,n,d,c,decoded,shape,count,bound,chars⟩ :=
              pa _ _ _ [] _ 0 0 0 Shapes.nil (by omega) (Nat.zero_le _) success
            refine ⟨n+1,d+1,c,?_,by omega,by omega,chars⟩
            rw [decoded]
            exact Shape.array values n d c shape
      · split at success
        · simp at success
        · split at success
          · simp only [Except.ok.injEq] at success
            subst result
            exact ⟨1,1,0,Shape.object [] 0 0 0 FieldShapes.nil,
              by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
          · obtain ⟨fields,n,d,c,decoded,shape,count,bound,chars⟩ :=
              po _ _ _ [] _ 0 0 0 FieldShapes.nil (by omega) (Nat.zero_le _) success
            refine ⟨n+1,d+1,c,?_,by omega,by omega,chars⟩
            rw [decoded]
            exact Shape.object fields n d c shape
      · split at success
        · simp only [Except.ok.injEq] at success
          subst result
          exact ⟨1,0,0,Shape.bool true,by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
        · simp at success
      · split at success
        · simp only [Except.ok.injEq] at success
          subst result
          exact ⟨1,0,0,Shape.bool false,by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
        · simp at success
      · split at success
        · simp only [Except.ok.injEq] at success
          subst result
          exact ⟨1,0,0,Shape.null,by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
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
            exact ⟨1,0,0,Shape.integer value,by (try dsimp only); omega,by (try dsimp only); omega,Nat.zero_le _⟩
        · simp at success

theorem recursive_resources_sound (limits : Limits) (fuel : Nat) :
    ValueResources limits fuel ∧ ArrayResources limits fuel ∧ ObjectResources limits fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_⟩
    · intro depth nodes input result success; simp [parseValue] at success
    · intro depth nodes input acc result na da ca shape depthBound charsBound success
      simp [parseArray] at success
    · intro depth nodes input acc result na da ca shape depthBound charsBound success
      simp [parseObject] at success
  | succ fuel ih =>
    exact ⟨value_resources_step ih.2.1 ih.2.2,
      array_resources_step ih.1 ih.2.1,object_resources_step ih.1 ih.2.2⟩

theorem parseValue_resources_sound {limits : Limits} {fuel depth nodes : Nat}
    {input : List Char} {result : Parsed}
    (success : parseValue limits fuel depth nodes input = .ok result) :
    ∃ n d c, Shape result.value n d c ∧ n+result.nodesLeft=nodes ∧
      depth+d ≤ limits.depth ∧ c ≤ limits.stringChars :=
  (recursive_resources_sound limits fuel).1 depth nodes input result success

theorem parseBytes_resources_sound {bytes : List UInt8} {limits : Limits} {value : Value}
    (success : parseBytes bytes limits = .ok value) : Admissible limits bytes value := by
  unfold parseBytes at success
  split at success
  · simp at success
  · rename_i validLimits
    have positiveLimits : 0 < limits.bytes ∧ 0 < limits.depth ∧ 0 < limits.nodes ∧ 0 < limits.stringChars := by
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at validLimits
      omega
    split at success
    · simp at success
    · rename_i byteLimit
      have byteBound : bytes.length ≤ limits.bytes := by omega
      split at success
      · simp at success
      · split at success
        · simp at success
        · dsimp only at success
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
            · simp only [Except.ok.injEq] at success
              rw [← success]
              obtain ⟨n,d,c,shape,count,depthBound,charsBound⟩ := parseValue_resources_sound decoded
              exact ⟨positiveLimits.1,positiveLimits.2.1,positiveLimits.2.2.1,positiveLimits.2.2.2,
                byteBound,n,d,c,shape,by omega,by omega,charsBound⟩
            · simp at success

/-- The full required soundness proposition: every accepted byte packet has its
    independent grammar meaning AND satisfies all declared structural limits.
    Completeness, operational cost and scientific typing remain separate. -/
theorem decoder_sound : DecoderSound := by
  intro bytes limits value success
  exact ⟨parseBytes_grammar_sound success,parseBytes_resources_sound success⟩

#print axioms recursive_resources_sound
#print axioms parseValue_resources_sound
#print axioms parseBytes_resources_sound
#print axioms decoder_sound
#check parseValue_resources_sound
#check parseBytes_resources_sound
#check decoder_sound
#print DecoderSound
end SciCert.Wire.Grammar
