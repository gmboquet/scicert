import NormalizationResources
namespace SciCert.Wire.Canonical
open Grammar

private theorem nat_sum_perm {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons value p ih => simp only [List.sum_cons,ih]
  | swap a b tail => simp only [List.sum_cons,Nat.add_left_comm]
  | trans p q ih it => exact ih.trans it

def fieldSize (field : String × Value) : Nat := (quote field.1).length+1+(render field.2).length

theorem renderValues_size (values : List Value) :
    (renderValues values).length = (values.map (fun v => (render v).length)).sum+(values.length-1) := by
  induction values with
  | nil => rfl
  | cons value tail ih =>
    cases tail with
    | nil => simp [renderValues]
    | cons next rest =>
      simp only [renderValues,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
      rw [ih]
      simp only [List.length_cons,List.length_nil,List.map_cons,List.sum_cons] at *
      omega

theorem renderFields_size (fields : List (String × Value)) :
    (renderFields fields).length = (fields.map fieldSize).sum+(fields.length-1) := by
  induction fields with
  | nil => rfl
  | cons field tail ih =>
    obtain ⟨key,value⟩ := field
    cases tail with
    | nil => simp [renderFields,fieldSize,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    | cons next rest =>
      simp only [renderFields,List.length_append,List.map_cons,List.sum_cons,List.length_cons]
      rw [ih]
      simp only [fieldSize,List.length_cons,List.length_nil,List.map_cons,List.sum_cons] at *
      omega

theorem renderFields_length_perm {a b : List (String × Value)} (p : a.Perm b) :
    (renderFields a).length = (renderFields b).length := by
  rw [renderFields_size,renderFields_size,p.length_eq,nat_sum_perm (p.map fieldSize)]

theorem normalize_render_length (value : Value) : (render (normalize value)).length ≤ (render value).length := by
  apply Value.recOn
    (motive_1:=fun v => (render (normalize v)).length ≤ (render v).length)
    (motive_2:=fun vs => (renderValues (normalizeValues vs)).length ≤ (renderValues vs).length)
    (motive_3:=fun fs => (renderFields (normalizeFields fs)).length ≤ (renderFields fs).length)
    (motive_4:=fun pair => (render (normalize pair.2)).length ≤ (render pair.2).length) value
  · exact Nat.le_refl _
  · intro b; exact Nat.le_refl _
  · intro n; exact Nat.le_refl _
  · intro s; exact Nat.le_refl _
  · intro vs ih
    simp only [normalize,render,List.length_cons,List.length_append]
    omega
  · intro fs ih
    simp only [normalize,render,List.length_cons,List.length_append]
    rw [renderFields_length_perm (sortFields_perm _)]
    omega
  · exact Nat.le_refl _
  · intro value tail ih it
    cases tail with
    | nil => exact ih
    | cons next rest =>
      simp only [normalizeValues,renderValues,List.length_append,List.length_singleton] at *
      omega
  · exact Nat.le_refl _
  · intro field tail ih it
    obtain ⟨key,value⟩ := field
    dsimp only at ih
    cases tail with
    | nil =>
      simp only [normalizeFields,renderFields,List.length_append,List.length_singleton]
      omega
    | cons next rest =>
      simp only [normalizeFields,renderFields,List.length_append,List.length_singleton] at *
      omega
  · intro key value ih; exact ih

private theorem encodeCharacter_length (c : Char) : (encodeCharacter c).length ≤ 2 := by
  unfold encodeCharacter
  split
  · simp
  · split <;> simp

private theorem encoded_character_minimal {token : List Char} {c : Char} (h : Character token c) :
    (encodeCharacter c).length ≤ token.length := by
  cases h with
  | direct c printable notQuote notSlash => simp [encodeCharacter,notQuote,notSlash]
  | quote => decide
  | backslash => decide
  | slash => decide
  | unicode a b c d na nb nc nd ha hb hc hd printable =>
    have bound := encodeCharacter_length (Char.ofNat (((na*16+nb)*16+nc)*16+nd))
    simp only [List.length_cons,List.length_nil]
    omega

private theorem encoded_characters_minimal {token chars : List Char} (h : Characters token chars) :
    (encodeBody chars).length ≤ token.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons head tail c cs character rest ih =>
    have bound := encoded_character_minimal character
    simp only [encodeBody,List.flatMap_cons,List.length_append] at *
    omega

theorem quote_length_minimal {token : List Char} {value : String} (h : StringToken token value) :
    (quote value).length ≤ token.length := by
  obtain ⟨body,chars,grammar,rfl,rfl⟩ := h
  have bound := encoded_characters_minimal grammar
  change ('"' :: (encodeBody chars++['"'])).length ≤ ('"' :: (body++['"'])).length
  simp only [List.length_cons,List.length_append,List.length_nil]
  omega

theorem render_length_minimal {input : List Char} {value : Value} (h : Document input value) :
    (render value).length ≤ input.length := by
  apply Document.recOn
    (motive_1:=fun input value _ => (render value).length ≤ input.length)
    (motive_2:=fun input value _ => (render value).length ≤ input.length)
    (motive_3:=fun input values _ => (renderValues values).length ≤ input.length)
    (motive_4:=fun input field _ => fieldSize field ≤ input.length)
    (motive_5:=fun input fields _ => (renderFields fields).length ≤ input.length) h
  · intro left body right value l b r ih
    simp only [List.length_append]; omega
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · exact Nat.le_refl _
  · intro input n token; rw [render_integer_exact token]; exact Nat.le_refl _
  · intro input s token; exact quote_length_minimal token
  · intro input vs items ih
    simp only [render,List.length_cons,List.length_append]; omega
  · intro input fs items ih
    simp only [render,List.length_cons,List.length_append]; omega
  · intro input white; exact Nat.zero_le _
  · intro input value item ih; exact ih
  · intro head tail value next values item remaining ih it
    simp only [renderValues,List.length_append,List.length_singleton]; omega
  · intro left key middle input name value l kt m vt ih
    have keyBound := quote_length_minimal kt
    simp only [fieldSize,List.length_append,List.length_singleton]
    omega
  · intro input white; exact Nat.zero_le _
  · intro input field item ih
    cases field
    simpa [renderFields,fieldSize,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih
  · intro head tail field next fields item remaining fresh ih it
    cases field
    simp only [renderFields,fieldSize,List.length_append,List.length_singleton] at *
    omega

#print axioms renderValues_size
#print axioms renderFields_size
#print axioms renderFields_length_perm
#print axioms normalize_render_length
#print axioms quote_length_minimal
#print axioms render_length_minimal
end SciCert.Wire.Canonical
