import EnvelopeCodec
namespace SciCert.Wire.Graph

def KeySet (keys : List String) (fields : List (String × Value)) : Prop := fields.map Prod.fst = keys
instance (keys : List String) (fields : List (String × Value)) : Decidable (KeySet keys fields) := by unfold KeySet; infer_instance

mutual
  def keyedNodes (keys : List String) : Value → List Value
    | .array values => keyedValues keys values
    | .object fields =>
      if KeySet keys fields then .object fields :: keyedFields keys fields else keyedFields keys fields
    | _ => []
  def keyedValues (keys : List String) : List Value → List Value
    | [] => []
    | value::tail => keyedNodes keys value ++ keyedValues keys tail
  def keyedFields (keys : List String) : List (String × Value) → List Value
    | [] => []
    | (_,value)::tail => keyedNodes keys value ++ keyedFields keys tail
end

inductive KeyedNode (keys : List String) : Value → Value → Prop
  | here (fields : List (String × Value)) (shape : KeySet keys fields) : KeyedNode keys (.object fields) (.object fields)
  | array {values : List Value} {value node : Value} (member : value ∈ values) (h : KeyedNode keys value node) :
      KeyedNode keys (.array values) node
  | object {fields : List (String × Value)} {field : String × Value} {node : Value}
      (member : field ∈ fields) (h : KeyedNode keys field.2 node) : KeyedNode keys (.object fields) node

theorem keyedNodes_iff (keys : List String) (value node : Value) : node ∈ keyedNodes keys value ↔ KeyedNode keys value node := by
  revert node
  apply Value.recOn
    (motive_1:=fun value => ∀ node, node ∈ keyedNodes keys value ↔ KeyedNode keys value node)
    (motive_2:=fun values => ∀ node, node ∈ keyedValues keys values ↔ ∃ v ∈ values, KeyedNode keys v node)
    (motive_3:=fun fields => ∀ node, node ∈ keyedFields keys fields ↔ ∃ f ∈ fields, KeyedNode keys f.2 node)
    (motive_4:=fun pair => ∀ node, node ∈ keyedNodes keys pair.2 ↔ KeyedNode keys pair.2 node) value
  · intro node; constructor
    · simp [keyedNodes]
    · intro impossible; cases impossible
  · intro b node; constructor
    · simp [keyedNodes]
    · intro impossible; cases impossible
  · intro n node; constructor
    · simp [keyedNodes]
    · intro impossible; cases impossible
  · intro s node; constructor
    · simp [keyedNodes]
    · intro impossible; cases impossible
  · intro values ih node
    change node ∈ keyedValues keys values ↔ KeyedNode keys (.array values) node
    rw [ih]
    constructor
    · rintro ⟨value,member,occurs⟩; exact KeyedNode.array member occurs
    · intro occurs; cases occurs with | array member h => exact ⟨_,member,h⟩
  · intro fields ih node
    by_cases shape : KeySet keys fields
    · simp only [keyedNodes,if_pos shape,List.mem_cons,ih]
      constructor
      · rintro (same|⟨field,member,occurs⟩)
        · subst node; exact KeyedNode.here fields shape
        · exact KeyedNode.object member occurs
      · intro occurs
        cases occurs with
        | here fields keys => exact Or.inl rfl
        | object member h => exact Or.inr ⟨_,member,h⟩
    · simp only [keyedNodes,if_neg shape,ih]
      constructor
      · rintro ⟨field,member,occurs⟩; exact KeyedNode.object member occurs
      · intro occurs
        cases occurs with
        | here fields keys => exact False.elim (shape keys)
        | object member h => exact ⟨_,member,h⟩
  · intro node; simp [keyedValues]
  · intro value tail ih it node
    simp only [keyedValues,List.mem_append,ih,it,List.mem_cons]
    constructor
    · rintro (head|⟨v,member,occurs⟩)
      · exact ⟨value,by simp,head⟩
      · exact ⟨v,by simp [member],occurs⟩
    · rintro ⟨v,(same|member),occurs⟩
      · subst v; exact Or.inl occurs
      · exact Or.inr ⟨v,member,occurs⟩
  · intro node; simp [keyedFields]
  · intro field tail ih it node
    obtain ⟨key,value⟩ := field
    simp only [keyedFields,List.mem_append,ih,it,List.mem_cons]
    constructor
    · rintro (head|⟨v,member,occurs⟩)
      · exact ⟨(key,value),by simp,head⟩
      · exact ⟨v,by simp [member],occurs⟩
    · rintro ⟨v,(same|member),occurs⟩
      · subst v; exact Or.inl occurs
      · exact Or.inr ⟨v,member,occurs⟩
  · intro key value ih; exact ih

mutual
  def keyedNodesFast (keys : List String) : Value → List Value
    | .array values => (keyedValuesRev keys values []).reverse
    | .object fields =>
      let rest := (keyedFieldsRev keys fields []).reverse
      if KeySet keys fields then .object fields::rest else rest
    | _ => []
  def keyedValuesRev (keys : List String) : List Value → List Value → List Value
    | [], acc => acc
    | value::tail, acc => keyedValuesRev keys tail ((keyedNodesFast keys value).reverse++acc)
  def keyedFieldsRev (keys : List String) : List (String × Value) → List Value → List Value
    | [], acc => acc
    | (_,value)::tail, acc => keyedFieldsRev keys tail ((keyedNodesFast keys value).reverse++acc)
end

theorem keyedNodesFast_eq (keys : List String) (value : Value) : keyedNodesFast keys value=keyedNodes keys value := by
  apply Value.recOn
    (motive_1:=fun v => keyedNodesFast keys v=keyedNodes keys v)
    (motive_2:=fun vs => ∀ acc, keyedValuesRev keys vs acc=(keyedValues keys vs).reverse++acc)
    (motive_3:=fun fs => ∀ acc, keyedFieldsRev keys fs acc=(keyedFields keys fs).reverse++acc)
    (motive_4:=fun pair => keyedNodesFast keys pair.2=keyedNodes keys pair.2) value
  · rfl
  · intro b; rfl
  · intro n; rfl
  · intro s; rfl
  · intro vs ih; simp [keyedNodesFast,keyedNodes,ih]
  · intro fs ih; simp [keyedNodesFast,keyedNodes,ih]
  · intro acc; rfl
  · intro v tail ih it acc; simp [keyedValuesRev,keyedValues,ih,it,List.append_assoc]
  · intro acc; rfl
  · intro pair tail ih it acc; cases pair; simp [keyedFieldsRev,keyedFields,ih,it,List.append_assoc]
  · intro key value ih; exact ih

theorem keyedNodesFast_iff (keys : List String) (value node : Value) :
    node ∈ keyedNodesFast keys value ↔ KeyedNode keys value node := by
  rw [keyedNodesFast_eq]
  exact keyedNodes_iff keys value node

def refKeys : List String := ["digest","kind","schema_version"]
abbrev ReferenceNode := KeyedNode refKeys
def referenceNodes := keyedNodesFast refKeys

theorem referenceNodes_iff (value node : Value) : node ∈ referenceNodes value ↔ ReferenceNode value node :=
  keyedNodesFast_iff refKeys value node

inductive Aligned {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Aligned R [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} (h : R x y) (t : Aligned R xs ys) : Aligned R (x::xs) (y::ys)

theorem mapM_some_relation {α β : Type} (decode : α → Option β) {xs : List α} {ys : List β}
    (h : xs.mapM decode = some ys) : Aligned (fun x y => decode x=some y) xs ys := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; exact Aligned.nil
  | cons x tail ih =>
    rw [List.mapM_cons] at h
    cases first : decode x with
    | none => simp [first] at h
    | some y =>
      cases rest : tail.mapM decode with
      | none => simp [first,rest] at h
      | some values =>
        have same : y::values=ys := by simpa [first,rest] using h
        subst ys
        exact Aligned.cons first (ih rest)

theorem forall2_left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Aligned R xs ys) {x : α} (member : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same|member
    · subst x; exact ⟨_,by simp,head⟩
    · obtain ⟨y,member,h⟩ := ih member; exact ⟨y,by simp [member],h⟩

theorem forall2_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Aligned R xs ys) {y : β} (member : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same|member
    · subst y; exact ⟨_,by simp,head⟩
    · obtain ⟨x,member,h⟩ := ih member; exact ⟨x,by simp [member],h⟩

def scanRefs (value : Value) : Option (List Ref) := (referenceNodes value).mapM decodeRef

theorem scanRefs_sound {value : Value} {refs : List Ref} (h : scanRefs value=some refs) :
    ∀ r ∈ refs, ReferenceNode value (refValue r) ∧ RefValid r := by
  intro r member
  obtain ⟨node,present,decoded⟩ := forall2_right (mapM_some_relation decodeRef h) member
  obtain ⟨same,valid⟩ := decodeRef_sound decoded
  subst node
  exact ⟨(referenceNodes_iff value _).mp present,valid⟩

theorem scanRefs_complete {value : Value} {refs : List Ref} (h : scanRefs value=some refs) :
    ∀ node, ReferenceNode value node → ∃ r ∈ refs, node=refValue r ∧ RefValid r := by
  intro node occurs
  obtain ⟨r,member,decoded⟩ := forall2_left (mapM_some_relation decodeRef h) ((referenceNodes_iff value node).mpr occurs)
  exact ⟨r,member,decodeRef_sound decoded⟩

#print axioms keyedNodes_iff
#print axioms keyedNodesFast_eq
#print axioms keyedNodesFast_iff
#print axioms referenceNodes_iff
#print axioms scanRefs_sound
#print axioms scanRefs_complete
end SciCert.Wire.Graph
