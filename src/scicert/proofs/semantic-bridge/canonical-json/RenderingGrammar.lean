import CanonicalEncoding
namespace SciCert.Wire.Canonical
open Grammar

theorem render_integer_exact {token : List Char} {value : Int} (h : IntegerToken token value) :
    render (.integer value) = token := by
  cases h with
  | nonnegative digits valid width bound =>
    exact decimal_of_digits valid width
  | negative digits valid width positive bound =>
    have printed := decimal_of_digits valid (by omega)
    have negative : render (.integer (-(Int.ofNat (DecimalValue digits)))) = '-'::decimal (DecimalValue digits) := by
      cases number : DecimalValue digits with
      | zero => omega
      | succ n => rfl
    rw [negative,printed]

mutual
  inductive Encodable : Value → Prop
    | null : Encodable .null
    | bool (b : Bool) : Encodable (.bool b)
    | integer {token : List Char} {value : Int} (h : IntegerToken token value) : Encodable (.integer value)
    | string (value : String) (h : ∀ c ∈ value.toList, AsciiPrintable c) : Encodable (.string value)
    | array {values : List Value} (h : EncodableValues values) : Encodable (.array values)
    | object {fields : List (String × Value)} (unique : Unique fields)
        (h : EncodableFields fields) : Encodable (.object fields)
  inductive EncodableValues : List Value → Prop
    | nil : EncodableValues []
    | cons {value : Value} {tail : List Value} (h : Encodable value)
        (t : EncodableValues tail) : EncodableValues (value::tail)
  inductive EncodableFields : List (String × Value) → Prop
    | nil : EncodableFields []
    | cons (key : String) {value : Value} {tail : List (String × Value)}
        (printable : ∀ c ∈ key.toList, AsciiPrintable c) (h : Encodable value)
        (t : EncodableFields tail) : EncodableFields ((key,value)::tail)
end

theorem document_encodable {input : List Char} {value : Value} (h : Document input value) : Encodable value := by
  apply Document.recOn
    (motive_1:=fun _ v _ => Encodable v)
    (motive_2:=fun _ v _ => Encodable v)
    (motive_3:=fun _ vs _ => EncodableValues vs)
    (motive_4:=fun _ pair _ => (∀ c ∈ pair.1.toList, AsciiPrintable c) ∧ Encodable pair.2)
    (motive_5:=fun _ fs _ => EncodableFields fs) h
  · intro left body right value l b r ih; exact ih
  · exact Encodable.null
  · exact Encodable.bool true
  · exact Encodable.bool false
  · intro input n token; exact Encodable.integer token
  · intro input s token; exact Encodable.string s (stringToken_printable token)
  · intro input vs items ih; exact Encodable.array ih
  · intro input fs items ih; exact Encodable.object (members_unique items) ih
  · intro input white; exact EncodableValues.nil
  · intro input v item ih; exact EncodableValues.cons ih EncodableValues.nil
  · intro head tail v next vs item remaining ih it; exact EncodableValues.cons ih it
  · intro left key middle input name value l kt m vt ih; exact ⟨stringToken_printable kt,ih⟩
  · intro input white; exact EncodableFields.nil
  · intro input pair item ih; cases pair; exact EncodableFields.cons _ ih.1 ih.2 EncodableFields.nil
  · intro head tail pair next fs item remaining fresh ih it
    cases pair; exact EncodableFields.cons _ ih.1 ih.2 it

private theorem encodableFields_all {fields : List (String × Value)} (h : EncodableFields fields) :
    ∀ pair ∈ fields, (∀ c ∈ pair.1.toList, AsciiPrintable c) ∧ Encodable pair.2 := by
  induction fields with
  | nil => simp
  | cons pair tail ih =>
    cases h with
    | cons key printable value rest =>
      intro pair member
      rcases List.mem_cons.mp member with same | member
      · subst pair; exact ⟨printable,value⟩
      · exact ih rest pair member

private theorem encodableFields_of_all (fields : List (String × Value))
    (h : ∀ pair ∈ fields, (∀ c ∈ pair.1.toList, AsciiPrintable c) ∧ Encodable pair.2) : EncodableFields fields := by
  induction fields with
  | nil => exact EncodableFields.nil
  | cons pair tail ih =>
    obtain ⟨key,value⟩ := pair
    exact EncodableFields.cons key (h (key,value) (by simp)).1 (h (key,value) (by simp)).2
      (ih (fun pair member => h pair (by simp [member])))

theorem encodableFields_perm {a b : List (String × Value)} (h : EncodableFields a) (p : a.Perm b) : EncodableFields b :=
  encodableFields_of_all b (fun pair member => encodableFields_all h pair (p.mem_iff.mpr member))

theorem encodable_normalize {value : Value} (h : Encodable value) : Encodable (normalize value) := by
  apply Encodable.recOn
    (motive_1:=fun value _ => Encodable (normalize value))
    (motive_2:=fun values _ => EncodableValues (normalizeValues values))
    (motive_3:=fun fields _ => EncodableFields (normalizeFields fields)) h
  · exact Encodable.null
  · intro b; exact Encodable.bool b
  · intro token n grammar; exact Encodable.integer grammar
  · intro s printable; exact Encodable.string s printable
  · intro vs values ih; exact Encodable.array ih
  · intro fs unique fields ih
    exact Encodable.object (sortFields_unique (by simpa only [Unique,normalizeFields_keys] using unique))
      (encodableFields_perm ih (sortFields_perm _).symm)
  · exact EncodableValues.nil
  · intro value tail h t ih it; exact EncodableValues.cons ih it
  · exact EncodableFields.nil
  · intro key value tail printable h t ih it; exact EncodableFields.cons key printable ih it

private theorem core_document {body : List Char} {value : Value} (h : Core body value) : Document body value := by
  simpa using Document.framed [] body [] value White.nil h White.nil

theorem render_core {value : Value} (h : Encodable value) : Core (render value) value := by
  apply Encodable.recOn
    (motive_1:=fun value _ => Core (render value) value)
    (motive_2:=fun values _ => Elements (renderValues values) values)
    (motive_3:=fun fields _ => Unique fields → Members (renderFields fields) fields) h
  · exact Core.null
  · intro b; cases b with
    | false => exact Core.false
    | true => exact Core.true
  · intro input n token; rw [render_integer_exact token]; exact Core.integer input n token
  · intro s printable; exact Core.string _ s (quote_grammar printable)
  · intro vs values ih; exact Core.array _ vs ih
  · intro fs unique fields ih; exact Core.object _ fs (ih unique)
  · exact Elements.empty [] White.nil
  · intro value tail h t ih it
    cases tail with
    | nil => exact Elements.one _ value (core_document ih)
    | cons next tail => exact Elements.more _ _ value next tail (core_document ih) it
  · intro unique; exact Members.empty [] White.nil
  · intro key value tail printable h t ih it unique
    have entry : Field (quote key++[':']++render value) (key,value) := by
      simpa using Field.entry [] (quote key) [] (render value) key value White.nil (quote_grammar printable) White.nil (core_document ih)
    cases tail with
    | nil => exact Members.one _ _ entry
    | cons next tail =>
      obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
      exact Members.more _ _ (key,value) next tail entry (it tailUnique)
        (fun kv member same => fresh (List.mem_map.mpr ⟨kv,member,same⟩))

#print axioms render_integer_exact
#print axioms document_encodable
#print axioms encodableFields_perm
#print axioms encodable_normalize
#print axioms render_core
end SciCert.Wire.Canonical
