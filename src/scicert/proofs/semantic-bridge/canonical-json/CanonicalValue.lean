import GrammarCompleteness
import CanonicalSort

/- Independent JSON data equivalence and canonical key normalization. These do
   not assign meanings to scientific predicates or assume hash injectivity. -/
namespace SciCert.Wire.Canonical

abbrev Unique (fields : List (String × Value)) : Prop := (fields.map Prod.fst).Nodup

mutual
  def normalize : Value → Value
    | .null => .null
    | .bool b => .bool b
    | .integer n => .integer n
    | .string s => .string s
    | .array values => .array (normalizeValues values)
    | .object fields => .object (sortFields (normalizeFields fields))
  def normalizeValues : List Value → List Value
    | [] => []
    | value :: tail => normalize value :: normalizeValues tail
  def normalizeFields : List (String × Value) → List (String × Value)
    | [] => []
    | (key,value) :: tail => (key,normalize value) :: normalizeFields tail
end

/- This semantic relation is independent of normalize. Scalars are exact,
   arrays preserve position, and object reordering is allowed only when decoded
   keys are unique. Repeated keys are never assigned last-write-wins meaning. -/
mutual
  inductive Same : Value → Value → Prop
    | refl (value : Value) : Same value value
    | symm {a b : Value} (h : Same a b) : Same b a
    | trans {a b c : Value} (h : Same a b) (t : Same b c) : Same a c
    | array {a b : List Value} (h : SameValues a b) : Same (.array a) (.array b)
    | object {a b : List (String × Value)} (h : SameFields a b) : Same (.object a) (.object b)
    | perm {a b : List (String × Value)} (unique : Unique a) (h : a.Perm b) :
        Same (.object a) (.object b)
  inductive SameValues : List Value → List Value → Prop
    | nil : SameValues [] []
    | cons {a b : Value} {as bs : List Value} (h : Same a b) (t : SameValues as bs) :
        SameValues (a::as) (b::bs)
  inductive SameFields : List (String × Value) → List (String × Value) → Prop
    | nil : SameFields [] []
    | cons (key : String) {a b : Value} {as bs : List (String × Value)}
        (h : Same a b) (t : SameFields as bs) : SameFields ((key,a)::as) ((key,b)::bs)
end

mutual
  inductive WellKeyed : Value → Prop
    | null : WellKeyed .null
    | bool (b : Bool) : WellKeyed (.bool b)
    | integer (n : Int) : WellKeyed (.integer n)
    | string (s : String) : WellKeyed (.string s)
    | array {values : List Value} (h : WellKeyedValues values) : WellKeyed (.array values)
    | object {fields : List (String × Value)} (unique : Unique fields)
        (h : WellKeyedFields fields) : WellKeyed (.object fields)
  inductive WellKeyedValues : List Value → Prop
    | nil : WellKeyedValues []
    | cons {value : Value} {tail : List Value} (h : WellKeyed value)
        (t : WellKeyedValues tail) : WellKeyedValues (value::tail)
  inductive WellKeyedFields : List (String × Value) → Prop
    | nil : WellKeyedFields []
    | cons (key : String) {value : Value} {tail : List (String × Value)} (h : WellKeyed value)
        (t : WellKeyedFields tail) : WellKeyedFields ((key,value)::tail)
end

theorem normalizeFields_map (fields : List (String × Value)) :
    normalizeFields fields = fields.map (fun (key,value) => (key,normalize value)) := by
  induction fields with
  | nil => rfl
  | cons pair tail ih => cases pair; simp only [normalizeFields,List.map_cons,ih]

theorem normalizeFields_keys (fields : List (String × Value)) :
    (normalizeFields fields).map Prod.fst = fields.map Prod.fst := by
  rw [normalizeFields_map,List.map_map]
  rfl

theorem sortFields_perm (fields : List (String × Value)) : (sortFields fields).Perm fields :=
by
  rw [sortFields_eq_library]
  exact List.mergeSort_perm fields keyLE

theorem sortFields_sorted (fields : List (String × Value)) :
    (sortFields fields).Pairwise (fun a b => a.1 ≤ b.1) := by
  have sorted := List.sorted_mergeSort (le:=keyLE)
    (fun a b c ab bc => by simpa [keyLE] using String.le_trans (by simpa [keyLE] using ab) (by simpa [keyLE] using bc))
    (fun a b => by simpa [keyLE] using String.le_total a.1 b.1) fields
  simpa [sortFields_eq_library,keyLE] using sorted

theorem sortFields_unique {fields : List (String × Value)} (h : Unique fields) :
    Unique (sortFields fields) :=
  ((sortFields_perm fields).map Prod.fst).nodup_iff.mpr h

private theorem unique_key_value {fields : List (String × Value)} (h : Unique fields)
    {k : String} {a b : Value} (ha : (k,a) ∈ fields) (hb : (k,b) ∈ fields) : a = b := by
  induction fields with
  | nil => simp at ha
  | cons pair tail ih =>
    obtain ⟨key,value⟩ := pair
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with ha | ha
    · cases ha
      rcases List.mem_cons.mp hb with hb | hb
      · cases hb; rfl
      · exact False.elim (fresh (List.mem_map.mpr ⟨(k,b),hb,rfl⟩))
    · have tailMember : (k,a) ∈ tail := ha
      rcases List.mem_cons.mp hb with hb | hb
      · cases hb
        exact False.elim (fresh (List.mem_map.mpr ⟨(k,a),tailMember,rfl⟩))
      · exact ih unique tailMember hb

theorem sortFields_eq_of_perm {a b : List (String × Value)} (unique : Unique a)
    (h : a.Perm b) : sortFields a = sortFields b := by
  apply List.Perm.eq_of_sorted (le:=fun x y : String × Value => x.1 ≤ y.1)
    _ (sortFields_sorted a) (sortFields_sorted b)
    ((sortFields_perm a).trans (h.trans (sortFields_perm b).symm))
  intro x y hx hy xy yx
  have key : x.1 = y.1 := String.le_antisymm xy yx
  have xa := (sortFields_perm a).mem_iff.mp hx
  have ya := h.mem_iff.mpr ((sortFields_perm b).mem_iff.mp hy)
  obtain ⟨kx,vx⟩ := x; obtain ⟨ky,vy⟩ := y
  dsimp only at key
  subst ky
  exact congrArg (fun v => (kx,v)) (unique_key_value unique xa ya)

theorem normalize_same {a b : Value} (h : Same a b) : normalize a = normalize b := by
  apply Same.recOn
    (motive_1:=fun a b _ => normalize a = normalize b)
    (motive_2:=fun a b _ => normalizeValues a = normalizeValues b)
    (motive_3:=fun a b _ => normalizeFields a = normalizeFields b) h
  · intro value; rfl
  · intro a b h ih; exact ih.symm
  · intro a b c h t ih it; exact ih.trans it
  · intro a b h ih; exact congrArg Value.array ih
  · intro a b h ih; exact congrArg (fun f => Value.object (sortFields f)) ih
  · intro a b unique perm
    apply congrArg Value.object
    exact sortFields_eq_of_perm (by simpa only [Unique,normalizeFields_keys] using unique)
      (by simpa only [normalizeFields_map] using perm.map (fun (key,value) => (key,normalize value)))
  · rfl
  · intro a b as bs h t ih it; simp only [normalizeValues,ih,it]
  · rfl
  · intro key a b as bs h t ih it; simp only [normalizeFields,ih,it]

theorem normalize_preserves {value : Value} (h : WellKeyed value) : Same value (normalize value) := by
  apply WellKeyed.recOn
    (motive_1:=fun v _ => Same v (normalize v))
    (motive_2:=fun vs _ => SameValues vs (normalizeValues vs))
    (motive_3:=fun fs _ => SameFields fs (normalizeFields fs)) h
  · exact Same.refl _
  · intro b; exact Same.refl _
  · intro n; exact Same.refl _
  · intro s; exact Same.refl _
  · intro values h ih; exact Same.array ih
  · intro fields unique h ih
    exact Same.trans (Same.object ih) (Same.perm (by simpa only [Unique,normalizeFields_keys] using unique)
      (sortFields_perm _).symm)
  · exact SameValues.nil
  · intro v tail h t ih it; exact SameValues.cons ih it
  · exact SameFields.nil
  · intro key v tail h t ih it; exact SameFields.cons key ih it

theorem normal_forms_characterize_meaning {a b : Value} (ha : WellKeyed a) (hb : WellKeyed b) :
    normalize a = normalize b ↔ Same a b := by
  constructor
  · intro same
    exact Same.trans (normalize_preserves ha) (same ▸ Same.symm (normalize_preserves hb))
  · exact normalize_same

theorem normalize_idempotent {value : Value} (h : WellKeyed value) :
    normalize (normalize value) = normalize value :=
  (normalize_same (normalize_preserves h)).symm

theorem document_wellKeyed {input : List Char} {value : Value}
    (h : Grammar.Document input value) : WellKeyed value := by
  apply Grammar.Document.recOn
    (motive_1:=fun _ v _ => WellKeyed v)
    (motive_2:=fun _ v _ => WellKeyed v)
    (motive_3:=fun _ vs _ => WellKeyedValues vs)
    (motive_4:=fun _ field _ => WellKeyed field.2)
    (motive_5:=fun _ fs _ => WellKeyedFields fs) h
  · intro left body right value l b r ih; exact ih
  · exact WellKeyed.null
  · exact WellKeyed.bool true
  · exact WellKeyed.bool false
  · intro input n token; exact WellKeyed.integer n
  · intro input s token; exact WellKeyed.string s
  · intro input vs items ih; exact WellKeyed.array ih
  · intro input fs items ih; exact WellKeyed.object (Grammar.members_unique items) ih
  · intro input white; exact WellKeyedValues.nil
  · intro input v item ih; exact WellKeyedValues.cons ih WellKeyedValues.nil
  · intro head tail v next vs item remaining ih it; exact WellKeyedValues.cons ih it
  · intro left key middle input name value l kt m vt ih; exact ih
  · intro input white; exact WellKeyedFields.nil
  · intro input field item ih; cases field; exact WellKeyedFields.cons _ ih WellKeyedFields.nil
  · intro head tail field next fs item remaining fresh ih it
    cases field; exact WellKeyedFields.cons _ ih it

theorem accepted_wellKeyed {bytes : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes bytes limits = .ok value) : WellKeyed value :=
  document_wellKeyed (Grammar.decoder_sound bytes limits value h).1.2

theorem accepted_normalization_preserves {bytes : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes bytes limits = .ok value) : Same value (normalize value) :=
  normalize_preserves (accepted_wellKeyed h)

theorem accepted_normalization_idempotent {bytes : List UInt8} {limits : Limits} {value : Value}
    (h : parseBytes bytes limits = .ok value) : normalize (normalize value) = normalize value :=
  normalize_idempotent (accepted_wellKeyed h)

theorem accepted_normal_forms_characterize_meaning {first second : List UInt8}
    {l1 l2 : Limits} {a b : Value}
    (ha : parseBytes first l1 = .ok a) (hb : parseBytes second l2 = .ok b) :
    normalize a = normalize b ↔ Same a b :=
  normal_forms_characterize_meaning (accepted_wellKeyed ha) (accepted_wellKeyed hb)

#print axioms sortFields_eq_of_perm
#print axioms normalize_same
#print axioms normalize_preserves
#print axioms normal_forms_characterize_meaning
#print axioms normalize_idempotent
#print axioms document_wellKeyed
#print axioms accepted_wellKeyed
#print axioms accepted_normalization_preserves
#print axioms accepted_normalization_idempotent
#print axioms accepted_normal_forms_characterize_meaning
end SciCert.Wire.Canonical
