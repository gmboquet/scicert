import CanonicalEncoding
namespace SciCert.Wire.Canonical

/- Proved tail-recursive implementations for wide retained arrays/objects.
   The logical specification stays CanonicalEncoding; runtime uses the explicit
   entry below, not an assumed retroactive compiler substitution. -/
mutual
  def normalizeFast : Value → Value
    | .null => .null
    | .bool b => .bool b
    | .integer n => .integer n
    | .string s => .string s
    | .array values => .array (normalizeValuesRev values []).reverse
    | .object fields => .object (sortFields (normalizeFieldsRev fields []).reverse)
  def normalizeValuesRev : List Value → List Value → List Value
    | [], acc => acc
    | value::tail, acc => normalizeValuesRev tail (normalizeFast value::acc)
  def normalizeFieldsRev : List (String × Value) → List (String × Value) → List (String × Value)
    | [], acc => acc
    | (key,value)::tail, acc => normalizeFieldsRev tail ((key,normalizeFast value)::acc)
end

theorem normalizeFast_eq (value : Value) : normalizeFast value = normalize value := by
  apply Value.recOn
    (motive_1:=fun v => normalizeFast v = normalize v)
    (motive_2:=fun vs => ∀ acc, normalizeValuesRev vs acc = (normalizeValues vs).reverse ++ acc)
    (motive_3:=fun fs => ∀ acc, normalizeFieldsRev fs acc = (normalizeFields fs).reverse ++ acc)
    (motive_4:=fun pair => normalizeFast pair.2 = normalize pair.2) value
  · rfl
  · intro b; rfl
  · intro n; rfl
  · intro s; rfl
  · intro vs ih; simp [normalizeFast,normalize,ih]
  · intro fs ih; simp [normalizeFast,normalize,ih]
  · intro acc; rfl
  · intro v tail ih it acc; simp [normalizeValuesRev,normalizeValues,ih,it,List.append_assoc]
  · intro acc; rfl
  · intro pair tail ih it acc; cases pair; simp [normalizeFieldsRev,normalizeFields,ih,it,List.append_assoc]
  · intro key v ih; exact ih

mutual
  def renderFast : Value → List Char
    | .null => ['n','u','l','l']
    | .bool true => ['t','r','u','e']
    | .bool false => ['f','a','l','s','e']
    | .integer (.ofNat n) => decimal n
    | .integer (.negSucc n) => '-' :: decimal (n+1)
    | .string s => quote s
    | .array values => '[' :: ((renderValuesRev values []).reverse ++ [']'])
    | .object fields => '{' :: ((renderFieldsRev fields []).reverse ++ ['}'])
  def renderValuesRev : List Value → List Char → List Char
    | [], acc => acc
    | value::tail, acc =>
      let next := (renderFast value).reverse ++ acc
      if tail.isEmpty then next else renderValuesRev tail (','::next)
  def renderFieldsRev : List (String × Value) → List Char → List Char
    | [], acc => acc
    | (key,value)::tail, acc =>
      let next := (quote key ++ [':'] ++ renderFast value).reverse ++ acc
      if tail.isEmpty then next else renderFieldsRev tail (','::next)
end

theorem renderFast_eq (value : Value) : renderFast value = render value := by
  apply Value.recOn
    (motive_1:=fun v => renderFast v = render v)
    (motive_2:=fun vs => ∀ acc, renderValuesRev vs acc = (renderValues vs).reverse ++ acc)
    (motive_3:=fun fs => ∀ acc, renderFieldsRev fs acc = (renderFields fs).reverse ++ acc)
    (motive_4:=fun pair => renderFast pair.2 = render pair.2) value
  · rfl
  · intro b; cases b <;> rfl
  · intro n; cases n <;> rfl
  · intro s; rfl
  · intro vs ih; simp [renderFast,render,ih]
  · intro fs ih; simp [renderFast,render,ih]
  · intro acc; rfl
  · intro v tail ih it acc
    cases tail with
    | nil => simp [renderValuesRev,renderValues,ih]
    | cons next rest =>
      rw [renderValuesRev]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
      rw [it]
      simp [renderValues,ih,List.append_assoc]
  · intro acc; rfl
  · intro pair tail ih it acc
    cases pair
    cases tail with
    | nil => simp [renderFieldsRev,renderFields,ih]
    | cons next rest =>
      rw [renderFieldsRev]
      simp only [List.isEmpty_cons,Bool.false_eq_true,if_false]
      rw [it]
      simp [renderFields,ih,List.append_assoc]
  · intro key v ih; exact ih

def canonicalEncodeFast (value : Value) (limits : Limits := {}) : Except EncodingError (List UInt8) :=
  let normal := normalizeFast value
  let bytes := (renderFast normal).map (fun c => UInt8.ofNat c.toNat)
  match parseBytes bytes limits with
  | .error cause => .error (.decoding cause)
  | .ok decoded => if valueEq decoded normal then .ok bytes else .error .roundTripMismatch

def canonicalizeBytesFast (bytes : List UInt8) (limits : Limits := {}) : Except EncodingError (List UInt8) :=
  match parseBytes bytes limits with
  | .error cause => .error (.decoding cause)
  | .ok value => canonicalEncodeFast value limits

theorem canonicalEncodeFast_eq (value : Value) (limits : Limits) :
    canonicalEncodeFast value limits = canonicalEncode value limits := by
  simp only [canonicalEncodeFast,canonicalEncode,candidate,normalizeFast_eq,renderFast_eq]
  rfl

theorem canonicalizeBytesFast_eq (bytes : List UInt8) (limits : Limits) :
    canonicalizeBytesFast bytes limits = canonicalizeBytes bytes limits := by
  simp only [canonicalizeBytesFast,canonicalizeBytes,canonicalEncodeFast_eq]
  rfl

#print axioms normalizeFast_eq
#print axioms renderFast_eq
#print axioms canonicalEncodeFast_eq
#print axioms canonicalizeBytesFast_eq
end SciCert.Wire.Canonical
