import StrictJson
namespace SciCert.Wire.Canonical

/- Executable exact constructor equality. In particular, true is not integer 1,
   and array/object order is not silently ignored at this stage. -/
mutual
  def valueEq : Value → Value → Bool
    | .null, .null => true
    | .bool a, .bool b => a == b
    | .integer a, .integer b => a == b
    | .string a, .string b => a == b
    | .array a, .array b => valuesEq a b
    | .object a, .object b => fieldsEq a b
    | _, _ => false
  def valuesEq : List Value → List Value → Bool
    | [], [] => true
    | a::as, b::bs => valueEq a b && valuesEq as bs
    | _, _ => false
  def fieldsEq : List (String × Value) → List (String × Value) → Bool
    | [], [] => true
    | (ka,a)::as, (kb,b)::bs => ka == kb && valueEq a b && fieldsEq as bs
    | _, _ => false
end

theorem valueEq_iff (a b : Value) : valueEq a b = true ↔ a = b := by
  revert b
  apply Value.recOn
    (motive_1:=fun a => ∀ b, valueEq a b = true ↔ a = b)
    (motive_2:=fun as => ∀ bs, valuesEq as bs = true ↔ as = bs)
    (motive_3:=fun as => ∀ bs, fieldsEq as bs = true ↔ as = bs)
    (motive_4:=fun pair => ∀ key value, (pair.1 == key && valueEq pair.2 value) = true ↔ pair = (key,value)) a
  · intro b; cases b <;> simp [valueEq]
  · intro a b; cases b <;> simp [valueEq]
  · intro a b; cases b <;> simp [valueEq]
  · intro a b; cases b <;> simp [valueEq]
  · intro a ih b; cases b <;> simp [valueEq,ih]
  · intro a ih b; cases b <;> simp [valueEq,ih]
  · intro bs; cases bs <;> simp [valuesEq]
  · intro a as ih it bs; cases bs <;> simp [valuesEq,ih,it]
  · intro bs; cases bs <;> simp [fieldsEq]
  · intro pair as ih it bs; cases pair; cases bs with
    | nil => simp [fieldsEq]
    | cons pair bs => cases pair; simp only [fieldsEq,Bool.and_eq_true,ih,it,List.cons.injEq,Prod.mk.injEq,and_assoc]
  · intro key value ih other found; simp [ih]

#print axioms valueEq_iff
end SciCert.Wire.Canonical
