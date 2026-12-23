import SciCert.Wire.StrictJson

namespace SciCert.Wire

private def sameList {α : Type} (single : (a b : α) → Option (PLift (a = b))) :
    (xs ys : List α) → Option (PLift (xs = ys))
  | [],[] => some ⟨rfl⟩
  | x::xs,y::ys => do
    let head ← single x y
    let tail ← sameList single xs ys
    return ⟨by rw [head.down,tail.down]⟩
  | _,_ => none

private def sameField (single : (a b : Value) → Option (PLift (a = b))) (a b : String × Value) :
    Option (PLift (a = b)) := do
  if h : a.1 = b.1 then
    let v ← single a.2 b.2
    return ⟨Prod.ext h v.down⟩
  else none

/-- Compare every decoded field in order. The caller supplies the permitted nesting depth. -/
def sameValue : (depth : Nat) → (a b : Value) → Option (PLift (a = b))
  | 0,_,_ => none
  | _+1,.null,.null => some ⟨rfl⟩
  | _+1,.string a,.string b => if h : a = b then some ⟨congrArg Value.string h⟩ else none
  | _+1,.integer a,.integer b => if h : a = b then some ⟨congrArg Value.integer h⟩ else none
  | _+1,.bool a,.bool b => if h : a = b then some ⟨congrArg Value.bool h⟩ else none
  | d+1,.array xs,.array ys => do
    let vs ← sameList (sameValue d) xs ys
    return ⟨congrArg Value.array vs.down⟩
  | d+1,.object xs,.object ys => do
    let vs ← sameList (sameField (sameValue d)) xs ys
    return ⟨congrArg Value.object vs.down⟩
  | _+1,_,_ => none

/-- Compare a selected child request and its ordered original document roster. -/
def sameDocumentBatch (depth : Nat) (a b : Value × List (String × Value)) : Option (PLift (a = b)) := do
  let request ← sameValue depth a.1 b.1
  let originals ← sameList (sameField (sameValue depth)) a.2 b.2
  return ⟨Prod.ext request.down originals.down⟩

/-- A successful check binds the exact selected value, including presence. -/
theorem equalSome (compare : (a b : α) → Option (PLift (a = b))) {actual : Option α} {expected : α}
    (checked : (actual.any fun value => (compare value expected).isSome) = true) :
    actual = some expected := by
  cases actual with
  | none => cases checked
  | some value =>
    change (compare value expected).isSome = true at checked
    cases comparison : compare value expected with
    | none => simp [comparison] at checked
    | some equality => exact congrArg some equality.down

#print axioms equalSome

end SciCert.Wire

