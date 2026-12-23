import StrictJson
namespace SciCert.Wire.Canonical

/- Structural merge sorting with an independently proved correspondence to Std.
   The library's well-founded specification does not reduce directly on the
   tested kernel literals; these explicit clocks avoid relying on runtime-only
   evaluation. They are recursion bounds, not CPU/memory budgets. -/
def mergeSteps {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | fuel+1, a::as, b::bs =>
    if le a b then a :: mergeSteps le fuel as (b::bs)
    else b :: mergeSteps le fuel (a::as) bs

theorem mergeSteps_eq {α : Type} (le : α → α → Bool) (fuel : Nat) (a b : List α)
    (enough : a.length+b.length ≤ fuel) : mergeSteps le fuel a b = a.merge b le := by
  induction fuel generalizing a b with
  | zero =>
    have aEmpty : a=[] := List.length_eq_zero_iff.mp (by omega)
    have bEmpty : b=[] := List.length_eq_zero_iff.mp (by omega)
    subst a; subst b; simp [mergeSteps]
  | succ fuel ih =>
    cases a with
    | nil => simp [mergeSteps]
    | cons a as =>
      cases b with
      | nil => simp [mergeSteps]
      | cons b bs =>
        simp only [mergeSteps,List.merge]
        split
        · rw [ih as (b::bs) (by simp only [List.length_cons] at *; omega)]
        · rw [ih (a::as) bs (by simp only [List.length_cons] at *; omega)]

def sortSteps {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, values => values
  | _+1, [] => []
  | _+1, [a] => [a]
  | fuel+1, a::b::tail =>
    let values := a::b::tail
    let middle := (values.length+1)/2
    let left := sortSteps le fuel (values.take middle)
    let right := sortSteps le fuel (values.drop middle)
    mergeSteps le values.length left right

theorem sortSteps_eq {α : Type} (le : α → α → Bool) (fuel : Nat) (values : List α)
    (enough : values.length ≤ fuel) : sortSteps le fuel values = values.mergeSort le := by
  induction fuel generalizing values with
  | zero =>
    have empty : values=[] := List.length_eq_zero_iff.mp (by omega)
    subst values; simp [sortSteps]
  | succ fuel ih =>
    cases values with
    | nil => simp [sortSteps]
    | cons a tail =>
      cases tail with
      | nil => simp [sortSteps]
      | cons b tail =>
        let values := a::b::tail
        let middle := (values.length+1)/2
        have leftEnough : (values.take middle).length ≤ fuel := by
          simp only [List.length_take,List.length_cons] at *
          dsimp [middle,values]; omega
        have rightEnough : (values.drop middle).length ≤ fuel := by
          simp only [List.length_drop,List.length_cons] at *
          dsimp [middle,values]; omega
        simp only [sortSteps]
        rw [ih _ leftEnough,ih _ rightEnough]
        rw [mergeSteps_eq le _ _ _ (by simp only [List.length_mergeSort,List.length_take,List.length_drop]; dsimp [values]; omega)]
        rw [List.mergeSort]
        simp only [List.MergeSort.Internal.splitInTwo_fst,List.MergeSort.Internal.splitInTwo_snd]
        rfl

def keyLE (a b : String × Value) : Bool := decide (a.1 ≤ b.1)
def sortFields (fields : List (String × Value)) : List (String × Value) :=
  sortSteps keyLE fields.length fields

theorem sortFields_eq_library (fields : List (String × Value)) : sortFields fields = fields.mergeSort keyLE :=
  sortSteps_eq keyLE fields.length fields (Nat.le_refl _)

#print axioms mergeSteps_eq
#print axioms sortSteps_eq
#print axioms sortFields_eq_library
end SciCert.Wire.Canonical
