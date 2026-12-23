import Mathlib.Data.List.Perm.Basic

namespace List

private def mergeWithFuel (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeWithFuel le fuel xs (y :: ys)
    else y :: mergeWithFuel le fuel (x :: xs) ys

private theorem mergeWithFuel_eq (le : α → α → Bool) (fuel : Nat) (xs ys : List α)
    (enough : xs.length + ys.length ≤ fuel) : mergeWithFuel le fuel xs ys = xs.merge ys le := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs <;> cases ys <;> simp_all [mergeWithFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeWithFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeWithFuel]
      | cons y ys =>
        simp only [length_cons] at enough
        rw [mergeWithFuel, merge]
        split
        · rw [ih (xs := xs) (ys := y :: ys) (by simp only [length_cons]; omega)]
        · rw [ih (xs := x :: xs) (ys := ys) (by simp only [length_cons]; omega)]

private def sortWithFuel (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, x :: y :: xs =>
    let input := x :: y :: xs
    let middle := (input.length + 1) / 2
    mergeWithFuel le input.length
      (sortWithFuel le fuel (input.take middle)) (sortWithFuel le fuel (input.drop middle))

private theorem sortWithFuel_eq (le : α → α → Bool) (fuel : Nat) (xs : List α)
    (enough : xs.length ≤ fuel) : sortWithFuel le fuel xs = xs.mergeSort le := by
  induction fuel generalizing xs with
  | zero =>
    cases xs <;> simp_all [sortWithFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [sortWithFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortWithFuel]
      | cons y xs =>
        let input := x :: y :: xs
        let middle := (input.length + 1) / 2
        have size : input.length ≤ fuel + 1 := enough
        have many : 2 ≤ input.length := by simp [input]
        have left : (input.take middle).length ≤ fuel := by
          simp only [length_take, middle]
          omega
        have right : (input.drop middle).length ≤ fuel := by
          simp only [length_drop, middle]
          omega
        change mergeWithFuel le input.length (sortWithFuel le fuel (input.take middle))
          (sortWithFuel le fuel (input.drop middle)) = (x :: y :: xs).mergeSort le
        rw [ih _ left, ih _ right, mergeWithFuel_eq]
        · rw [mergeSort]
          simp only [MergeSort.Internal.splitInTwo_fst, MergeSort.Internal.splitInTwo_snd]
          rfl
        · simp only [length_mergeSort, length_take, length_drop]
          omega

/-- The standard stable merge sort with structural recursion on the input length,
so the Lean kernel can evaluate concrete registered inputs. -/
def stableSort (xs : List α) (le : α → α → Bool) : List α :=
  sortWithFuel le xs.length xs

theorem stableSort_eq_mergeSort (xs : List α) (le : α → α → Bool) :
    xs.stableSort le = xs.mergeSort le :=
  sortWithFuel_eq le xs.length xs (Nat.le_refl _)

#print axioms stableSort_eq_mergeSort

end List
