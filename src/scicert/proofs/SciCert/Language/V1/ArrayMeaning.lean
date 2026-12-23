import SciCert.Language.V1.CompilerComplex
namespace SciCert.Language.V1.ArrayMeaning

theorem finite_sum (xs : List Rat) (initial : Rat) :
    xs.foldl (· + ·) initial = initial + xs.sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih]
    ring

theorem reference_displacements (xs : List Rat) (initial reference : Rat) :
    xs.foldl (fun acc x => acc + (x-reference)) initial =
      initial + xs.sum - (xs.length : Rat)*reference := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

theorem affine_mean (xs : List Rat) (reference : Rat) (nonempty : (xs.length : Rat) ≠ 0) :
    reference + xs.foldl (fun acc x => acc + (x-reference)) 0 / (xs.length : Rat) =
      xs.sum / (xs.length : Rat) := by
  rw [reference_displacements]
  field_simp
  ring

#print axioms finite_sum
#print axioms reference_displacements
#print axioms affine_mean
end SciCert.Language.V1.ArrayMeaning
