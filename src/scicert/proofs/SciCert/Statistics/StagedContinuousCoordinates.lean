import SciCert.Statistics.StagedContinuousPhases

/-! The last projection coordinate is an independent target remainder. It
can vary within its unit interval without changing a physical history,
admitted age cell, or reading fit. -/
namespace SciCert.Statistics.StagedContinuousCoordinates

open AffineFeasibility (Row entry)
open ContinuousForwardOriginals (Form Satisfies)
open StagedContinuousStudy (Band NamedRow)
open StagedContinuousCell (Reduction readingRows)
open StagedContinuousPhases (FitsNamed negativeEntry)
open scoped BigOperators

private theorem dot_with_remainder {n : Nat} (coeffs : List ℚ) (x : Fin n → ℝ) (u : ℝ) :
    (∑ j : Fin (n+1), (entry coeffs j : ℝ) * Fin.snoc x u j) =
    (∑ j : Fin n, (entry coeffs j : ℝ) * x j) + (entry coeffs n : ℝ) * u := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.coe_castSucc, Fin.val_last]

theorem value_with_remainder {n : Nat} (f : Form) (x : Fin n → ℝ) (u : ℝ)
    (independent : entry f.coefficients n = 0) : f.value (Fin.snoc x u) = f.value x := by
  simp only [Form.value, dot_with_remainder, independent, Rat.cast_zero, zero_mul, add_zero]

def RowIndependent (n : Nat) (r : Row) : Prop :=
  entry r.coeffs n = 0 ∨
    (∀ i : Fin n, entry r.coeffs i = 0) ∧ |entry r.coeffs n| ≤ r.bound

instance (n : Nat) (r : Row) : Decidable (RowIndependent n r) := by
  unfold RowIndependent
  infer_instance

theorem replace_remainder {n : Nat} {r : Row} {x : Fin n → ℝ} {old new : ℝ}
    (independent : RowIndependent n r) (has : Satisfies (Fin.snoc x old) r)
    (small : |new| ≤ 1) : Satisfies (Fin.snoc x new) r := by
  simp only [Satisfies, dot_with_remainder] at has ⊢
  rcases independent with zero | ⟨physical, enough⟩
  · simpa only [zero, Rat.cast_zero, zero_mul, add_zero] using has
  · simp only [physical, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have allowed : |(entry r.coeffs n : ℝ)| ≤ (r.bound : ℝ) := by exact_mod_cast enough
    calc
      (entry r.coeffs n : ℝ) * new ≤ |(entry r.coeffs n : ℝ) * new| := le_abs_self _
      _ = |(entry r.coeffs n : ℝ)| * |new| := abs_mul _ _
      _ ≤ |(entry r.coeffs n : ℝ)| * 1 := mul_le_mul_of_nonneg_left small (abs_nonneg _)
      _ ≤ (r.bound : ℝ) := by simpa only [mul_one] using allowed

theorem replace_remainder_rows {n : Nat} (rows : List NamedRow) {x : Fin n → ℝ} {old new : ℝ}
    (independent : ∀ row ∈ rows, RowIndependent n row.row) (has : FitsNamed rows (Fin.snoc x old))
    (small : |new| ≤ 1) : FitsNamed rows (Fin.snoc x new) :=
  fun row member => replace_remainder (independent row member) (has row member) small

theorem fits_append {d : Nat} (left right : List NamedRow) (x : Fin d → ℝ) :
    FitsNamed (left ++ right) x ↔ FitsNamed left x ∧ FitsNamed right x := by
  simp only [FitsNamed, List.forall_mem_append]

theorem fits_flatMap {d : Nat} {α : Type} (entries : List α) (rows : α → List NamedRow) (x : Fin d → ℝ) :
    FitsNamed (entries.flatMap rows) x ↔ ∀ member ∈ entries, FitsNamed (rows member) x := by
  simp only [FitsNamed, List.forall_mem_flatMap]

theorem satisfies_reading_rows {d : Nat} (name : String) (r : Reduction) (reading : Band)
    (x : Fin d → ℝ) :
    FitsNamed (readingRows name r reading) x ↔
      (reading.1 : ℝ) - r.radius ≤ r.nominal.value x ∧ r.nominal.value x ≤ (reading.2 : ℝ) + r.radius := by
  simp only [readingRows, FitsNamed, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, and_true,
    Satisfies, Form.value, Rat.cast_add, Rat.cast_sub, negativeEntry, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨hi, lo⟩
    exact ⟨by linarith only [lo], by linarith only [hi]⟩
  · rintro ⟨lo, hi⟩
    exact ⟨by linarith only [hi], by linarith only [lo]⟩

#print axioms replace_remainder_rows
#print axioms satisfies_reading_rows
end SciCert.Statistics.StagedContinuousCoordinates
