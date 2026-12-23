import SciCert.Statistics.AffineFeasibility

/-! Exact certificates for affine systems with open and closed boundaries.
A nonnegative combination contradicts the system if its coefficients cancel
and its bound is negative, or its bound is zero and a strict row contributes. -/
namespace SciCert.Statistics.MixedAffineFeasibility

open scoped BigOperators
open AffineFeasibility (Row Shape coeff entry)

def strictRow (tags : List Bool) (i : Nat) : Bool := tags[i]?.getD false

abbrev PointOK (d : Nat) (rows : List Row) (tags : List Bool) (point : List ℚ) :=
  Shape d rows ∧ tags.length = rows.length ∧ point.length = d ∧
    ∀ i : Fin rows.length,
      let lhs := ∑ j : Fin d, coeff (rows.get i) j * entry point j
      if strictRow tags i then lhs < (rows.get i).bound else lhs ≤ (rows.get i).bound

abbrev DualOK (d : Nat) (rows : List Row) (tags : List Bool) (weights : List ℚ) :=
  Shape d rows ∧ tags.length = rows.length ∧ weights.length = rows.length ∧
    (∀ i : Fin rows.length, 0 ≤ entry weights i) ∧
    (∀ j : Fin d, (∑ i : Fin rows.length, entry weights i * coeff (rows.get i) j) = 0) ∧
    let rhs := ∑ i : Fin rows.length, entry weights i * (rows.get i).bound
    rhs ≤ 0 ∧ (rhs < 0 ∨ ∃ i : Fin rows.length, strictRow tags i = true ∧ 0 < entry weights i)

def Fits (d : Nat) (rows : List Row) (tags : List Bool) (x : Fin d → ℝ) : Prop :=
  ∀ i : Fin rows.length,
    let lhs := ∑ j : Fin d, (coeff (rows.get i) j : ℝ) * x j
    if strictRow tags i then lhs < (rows.get i).bound else lhs ≤ (rows.get i).bound

theorem point_sound {d rows tags point} (h : PointOK d rows tags point) :
    Fits d rows tags (fun j => (entry point j : ℝ)) := by
  intro i
  have checked := h.2.2.2 i
  dsimp only at checked ⊢
  cases tag : strictRow tags i <;> simp only [tag, Bool.false_eq_true, if_false, if_true] at checked ⊢
  all_goals exact_mod_cast checked

theorem dual_sound {d rows tags weights} (h : DualOK d rows tags weights) :
    ¬ ∃ x, Fits d rows tags x := by
  obtain ⟨_, _, _, nonneg, cancel, rhs, contradiction⟩ := h
  rintro ⟨x, fits⟩
  let lhs (i : Fin rows.length) : ℝ :=
    (entry weights i : ℝ) * (∑ j : Fin d, (coeff (rows.get i) j : ℝ) * x j)
  let bound (i : Fin rows.length) : ℝ := (entry weights i : ℝ) * ((rows.get i).bound : ℝ)
  have nonnegReal (i : Fin rows.length) : (0 : ℝ) ≤ entry weights i := by
    exact_mod_cast nonneg i
  have cancelReal (j : Fin d) :
      (∑ i : Fin rows.length, (entry weights i : ℝ) * (coeff (rows.get i) j : ℝ)) = 0 := by
    exact_mod_cast cancel j
  have zero : (∑ i, lhs i) = 0 := by
    dsimp only [lhs]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cancelReal, zero_mul, Finset.sum_const_zero]
  have rowLe (i : Fin rows.length) : lhs i ≤ bound i := by
    apply mul_le_mul_of_nonneg_left _ (nonnegReal i)
    have row := fits i
    dsimp only at row
    cases tag : strictRow tags i <;> simp only [tag, Bool.false_eq_true, if_false, if_true] at row
    · exact row
    · exact row.le
  rcases contradiction with negative | ⟨i, tag, positive⟩
  · have impossible : (∑ i, lhs i) ≤ ∑ i, bound i := Finset.sum_le_sum (fun i _ => rowLe i)
    have negativeReal : (∑ i, bound i) < 0 := by
      dsimp only [bound]
      exact_mod_cast negative
    rw [zero] at impossible
    exact (not_lt_of_ge impossible) negativeReal
  · have row := fits i
    dsimp only at row
    simp only [tag, if_true] at row
    have strict : lhs i < bound i := mul_lt_mul_of_pos_left row (by exact_mod_cast positive)
    have impossible := Finset.sum_lt_sum (fun i _ => rowLe i) ⟨i, Finset.mem_univ i, strict⟩
    have rhsReal : (∑ i, bound i) ≤ 0 := by
      dsimp only [bound]
      exact_mod_cast rhs
    rw [zero] at impossible
    exact (not_lt_of_ge rhsReal) impossible

#print axioms point_sound
#print axioms dual_sound
end SciCert.Statistics.MixedAffineFeasibility
