import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Primal points and Farkas certificates for finite systems of closed affine
inequalities with rational data. The conclusions quantify over real coordinates. -/
namespace SciCert.Statistics.AffineFeasibility

open scoped BigOperators

structure Row where
  coeffs : List ℚ
  bound : ℚ
  deriving DecidableEq

abbrev Shape (d : Nat) (rows : List Row) :=
  0 < d ∧ ∀ i : Fin rows.length, (rows.get i).coeffs.length = d

def coeff (r : Row) (j : Nat) : ℚ := r.coeffs[j]?.getD 0
def entry (p : List ℚ) (j : Nat) : ℚ := p[j]?.getD 0

abbrev PointOK (d : Nat) (rows : List Row) (p : List ℚ) :=
  Shape d rows ∧ p.length = d ∧ ∀ i : Fin rows.length,
    (∑ j : Fin d, coeff (rows.get i) j * entry p j) ≤ (rows.get i).bound

abbrev DualOK (d : Nat) (rows : List Row) (w : List ℚ) :=
  Shape d rows ∧ w.length = rows.length ∧
    (∀ i : Fin rows.length, 0 ≤ entry w i) ∧
    (∀ j : Fin d, (∑ i : Fin rows.length, entry w i * coeff (rows.get i) j) = 0) ∧
    (∑ i : Fin rows.length, entry w i * (rows.get i).bound) < 0

def Fits (d : Nat) (rows : List Row) (x : Fin d → ℝ) : Prop :=
  ∀ i : Fin rows.length, (∑ j : Fin d, (coeff (rows.get i) j : ℝ) * x j) ≤ ((rows.get i).bound : ℝ)

theorem point_sound {d rows p} (h : PointOK d rows p) :
    Fits d rows (fun j => (entry p j : ℝ)) := by
  intro i
  dsimp only
  exact_mod_cast h.2.2 i

theorem dual_sound {d rows w} (h : DualOK d rows w) : ¬ ∃ x, Fits d rows x := by
  obtain ⟨_, _, nonnegW, cancel, rhs⟩ := h
  rintro ⟨x, fits⟩
  have cancelReal (j : Fin d) :
      (∑ i : Fin rows.length, (entry w i : ℝ) * (coeff (rows.get i) j : ℝ)) = 0 := by
    exact_mod_cast cancel j
  have negReal : (∑ i : Fin rows.length, (entry w i : ℝ) * ((rows.get i).bound : ℝ)) < 0 := by
    exact_mod_cast rhs
  have bound : (∑ i : Fin rows.length, (entry w i : ℝ) *
      (∑ j : Fin d, (coeff (rows.get i) j : ℝ) * x j)) ≤
      ∑ i : Fin rows.length, (entry w i : ℝ) * ((rows.get i).bound : ℝ) := by
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (fits i) (by exact_mod_cast nonnegW i)
  have zero : (∑ i : Fin rows.length, (entry w i : ℝ) *
      (∑ j : Fin d, (coeff (rows.get i) j : ℝ) * x j)) = 0 := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cancelReal, zero_mul, Finset.sum_const_zero]
  rw [zero] at bound
  exact (not_lt_of_ge bound) negReal

#print axioms point_sound
#print axioms dual_sound
end SciCert.Statistics.AffineFeasibility
