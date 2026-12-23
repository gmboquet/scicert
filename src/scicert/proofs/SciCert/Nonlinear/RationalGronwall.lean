import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option maxHeartbeats 800000

namespace SciCert.Nonlinear

open scoped BigOperators

/-- The exact rational Taylor-plus-geometric-tail formula used by the host.
After the retained degree, each exponential term ratio is at most z/(degree+2). -/
def rationalExpUpper (degree : ℕ) (z : ℚ) : ℚ :=
  (∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℚ)) +
    (z ^ (degree + 1) / ((degree + 1).factorial : ℚ)) /
      (1 - z / (degree + 2))

/-- Real-valued form of the same certified upper-enclosure formula. -/
noncomputable def expUpper (degree : ℕ) (z : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℝ)) +
    (z ^ (degree + 1) / ((degree + 1).factorial : ℝ)) /
      (1 - z / (degree + 2))

theorem rationalExpUpper_cast (degree : ℕ) (z : ℚ) :
    (rationalExpUpper degree z : ℝ) = expUpper degree (z : ℝ) := by
  simp [rationalExpUpper, expUpper]

private theorem exp_term_succ (z : ℝ) (m : ℕ) :
    z ^ (m + 1) / ((m + 1).factorial : ℝ) =
      (z ^ m / (m.factorial : ℝ)) * (z / (m + 1)) := by
  rw [Nat.factorial_succ, pow_succ]
  have hfactorial : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- Every post-truncation exponential term is bounded by the declared geometric
series. This is the actual tail argument, not an approximate exponential value. -/
private theorem exp_tail_term_le (degree : ℕ) (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
    z ^ (degree + 1 + k) / ((degree + 1 + k).factorial : ℝ) ≤
      (z ^ (degree + 1) / ((degree + 1).factorial : ℝ)) *
        (z / (degree + 2)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let m := degree + 1 + k
    have hm : degree + 1 + (k + 1) = m + 1 := by omega
    have hden : (degree : ℝ) + 2 ≤ (m : ℝ) + 1 := by
      dsimp [m]
      push_cast
      linarith
    have hpositive : 0 < (degree : ℝ) + 2 := by positivity
    have hright : 0 ≤ z / (m + 1) := by positivity
    have hratio : z / (m + 1) ≤ z / (degree + 2) := by
      apply div_le_div_of_nonneg_left hz hpositive
      linarith
    have hleft : 0 ≤ z ^ (degree + 1 + k) /
        ((degree + 1 + k).factorial : ℝ) := by positivity
    have hpow : 0 ≤ (z / (degree + 2)) ^ k := by positivity
    rw [hm, exp_term_succ]
    calc
      (z ^ m / (m.factorial : ℝ)) * (z / (m + 1)) ≤
          ((z ^ (degree + 1) / ((degree + 1).factorial : ℝ)) *
            (z / (degree + 2)) ^ k) * (z / (degree + 2)) := by
        apply mul_le_mul ih hratio hright
        positivity
      _ = (z ^ (degree + 1) / ((degree + 1).factorial : ℝ)) *
          (z / (degree + 2)) ^ (k + 1) := by rw [pow_succ]; ring

/-- Rational-host-equivalent Taylor and geometric tail encloses the real
exponential whenever the declared tail ratio is nonnegative and below one. -/
theorem exp_le_expUpper (degree : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hratio : z / (degree + 2) < 1) : Real.exp z ≤ expUpper degree z := by
  let a := z ^ (degree + 1) / ((degree + 1).factorial : ℝ)
  let r := z / (degree + 2)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := hratio
  have hgeom : Summable (fun k : ℕ => a * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left a
  have hexp : Summable (fun k : ℕ => z ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial z
  have hshift : Summable (fun k : ℕ =>
      z ^ (degree + 1 + k) / ((degree + 1 + k).factorial : ℝ)) := by
    have shifted := (summable_nat_add_iff (degree + 1)).2 hexp
    simpa only [Nat.add_comm] using shifted
  have htail : (∑' k : ℕ, z ^ (degree + 1 + k) /
      ((degree + 1 + k).factorial : ℝ)) ≤ ∑' k : ℕ, a * r ^ k := by
    apply hshift.tsum_le_tsum
    · intro k
      exact exp_tail_term_le degree z hz k
    · exact hgeom
  have hgeometric : (∑' k : ℕ, a * r ^ k) = a / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    rfl
  rw [hgeometric] at htail
  have hsplit := hexp.sum_add_tsum_nat_add (degree + 1)
  have htail_order : (∑' k : ℕ, z ^ (k + (degree + 1)) /
      ((k + (degree + 1)).factorial : ℝ)) =
      ∑' k : ℕ, z ^ (degree + 1 + k) / ((degree + 1 + k).factorial : ℝ) := by
    apply tsum_congr
    intro k
    rw [Nat.add_comm k (degree + 1)]
  rw [htail_order] at hsplit
  calc
    Real.exp z = ∑' k : ℕ, z ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    _ = (∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℝ)) +
        ∑' k : ℕ, z ^ (degree + 1 + k) / ((degree + 1 + k).factorial : ℝ) :=
      hsplit.symm
    _ ≤ (∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℝ)) +
        a / (1 - r) := add_le_add_left htail _
    _ = expUpper degree z := by rfl

/-- The one-step defect recurrence used for a nonzero Lipschitz constant.
It includes the declared defect, roundoff and incoming error separately. -/
noncomputable def gronwallStep (previousError defect amplification lipschitz roundoff : ℝ) : ℝ :=
  previousError * amplification + defect * ((amplification - 1) / lipschitz) + roundoff

#print axioms exp_le_expUpper
#print axioms rationalExpUpper_cast

end SciCert.Nonlinear
