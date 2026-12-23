import SciCert.Nonlinear.RationalGronwall
import SciCert.Nonlinear.VectorQuadraticMidpoint

set_option maxHeartbeats 800000

namespace SciCert.Nonlinear

/-- The declared closed box for the retained coupled fixture. -/
def inLotkaVolterraBox (x : Fin 2 → ℝ) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2

/-- Direct componentwise maximum-norm Lipschitz bound on the declared box.
The mixed quadratic terms are retained; no diagonal approximation is used. -/
theorem lotka_volterra_box_lipschitz_components
    (x y : Fin 2 → ℝ) (hx : inLotkaVolterraBox x) (hy : inLotkaVolterraBox y) (i : Fin 2) :
    |lotkaVolterraField x i - lotkaVolterraField y i| ≤
      3 * max |x 0 - y 0| |x 1 - y 1| := by
  rcases hx with ⟨hx0, hx2, hx1, hx12⟩
  rcases hy with ⟨hy0, hy2, hy1, hy12⟩
  have hxcoef : |1 - x 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hxcoef' : |x 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm0 := le_max_left |x 0 - y 0| |x 1 - y 1|
  have hm1 := le_max_right |x 0 - y 0| |x 1 - y 1|
  fin_cases i
  · change |x 0 * (1 - x 1) - y 0 * (1 - y 1)| ≤ _
    rw [show x 0 * (1 - x 1) - y 0 * (1 - y 1) =
      (x 0 - y 0) * (1 - x 1) - y 0 * (x 1 - y 1) by ring]
    calc
      |(x 0 - y 0) * (1 - x 1) - y 0 * (x 1 - y 1)| ≤
          |(x 0 - y 0) * (1 - x 1)| + |y 0 * (x 1 - y 1)| := abs_sub _ _
      _ = |x 0 - y 0| * |1 - x 1| + |y 0| * |x 1 - y 1| := by
        rw [abs_mul, abs_mul]
      _ ≤ |x 0 - y 0| * 1 + 2 * |x 1 - y 1| := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hxcoef (abs_nonneg _)
        · rw [abs_of_nonneg hy0]
          exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
      _ ≤ 3 * max |x 0 - y 0| |x 1 - y 1| := by
        nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
  · change |x 1 * (x 0 - 1) - y 1 * (y 0 - 1)| ≤ _
    rw [show x 1 * (x 0 - 1) - y 1 * (y 0 - 1) =
      y 1 * (x 0 - y 0) + (x 1 - y 1) * (x 0 - 1) by ring]
    calc
      |y 1 * (x 0 - y 0) + (x 1 - y 1) * (x 0 - 1)| ≤
          |y 1 * (x 0 - y 0)| + |(x 1 - y 1) * (x 0 - 1)| := abs_add_le _ _
      _ = |y 1| * |x 0 - y 0| + |x 1 - y 1| * |x 0 - 1| := by
        rw [abs_mul, abs_mul]
      _ ≤ 2 * |x 0 - y 0| + |x 1 - y 1| * 1 := by
        apply add_le_add
        · rw [abs_of_nonneg hy1]
          exact mul_le_mul_of_nonneg_right hy12 (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left hxcoef' (abs_nonneg _)
      _ ≤ 3 * max |x 0 - y 0| |x 1 - y 1| := by
        nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]

/-- Exact host-equivalent degree-64 rational upper enclosure for exp(3/10). -/
def lotkaVolterraGrowth : ℚ := rationalExpUpper 64 (3 / 10)

/-- The one retained step starts with zero error, uses declared defect one,
Lipschitz constant three and zero roundoff. -/
def lotkaVolterraTrajectoryError : ℚ := (lotkaVolterraGrowth - 1) / 3

theorem lotka_volterra_exp_le_growth :
    Real.exp (3 / 10) ≤ (lotkaVolterraGrowth : ℝ) := by
  rw [lotkaVolterraGrowth, rationalExpUpper_cast]
  convert exp_le_expUpper 64 (3 / 10) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem lotka_volterra_growth_le_two : lotkaVolterraGrowth ≤ 2 := by
  decide +kernel

theorem lotka_volterra_trajectory_error_le_one : lotkaVolterraTrajectoryError ≤ 1 := by
  decide +kernel

theorem lotka_volterra_trajectory_error_cast :
    (lotkaVolterraTrajectoryError : ℝ) =
      gronwallStep 0 1 lotkaVolterraGrowth 3 0 := by
  simp [lotkaVolterraTrajectoryError, gronwallStep]

#print axioms lotka_volterra_box_lipschitz_components
#print axioms lotka_volterra_exp_le_growth
#print axioms lotka_volterra_growth_le_two
#print axioms lotka_volterra_trajectory_error_le_one
#print axioms lotka_volterra_trajectory_error_cast

end SciCert.Nonlinear
