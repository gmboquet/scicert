import SciCert.Nonlinear.RationalGronwall

set_option maxHeartbeats 800000

/-! Exact stage equations, affine continuous defects and rational Grönwall
constants for the retained frozen-slow/fast-micro/slow-macro fixtures. -/
namespace SciCert.Nonlinear

/-- One fast explicit-Euler microstep with the slow value frozen at macro start. -/
noncomputable def fastMicroTarget
    (fastSelf fastOther fastOffset slowStart fastLeft microStep : ℝ) : ℝ :=
  fastLeft + microStep * (fastSelf * fastLeft + fastOther * slowStart + fastOffset)

/-- One slow explicit-Euler macro-step using the final fast microstate. -/
noncomputable def slowMacroTarget
    (slowSelf slowOther slowOffset slowStart fastFinal slowNextStep : ℝ) : ℝ :=
  slowStart + slowNextStep * (slowSelf * slowStart + slowOther * fastFinal + slowOffset)

/-- The two residual equations used at every fast/slow stage boundary. -/
theorem multirate_stage_residuals_eq_zero_iff
    (fastSelf fastOther fastOffset slowSelf slowOther slowOffset : ℝ)
    (slowStart fastLeft fastRight fastFinal slowNext step microStep : ℝ) :
    fastRight - fastMicroTarget fastSelf fastOther fastOffset slowStart fastLeft microStep = 0 ∧
      slowNext - slowMacroTarget slowSelf slowOther slowOffset slowStart fastFinal step = 0 ↔
    fastRight = fastMicroTarget fastSelf fastOther fastOffset slowStart fastLeft microStep ∧
      slowNext = slowMacroTarget slowSelf slowOther slowOffset slowStart fastFinal step := by
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Fast-component residual with both state pairs at the same microstep endpoints. -/
noncomputable def fastStageDefect
    (fastSelf fastOther fastOffset slowStart slowNext fastLeft fastRight microStep tau : ℝ) : ℝ :=
  (fastRight - fastLeft) / microStep -
    (fastSelf * (fastLeft + (fastRight - fastLeft) * tau) +
      fastOther * (slowStart + (slowNext - slowStart) * tau) + fastOffset)

/-- Slow-component residual with the slow interpolant restricted to the same microstep. -/
noncomputable def slowStageDefect
    (slowSelf slowOther slowOffset slowStart slowNext fastLeft fastRight step tau : ℝ) : ℝ :=
  (slowNext - slowStart) / step -
    (slowSelf * (slowStart + (slowNext - slowStart) * tau) +
      slowOther * (fastLeft + (fastRight - fastLeft) * tau) + slowOffset)

/-- An affine residual is bounded by its two absolute endpoint values. -/
theorem affine_segment_residual_le (left right tau : ℝ) (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |(1 - tau) * left + tau * right| ≤ max |left| |right| := by
  have hleft := abs_le.mp (le_max_left |left| |right|)
  have hright := abs_le.mp (le_max_right |left| |right|)
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr htau1)
      (show 0 ≤ left + max |left| |right| by linarith [hleft.1]),
      mul_nonneg htau0 (show 0 ≤ right + max |left| |right| by linarith [hright.1])]
  · nlinarith [mul_nonneg (sub_nonneg.mpr htau1)
      (show 0 ≤ max |left| |right| - left by linarith [hleft.2]),
      mul_nonneg htau0 (show 0 ≤ max |left| |right| - right by linarith [hright.2])]

/-- The fast affine residual, including frozen-slow lag and interpolation, is
bounded on the whole normalized microstep rather than only at its endpoints. -/
theorem fast_stage_defect_le
    (fastSelf fastOther fastOffset slowStart slowNext fastLeft fastRight microStep tau : ℝ)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
      fastLeft fastRight microStep tau| ≤
    max
      |fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
        fastLeft fastRight microStep 0|
      |fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
        fastLeft fastRight microStep 1| := by
  rw [show fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
      fastLeft fastRight microStep tau =
    (1 - tau) * fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
      fastLeft fastRight microStep 0 +
    tau * fastStageDefect fastSelf fastOther fastOffset slowStart slowNext
      fastLeft fastRight microStep 1 by
    unfold fastStageDefect
    ring]
  exact affine_segment_residual_le _ _ tau htau0 htau1

/-- The slow affine residual on the whole normalized microstep. -/
theorem slow_stage_defect_le
    (slowSelf slowOther slowOffset slowStart slowNext fastLeft fastRight step tau : ℝ)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
      fastLeft fastRight step tau| ≤
    max
      |slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
        fastLeft fastRight step 0|
      |slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
        fastLeft fastRight step 1| := by
  rw [show slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
      fastLeft fastRight step tau =
    (1 - tau) * slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
      fastLeft fastRight step 0 +
    tau * slowStageDefect slowSelf slowOther slowOffset slowStart slowNext
      fastLeft fastRight step 1 by
    unfold slowStageDefect
    ring]
  exact affine_segment_residual_le _ _ tau htau0 htau1

/-- Retained two-microstep positive: both fast equations and the slow equation hold. -/
theorem multirate_candidate_residuals :
    (1 / 8 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2) 0 0 (1 / 4) = 0 ∧
    (3 / 16 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2) 0 (1 / 8) (1 / 4) = 0 ∧
    (35 / 64 : ℝ) - slowMacroTarget (-1) (1 / 2) 1 0 (3 / 16) (1 / 2) = 0 := by
  norm_num [fastMicroTarget, slowMacroTarget]

/-- The retained second stage uses one microstep, not the first stage's ratio two. -/
theorem multirate_second_candidate_residuals :
    (189 / 1024 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2)
      (35 / 64) (3 / 16) (1 / 4) = 0 ∧
    (5597 / 8192 : ℝ) - slowMacroTarget (-1) (1 / 2) 1
      (35 / 64) (189 / 1024) (1 / 4) = 0 := by
  norm_num [fastMicroTarget, slowMacroTarget]

/-- Changing the first fast microstate invalidates its actual stage equation. -/
theorem multirate_changed_fast_micro_rejected :
    (1 / 7 : ℝ) - fastMicroTarget (-2) (-1 / 4) (1 / 2) 0 0 (1 / 4) ≠ 0 := by
  norm_num [fastMicroTarget]

/-- Changing the slow macro state invalidates its actual stage equation. -/
theorem multirate_changed_slow_macro_rejected :
    (1 / 2 : ℝ) - slowMacroTarget (-1) (1 / 2) 1 0 (3 / 16) (1 / 2) ≠ 0 := by
  norm_num [slowMacroTarget]

/-- Exact host-equivalent degree-64 enclosures for the two realized macro steps. -/
def affineMultirateGrowth : ℚ := rationalExpUpper 64 (9 / 8)
def affineMultirateSecondGrowth : ℚ := rationalExpUpper 64 (9 / 16)
def affineMultirateTwoStepGrowth : ℚ := affineMultirateGrowth * affineMultirateSecondGrowth

/-- The declared defect five and roundoff zero enter these recurrences directly. -/
def affineMultirateTrajectoryError : ℚ :=
  5 * ((affineMultirateGrowth - 1) / (9 / 4))
def affineMultirateTwoStepTrajectoryError : ℚ :=
  affineMultirateTrajectoryError * affineMultirateSecondGrowth +
    5 * ((affineMultirateSecondGrowth - 1) / (9 / 4))

theorem affine_multirate_exp_le_growth :
    Real.exp (9 / 8) ≤ (affineMultirateGrowth : ℝ) := by
  rw [affineMultirateGrowth, rationalExpUpper_cast]
  convert exp_le_expUpper 64 (9 / 8) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem affine_multirate_second_exp_le_growth :
    Real.exp (9 / 16) ≤ (affineMultirateSecondGrowth : ℝ) := by
  rw [affineMultirateSecondGrowth, rationalExpUpper_cast]
  convert exp_le_expUpper 64 (9 / 16) (by norm_num) (by norm_num) using 1 <;> norm_num

theorem affine_multirate_growth_le_hundred : affineMultirateGrowth ≤ 100 := by
  decide +kernel

theorem affine_multirate_two_step_growth_le_hundred : affineMultirateTwoStepGrowth ≤ 100 := by
  decide +kernel

theorem affine_multirate_trajectory_error_le_hundred : affineMultirateTrajectoryError ≤ 100 := by
  decide +kernel

theorem affine_multirate_two_step_trajectory_error_le_hundred :
    affineMultirateTwoStepTrajectoryError ≤ 100 := by
  decide +kernel

theorem affine_multirate_two_step_growth_cast :
    (affineMultirateTwoStepGrowth : ℝ) =
      (affineMultirateGrowth : ℝ) * (affineMultirateSecondGrowth : ℝ) := by
  simp [affineMultirateTwoStepGrowth]

theorem affine_multirate_trajectory_error_cast :
    (affineMultirateTrajectoryError : ℝ) =
      gronwallStep 0 5 affineMultirateGrowth (9 / 4) 0 := by
  simp [affineMultirateTrajectoryError, gronwallStep]

theorem affine_multirate_two_step_trajectory_error_cast :
    (affineMultirateTwoStepTrajectoryError : ℝ) =
      gronwallStep affineMultirateTrajectoryError 5 affineMultirateSecondGrowth (9 / 4) 0 := by
  simp [affineMultirateTwoStepTrajectoryError, gronwallStep]

#print axioms multirate_stage_residuals_eq_zero_iff
#print axioms multirate_candidate_residuals
#print axioms multirate_second_candidate_residuals
#print axioms multirate_changed_fast_micro_rejected
#print axioms multirate_changed_slow_macro_rejected
#print axioms fast_stage_defect_le
#print axioms slow_stage_defect_le
#print axioms affine_multirate_exp_le_growth
#print axioms affine_multirate_second_exp_le_growth
#print axioms affine_multirate_growth_le_hundred
#print axioms affine_multirate_two_step_growth_le_hundred
#print axioms affine_multirate_trajectory_error_le_hundred
#print axioms affine_multirate_two_step_trajectory_error_le_hundred
#print axioms affine_multirate_two_step_growth_cast
#print axioms affine_multirate_trajectory_error_cast
#print axioms affine_multirate_two_step_trajectory_error_cast

end SciCert.Nonlinear
