import Mathlib.Tactic

set_option maxHeartbeats 800000

namespace SciCert.Nonlinear

open Set NNReal Function

/-- Convex time parameterization of the piecewise-linear stage trajectory. -/
noncomputable def stageInterpolant (previous next : ℝ) (tau : ℝ) : ℝ :=
  (1 - tau) * previous + tau * next

/-- A scalar quadratic vector field; no vector or general nonlinear field is represented. -/
noncomputable def quadraticField (a b c x : ℝ) : ℝ :=
  a * x ^ 2 + b * x + c

/-- Actual explicit-midpoint RK2 internal stage for a scalar quadratic field. -/
noncomputable def quadraticMidpointState (a b c previous step : ℝ) : ℝ :=
  previous + (step / 2) * quadraticField a b c previous

/-- Actual explicit-midpoint RK2 next state for a scalar quadratic field. -/
noncomputable def quadraticMidpointNext (a b c previous midpoint step : ℝ) : ℝ :=
  previous + step * quadraticField a b c midpoint

noncomputable def quadraticMidpointResidual
    (a b c previous midpoint step : ℝ) : ℝ :=
  midpoint - quadraticMidpointState a b c previous step

noncomputable def quadraticNextResidual
    (a b c previous midpoint next step : ℝ) : ℝ :=
  next - quadraticMidpointNext a b c previous midpoint step

/-- Both RK2 equations, rather than a supplied defect label, establish stage correspondence. -/
theorem quadratic_explicit_midpoint_residuals_eq_zero_iff
    (a b c previous midpoint next step : ℝ) :
    quadraticMidpointResidual a b c previous midpoint step = 0 ∧
      quadraticNextResidual a b c previous midpoint next step = 0 ↔
    midpoint = quadraticMidpointState a b c previous step ∧
      next = quadraticMidpointNext a b c previous midpoint step := by
  unfold quadraticMidpointResidual quadraticNextResidual
  constructor
  · intro h
    constructor <;> linarith [h.1, h.2]
  · intro h
    constructor <;> linarith [h.1, h.2]

/-- Derivative-minus-vector-field residual on one linear half-stage. -/
noncomputable def quadraticStageDefect
    (a b c previous next step tau : ℝ) : ℝ :=
  (next - previous) / step - quadraticField a b c (stageInterpolant previous next tau)

/-- The unique critical normalized time of the quadratic residual.  The value
zero when its denominator vanishes is harmless: the residual is then affine or constant. -/
noncomputable def quadraticStageCriticalTau (a b previous next : ℝ) : ℝ :=
  -(2 * a * previous + b) / (2 * a * (next - previous))

/-- Exact supremum of the absolute quadratic residual on normalized time [0,1].
An absolute extremum occurs at an endpoint or at the critical time when interior. -/
noncomputable def quadraticStageDefectBound
    (a b c previous next step : ℝ) : ℝ :=
  max
    (max |quadraticStageDefect a b c previous next step 0|
      |quadraticStageDefect a b c previous next step 1|)
    (if 0 ≤ quadraticStageCriticalTau a b previous next ∧
        quadraticStageCriticalTau a b previous next ≤ 1 then
      |quadraticStageDefect a b c previous next step
        (quadraticStageCriticalTau a b previous next)|
    else 0)

/-- The two-half-stage continuous defect used by actual explicit-midpoint RK2. -/
noncomputable def quadraticMidpointDefect
    (a b c previous midpoint next step : ℝ) : ℝ :=
  max
    (quadraticStageDefectBound a b c previous midpoint (step / 2))
    (quadraticStageDefectBound a b c midpoint next (step / 2))

private theorem quadratic_derivative_abs_le_endpoint_max
    (a b lower upper x : ℝ) (hx : x ∈ Icc lower upper) :
    |2 * a * x + b| ≤ max |2 * a * lower + b| |2 * a * upper + b| := by
  have hl := abs_le.mp (le_max_left |2 * a * lower + b| |2 * a * upper + b|)
  have hu := abs_le.mp (le_max_right |2 * a * lower + b| |2 * a * upper + b|)
  apply abs_le.mpr
  constructor <;> by_cases ha : 0 ≤ a
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.1)]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha' (sub_nonpos.mpr hx.2)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2)]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    nlinarith [mul_nonneg_of_nonpos_of_nonpos ha' (sub_nonpos.mpr hx.1)]

/-- The endpoint maximum is a rigorous Lipschitz bound on the whole interval. -/
theorem quadratic_field_lipschitz_on_Icc (a b c lower upper : ℝ) :
    LipschitzOnWith
      (Real.toNNReal (max |2 * a * lower + b| |2 * a * upper + b|))
      (quadraticField a b c) (Icc lower upper) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hx' := quadratic_derivative_abs_le_endpoint_max a b lower upper x hx
  have hy' := quadratic_derivative_abs_le_endpoint_max a b lower upper y hy
  have hmean : |a * (x + y) + b| ≤ max |2 * a * lower + b| |2 * a * upper + b| := by
    have htri : |a * (x + y) + b| ≤
        (|2 * a * x + b| + |2 * a * y + b|) / 2 := by
      rw [show a * (x + y) + b = ((2 * a * x + b) + (2 * a * y + b)) / 2 by ring]
      calc
        |((2 * a * x + b) + (2 * a * y + b)) / 2| =
            |(2 * a * x + b) + (2 * a * y + b)| / 2 := by
          rw [abs_div]
          norm_num
        _ ≤ (|2 * a * x + b| + |2 * a * y + b|) / 2 := by
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    linarith
  rw [Real.dist_eq, Real.dist_eq]
  have hfactor : quadraticField a b c x - quadraticField a b c y =
      (x - y) * (a * (x + y) + b) := by
    unfold quadraticField
    ring
  rw [hfactor, abs_mul]
  calc
    |x - y| * |a * (x + y) + b| ≤
        |x - y| * max |2 * a * lower + b| |2 * a * upper + b| :=
      mul_le_mul_of_nonneg_left hmean (abs_nonneg _)
    _ = max |2 * a * lower + b| |2 * a * upper + b| * |x - y| := by ring
    _ = (Real.toNNReal (max |2 * a * lower + b| |2 * a * upper + b|) : ℝ) * |x - y| := by
      rw [Real.coe_toNNReal _ (le_trans (abs_nonneg _) (le_max_left _ _))]

private theorem quadratic_stage_defect_chord
    (a b c previous next step tau : ℝ) :
    quadraticStageDefect a b c previous next step tau =
      (1 - tau) * quadraticStageDefect a b c previous next step 0 +
        tau * quadraticStageDefect a b c previous next step 1 +
          a * (next - previous) ^ 2 * tau * (1 - tau) := by
  unfold quadraticStageDefect quadraticField stageInterpolant
  ring

private theorem quadratic_stage_defect_vertex
    (a b c previous next step tau : ℝ)
    (hden : 2 * a * (next - previous) ≠ 0) :
    quadraticStageDefect a b c previous next step tau =
      quadraticStageDefect a b c previous next step
        (quadraticStageCriticalTau a b previous next) -
        a * (next - previous) ^ 2 *
          (tau - quadraticStageCriticalTau a b previous next) ^ 2 := by
  have ha : a ≠ 0 := by
    intro h
    apply hden
    simp [h]
  have hn : next - previous ≠ 0 := by
    intro h
    apply hden
    simp [h]
  unfold quadraticStageCriticalTau
  unfold quadraticStageDefect quadraticField stageInterpolant
  field_simp [ha, hn]
  ring

/-- General exact continuous defect bound: endpoints alone are insufficient when
the critical time is interior, and that critical residual is explicitly included. -/
theorem quadratic_stage_defect_le
    (a b c previous next step tau : ℝ) (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |quadraticStageDefect a b c previous next step tau| ≤
      quadraticStageDefectBound a b c previous next step := by
  let critical := quadraticStageCriticalTau a b previous next
  let residual := quadraticStageDefect a b c previous next step
  by_cases hden : 2 * a * (next - previous) = 0
  · have haffine : a = 0 ∨ next - previous = 0 := by
      rcases mul_eq_zero.mp hden with h | h
      · left
        linarith
      · exact Or.inr h
    have hdefect : quadraticStageDefectBound a b c previous next step =
        max |residual 0| |residual 1| := by
      simp [quadraticStageDefectBound, residual, quadraticStageCriticalTau, hden]
    rw [hdefect]
    rcases haffine with ha | hn
    · have hrep := quadratic_stage_defect_chord a b c previous next step tau
      change residual tau = (1 - tau) * residual 0 + tau * residual 1 +
        a * (next - previous) ^ 2 * tau * (1 - tau) at hrep
      rw [ha] at hrep
      simp only [zero_mul, add_zero] at hrep
      have h0 := abs_le.mp (le_max_left |residual 0| |residual 1|)
      have h1 := abs_le.mp (le_max_right |residual 0| |residual 1|)
      apply abs_le.mpr
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr htau1) (show 0 ≤ residual 0 + max |residual 0| |residual 1| by linarith [h0.1]),
          mul_nonneg htau0 (show 0 ≤ residual 1 + max |residual 0| |residual 1| by linarith [h1.1])]
      · nlinarith [mul_nonneg (sub_nonneg.mpr htau1) (show 0 ≤ max |residual 0| |residual 1| - residual 0 by linarith [h0.2]),
          mul_nonneg htau0 (show 0 ≤ max |residual 0| |residual 1| - residual 1 by linarith [h1.2])]
    · have hn' : next = previous := by linarith
      have hinterp : (1 - tau) * previous + tau * previous = previous := by ring
      simp [hn', residual, quadraticStageDefect, stageInterpolant, hinterp]
  · by_cases hcritical : 0 ≤ critical ∧ critical ≤ 1
    · have hbound : quadraticStageDefectBound a b c previous next step =
          max (max |residual 0| |residual 1|) |residual critical| := by
        simp [quadraticStageDefectBound, residual, critical, hcritical]
      rw [hbound]
      let bound := max (max |residual 0| |residual 1|) |residual critical|
      have h0 : |residual 0| ≤ bound := le_trans (le_max_left _ _) (le_max_left _ _)
      have h1 : |residual 1| ≤ bound := le_trans (le_max_right _ _) (le_max_left _ _)
      have hc : |residual critical| ≤ bound := le_max_right _ _
      have h0' := abs_le.mp h0
      have h1' := abs_le.mp h1
      have hc' := abs_le.mp hc
      have hchord := quadratic_stage_defect_chord a b c previous next step tau
      have hvertex := quadratic_stage_defect_vertex a b c previous next step tau hden
      change residual tau = residual critical - a * (next - previous) ^ 2 * (tau - critical) ^ 2 at hvertex
      change residual tau = (1 - tau) * residual 0 + tau * residual 1 +
        a * (next - previous) ^ 2 * tau * (1 - tau) at hchord
      apply abs_le.mpr
      by_cases ha : 0 ≤ a * (next - previous) ^ 2
      · constructor
        · nlinarith [mul_nonneg (sub_nonneg.mpr htau1) (show 0 ≤ residual 0 + bound by linarith [h0'.1]),
            mul_nonneg htau0 (show 0 ≤ residual 1 + bound by linarith [h1'.1]),
            mul_nonneg ha (mul_nonneg htau0 (sub_nonneg.mpr htau1))]
        · nlinarith [sq_nonneg (tau - critical)]
      · have ha' : a * (next - previous) ^ 2 ≤ 0 := le_of_not_ge ha
        constructor
        · nlinarith [sq_nonneg (tau - critical)]
        · nlinarith [mul_nonneg (sub_nonneg.mpr htau1) (show 0 ≤ bound - residual 0 by linarith [h0'.2]),
            mul_nonneg htau0 (show 0 ≤ bound - residual 1 by linarith [h1'.2]),
            mul_nonneg (neg_nonneg.mpr ha') (mul_nonneg htau0 (sub_nonneg.mpr htau1))]
    · have hbound : quadraticStageDefectBound a b c previous next step =
          max |residual 0| |residual 1| := by
        simp [quadraticStageDefectBound, residual, critical, hcritical, abs_nonneg]
      rw [hbound]
      let bound := max |residual 0| |residual 1|
      have h0' := abs_le.mp (le_max_left |residual 0| |residual 1|)
      have h1' := abs_le.mp (le_max_right |residual 0| |residual 1|)
      have hvertex := quadratic_stage_defect_vertex a b c previous next step tau hden
      have hvertex0 := quadratic_stage_defect_vertex a b c previous next step 0 hden
      have hvertex1 := quadratic_stage_defect_vertex a b c previous next step 1 hden
      change residual tau = residual critical - a * (next - previous) ^ 2 * (tau - critical) ^ 2 at hvertex
      change residual 0 = residual critical - a * (next - previous) ^ 2 * (0 - critical) ^ 2 at hvertex0
      change residual 1 = residual critical - a * (next - previous) ^ 2 * (1 - critical) ^ 2 at hvertex1
      have houtside : critical < 0 ∨ 1 < critical := by
        rcases not_and_or.mp hcritical with h | h
        · exact Or.inl (lt_of_not_ge h)
        · exact Or.inr (lt_of_not_ge h)
      apply abs_le.mpr
      have hdifference0 : residual tau - residual 0 =
          a * (next - previous) ^ 2 * tau * (2 * critical - tau) := by
        nlinarith [hvertex, hvertex0]
      have hdifference1 : residual 1 - residual tau =
          a * (next - previous) ^ 2 * (1 - tau) * (2 * critical - 1 - tau) := by
        nlinarith [hvertex, hvertex1]
      rcases houtside with hc | hc <;> by_cases ha : 0 ≤ a * (next - previous) ^ 2
      · have hp0 : tau * (2 * critical - tau) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos htau0 (by linarith)
        have hp1 : (1 - tau) * (2 * critical - 1 - tau) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htau1) (by linarith)
        constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hp0,
          mul_nonpos_of_nonneg_of_nonpos ha hp1]
      · have ha' : a * (next - previous) ^ 2 ≤ 0 := le_of_not_ge ha
        have hp0 : tau * (2 * critical - tau) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos htau0 (by linarith)
        have hp1 : (1 - tau) * (2 * critical - 1 - tau) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htau1) (by linarith)
        constructor <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos ha' hp0,
          mul_nonneg_of_nonpos_of_nonpos ha' hp1]
      · have hp0 : 0 ≤ tau * (2 * critical - tau) := mul_nonneg htau0 (by linarith)
        have hp1 : 0 ≤ (1 - tau) * (2 * critical - 1 - tau) :=
          mul_nonneg (sub_nonneg.mpr htau1) (by linarith)
        constructor <;> nlinarith [mul_nonneg ha hp0, mul_nonneg ha hp1]
      · have ha' : a * (next - previous) ^ 2 ≤ 0 := le_of_not_ge ha
        have hp0 : 0 ≤ tau * (2 * critical - tau) := mul_nonneg htau0 (by linarith)
        have hp1 : 0 ≤ (1 - tau) * (2 * critical - 1 - tau) :=
          mul_nonneg (sub_nonneg.mpr htau1) (by linarith)
        constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr ha') hp0,
          mul_nonneg (neg_nonneg.mpr ha') hp1]

/-- General correspondence between the host's two half-stage defects and every
normalized continuous-time residual on both linear segments. -/
theorem quadratic_midpoint_defect_le
    (a b c previous midpoint next step tau : ℝ) (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1) :
    |quadraticStageDefect a b c previous midpoint (step / 2) tau| ≤
      quadraticMidpointDefect a b c previous midpoint next step ∧
    |quadraticStageDefect a b c midpoint next (step / 2) tau| ≤
      quadraticMidpointDefect a b c previous midpoint next step := by
  constructor
  · exact (quadratic_stage_defect_le a b c previous midpoint (step / 2) tau htau0 htau1).trans
      (le_max_left _ _)
  · exact (quadratic_stage_defect_le a b c midpoint next (step / 2) tau htau0 htau1).trans
      (le_max_right _ _)

/-- Componentwise residual of the actual internal explicit-midpoint RK2 stage.
The field may couple every component; no diagonal or scalar restriction is used. -/
noncomputable def vectorQuadraticMidpointResidual {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (previous midpoint : Fin n → ℝ) (step : ℝ) :
    Fin n → ℝ := fun i =>
  midpoint i - (previous i + (step / 2) * f previous i)

/-- Componentwise residual of the actual next explicit-midpoint RK2 state. -/
noncomputable def vectorQuadraticNextResidual {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (previous midpoint next : Fin n → ℝ) (step : ℝ) :
    Fin n → ℝ := fun i =>
  next i - (previous i + step * f midpoint i)

/-- Continuous derivative-minus-vector-field residual on a linear vector stage.
Every component of the interpolant is retained, including mixed field terms. -/
noncomputable def vectorQuadraticStageDefect {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (previous next : Fin n → ℝ)
    (step tau : ℝ) (i : Fin n) : ℝ :=
  (next i - previous i) / step - f (fun j => stageInterpolant (previous j) (next j) tau) i

/-- Zero componentwise residuals are exactly the two vector RK2 equations. -/
theorem vector_quadratic_midpoint_residuals_eq_zero_iff {n : ℕ}
    (f : (Fin n → ℝ) → Fin n → ℝ) (previous midpoint next : Fin n → ℝ) (step : ℝ) :
    vectorQuadraticMidpointResidual f previous midpoint step = 0 ∧
      vectorQuadraticNextResidual f previous midpoint next step = 0 ↔
    midpoint = (fun i => previous i + (step / 2) * f previous i) ∧
      next = (fun i => previous i + step * f midpoint i) := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h.1 i
      simp only [vectorQuadraticMidpointResidual, Pi.zero_apply] at hi
      linarith
    · funext i
      have hi := congrFun h.2 i
      simp only [vectorQuadraticNextResidual, Pi.zero_apply] at hi
      linarith
  · intro h
    constructor
    · funext i
      have hi := congrFun h.1 i
      simp only [vectorQuadraticMidpointResidual, Pi.zero_apply]
      linarith
    · funext i
      have hi := congrFun h.2 i
      simp only [vectorQuadraticNextResidual, Pi.zero_apply]
      linarith

/-- The mixed quadratic predator-prey field used by the host regression. -/
noncomputable def lotkaVolterraField (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => x 0 * (1 - x 1)
  | 1 => x 1 * (x 0 - 1)

/-- The retained coupled stage has zero residuals in both components. -/
theorem vector_quadratic_lotka_volterra_candidate_residuals :
    vectorQuadraticMidpointResidual lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 10) = 0 ∧
    vectorQuadraticNextResidual lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000]
      (1 / 10) = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [vectorQuadraticMidpointResidual, vectorQuadraticNextResidual,
      lotkaVolterraField]

/-- Changing only the second next component invalidates the actual vector stage. -/
theorem vector_quadratic_lotka_volterra_changed_next_rejected :
    vectorQuadraticNextResidual lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] ![33681 / 64000, 1 / 2]
      (1 / 10) ≠ 0 := by
  intro h
  have hi := congrFun h 1
  norm_num [vectorQuadraticNextResidual, lotkaVolterraField] at hi

#print axioms vector_quadratic_midpoint_residuals_eq_zero_iff
#print axioms vector_quadratic_lotka_volterra_candidate_residuals
#print axioms vector_quadratic_lotka_volterra_changed_next_rejected

#print axioms quadratic_stage_defect_le

end SciCert.Nonlinear
