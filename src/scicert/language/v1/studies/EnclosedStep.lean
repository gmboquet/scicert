import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A step certificate checks the reported rational endpoints against two enclosures
of the same solution. The analytic theorem applies componentwise in local time.
It assumes the trajectory exists and the reported derivative bounds hold on
the step. Those obligations are separate from the rational arithmetic check.
-/

namespace SciCert.Dynamics.EnclosedStep

open Set

structure Box where
  lo : ℚ
  hi : ℚ

def Box.Covers (b : Box) (x : ℝ) : Prop := b.lo ≤ x ∧ x ≤ b.hi

structure Step where
  h : ℚ
  initial : Box
  startRate : Box
  rates : Box
  accelerations : Box
  result : Box

/-- The whole-step slope bound and the second-order bound may each cut off
    a different end of the reported interval. -/
def Step.exact (s : Step) : Box :=
  ⟨max (s.initial.lo + s.h * s.rates.lo)
       (s.initial.lo + s.h * s.startRate.lo + s.h * s.h / 2 * s.accelerations.lo),
   min (s.initial.hi + s.h * s.rates.hi)
       (s.initial.hi + s.h * s.startRate.hi + s.h * s.h / 2 * s.accelerations.hi)⟩

/-- Permit outward rounding at intermediate operations and at the final intersection.
    Reject empty input or output intervals and contradictory exact enclosures. -/
def Step.valid (s : Step) : Bool :=
  decide (0 < s.h ∧ s.initial.lo ≤ s.initial.hi ∧ s.startRate.lo ≤ s.startRate.hi ∧
    s.rates.lo ≤ s.rates.hi ∧ s.accelerations.lo ≤ s.accelerations.hi ∧
    s.result.lo ≤ s.exact.lo ∧ s.exact.lo ≤ s.exact.hi ∧ s.exact.hi ≤ s.result.hi)

theorem outward (s : Step) (checked : s.valid = true) (x : ℝ)
    (member : s.exact.Covers x) : s.result.Covers x := by
  obtain ⟨_, _, _, _, _, h₁, _, h₂⟩ := of_decide_eq_true checked
  exact ⟨(Rat.cast_le.mpr h₁).trans member.1, member.2.trans (Rat.cast_le.mpr h₂)⟩

/-- Cauchy's mean value theorem for y(t) − v(0)t versus t², then the ordinary
    mean value theorem for v. No third derivative or prior Taylor bound is needed. -/
theorem second_order (h : ℝ) (positive : 0 < h) (y v a : ℝ → ℝ)
    (cy : ContinuousOn y (Icc 0 h)) (cv : ContinuousOn v (Icc 0 h))
    (dy : ∀ t ∈ Ioo 0 h, HasDerivAt y (v t) t)
    (dv : ∀ t ∈ Ioo 0 h, HasDerivAt v (a t) t) :
    ∃ r ∈ Ioo 0 h, y h = y 0 + h * v 0 + h * h / 2 * a r := by
  have residual : ∀ t ∈ Ioo 0 h, HasDerivAt (fun x => y x - v 0 * x) (v t - v 0) t := by
    intro t ht
    simpa only [mul_one] using (dy t ht).sub ((hasDerivAt_id' t).const_mul (v 0))
  have square : ∀ t ∈ Ioo 0 h, HasDerivAt (fun x : ℝ => x * x) (t + t) t := by
    intro t _
    simpa only [one_mul, mul_one] using (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  obtain ⟨c, hc, cross⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun x => y x - v 0 * x) (fun x => v x - v 0) positive
    (cy.sub (continuousOn_const.mul continuousOn_id)) residual
    (fun x => x * x) (fun x => x + x) (continuousOn_id.mul continuousOn_id) square
  obtain ⟨r, hr, slope⟩ := exists_hasDerivAt_eq_slope v a hc.1
    (cv.mono (Icc_subset_Icc_right hc.2.le))
    (fun t ht => dv t (Ioo_subset_Ioo_right hc.2.le ht))
  rw [sub_zero, eq_div_iff hc.1.ne'] at slope
  refine ⟨r, Ioo_subset_Ioo_right hc.2.le hr, ?_⟩
  rw [← slope] at cross
  apply mul_left_cancel₀ hc.1.ne'
  linarith only [cross]

/-- For any component of an existing solution, checked outward bounds on a
    step enclose the true endpoint if the rate and acceleration bounds hold. -/
theorem advance (s : Step) (checked : s.valid = true) (y v a : ℝ → ℝ)
    (cy : ContinuousOn y (Icc 0 s.h)) (cv : ContinuousOn v (Icc 0 s.h))
    (dy : ∀ t ∈ Ioo 0 (s.h : ℝ), HasDerivAt y (v t) t)
    (dv : ∀ t ∈ Ioo 0 (s.h : ℝ), HasDerivAt v (a t) t)
    (initial : s.initial.Covers (y 0)) (startRate : s.startRate.Covers (v 0))
    (rates : ∀ t ∈ Ioo 0 (s.h : ℝ), s.rates.Covers (v t))
    (accelerations : ∀ t ∈ Ioo 0 (s.h : ℝ), s.accelerations.Covers (a t)) :
    s.result.Covers (y s.h) := by
  have positive : 0 < (s.h : ℝ) := by
    have h : (0 : ℚ) < s.h := (of_decide_eq_true checked).1
    exact_mod_cast h
  have weight : 0 ≤ (s.h : ℝ) * s.h / 2 := div_nonneg (mul_self_nonneg _) (by norm_num)
  obtain ⟨c, hc, slope⟩ := exists_hasDerivAt_eq_slope y v positive cy dy
  rw [sub_zero, eq_div_iff positive.ne'] at slope
  have first : y s.h = y 0 + s.h * v c := by linarith only [slope]
  obtain ⟨r, hr, second⟩ := second_order s.h positive y v a cy cv dy dv
  have bound := rates c hc
  have accel := accelerations r hr
  apply outward s checked
  simp only [Box.Covers, Step.exact, Rat.cast_max, Rat.cast_min, Rat.cast_add,
    Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, max_le_iff, le_min_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [first]
    exact add_le_add initial.1 (mul_le_mul_of_nonneg_left bound.1 positive.le)
  · rw [second]
    exact add_le_add (add_le_add initial.1 (mul_le_mul_of_nonneg_left startRate.1 positive.le))
      (mul_le_mul_of_nonneg_left accel.1 weight)
  · rw [first]
    exact add_le_add initial.2 (mul_le_mul_of_nonneg_left bound.2 positive.le)
  · rw [second]
    exact add_le_add (add_le_add initial.2 (mul_le_mul_of_nonneg_left startRate.2 positive.le))
      (mul_le_mul_of_nonneg_left accel.2 weight)

theorem member_valid (rows : List Step) (checked : rows.all Step.valid = true)
    (s : Step) (member : s ∈ rows) : s.valid = true := by
  exact List.all_eq_true.mp checked s member

end SciCert.Dynamics.EnclosedStep
