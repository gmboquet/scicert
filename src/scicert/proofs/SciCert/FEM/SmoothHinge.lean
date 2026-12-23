import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! A C¹ approximation to the positive-part function. Its derivative stays
between zero and one, and the approximation retains the exact zero set on
the negative half-line. -/
namespace SciCert.FEM.SmoothHinge

open Filter MeasureTheory Set
open scoped ContDiff Topology Interval

noncomputable section

def slope (width x : ℝ) : ℝ := max 0 (min 1 (x/width))

theorem slope_continuous (width : ℝ) : Continuous (slope width) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const width))

theorem slope_range (width x : ℝ) : 0 ≤ slope width x ∧ slope width x ≤ 1 := by
  unfold slope
  exact ⟨le_max_left _ _,max_le_iff.mpr ⟨zero_le_one,min_le_left _ _⟩⟩

theorem slope_zero {width x : ℝ} (positive : 0 < width) (nonpositive : x ≤ 0) :
    slope width x = 0 := by
  unfold slope
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg nonpositive positive.le))

theorem slope_one {width x : ℝ} (positive : 0 < width) (large : width ≤ x) :
    slope width x = 1 := by
  have quotient : 1 ≤ x/width := (le_div_iff₀ positive).mpr (by simpa using large)
  simp [slope,min_eq_left quotient]

def ramp (width x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, slope width t

theorem ramp_derivative (width x : ℝ) : HasDerivAt (ramp width) (slope width x) x :=
  let continuous := slope_continuous width
  intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
    continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt

theorem ramp_smooth (width : ℝ) : ContDiff ℝ 1 (ramp width) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (ramp_derivative width x).differentiableAt,?_⟩
  have derivative : deriv (ramp width) = slope width :=
    funext (fun x => (ramp_derivative width x).deriv)
  rw [derivative]
  exact slope_continuous width

theorem ramp_zero {width x : ℝ} (positive : 0 < width) (nonpositive : x ≤ 0) :
    ramp width x = 0 := by
  unfold ramp
  calc
    _ = ∫ t in (0:ℝ)..x, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge nonpositive]
      intro t member
      exact slope_zero positive member.2
    _ = 0 := by simp

theorem ramp_range {width : ℝ} (positive : 0 < width) (x : ℝ) :
    0 ≤ ramp width x ∧ ramp width x ≤ max 0 x ∧ max 0 x - width ≤ ramp width x := by
  by_cases nonpositive : x ≤ 0
  · rw [ramp_zero positive nonpositive, max_eq_left nonpositive]
    exact ⟨le_rfl,le_rfl,by linarith⟩
  have nonnegative := (lt_of_not_ge nonpositive).le
  have continuous := slope_continuous width
  have lower : 0 ≤ ramp width x :=
    intervalIntegral.integral_nonneg_of_forall nonnegative (fun t => (slope_range width t).1)
  have upper := intervalIntegral.integral_mono_on (μ := volume) nonnegative (continuous.intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => (slope_range width t).2)
  refine ⟨lower,?_ ,?_⟩
  · simpa [ramp,max_eq_right nonnegative,intervalIntegral.integral_const,smul_eq_mul] using upper
  rw [max_eq_right nonnegative]
  by_cases small : x ≤ width
  · linarith
  have ordered : width ≤ x := (lt_of_not_ge small).le
  have remaining : (∫ t in width..x, slope width t) = x-width := by
    calc
      _ = ∫ t in width..x, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ordered]
        intro t member
        exact slope_one positive member.1
      _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
  have additive := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous.intervalIntegrable 0 width) (continuous.intervalIntegrable width x)
  rw [remaining] at additive
  change ramp width width + (x-width) = ramp width x at additive
  have nonnegativeInitial : 0 ≤ ramp width width :=
    intervalIntegral.integral_nonneg_of_forall positive.le (fun t => (slope_range width t).1)
  linarith

private def width (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem width_positive (n : ℕ) : 0 < width n := by
  unfold width
  positivity

private theorem width_limit : Tendsto width atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def approximant (n : ℕ) : ℝ → ℝ := ramp (width n)
def approximantSlope (n : ℕ) : ℝ → ℝ := slope (width n)
def positiveSlope (x : ℝ) : ℝ := if 0 < x then 1 else 0

theorem approximant_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (approximant n) (approximantSlope n x) x := ramp_derivative _ _

theorem approximant_smooth (n : ℕ) : ContDiff ℝ 1 (approximant n) := ramp_smooth _

theorem approximant_range (n : ℕ) (x : ℝ) :
    0 ≤ approximant n x ∧ approximant n x ≤ max 0 x :=
  let bound := ramp_range (width_positive n) x
  ⟨bound.1,bound.2.1⟩

theorem approximant_zero (n : ℕ) {x : ℝ} (nonpositive : x ≤ 0) : approximant n x = 0 :=
  ramp_zero (width_positive n) nonpositive

theorem approximant_slope_range (n : ℕ) (x : ℝ) :
    0 ≤ approximantSlope n x ∧ approximantSlope n x ≤ 1 := slope_range _ _

theorem approximant_limit (x : ℝ) : Tendsto (fun n => approximant n x) atTop (𝓝 (max 0 x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε εPositive
  obtain ⟨N,through⟩ := Metric.tendsto_atTop.mp width_limit ε εPositive
  refine ⟨N,fun n hn => ?_⟩
  have widthLt : width n < ε := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (width_positive n).le] using through n hn
  have bound := (ramp_range (width_positive n) x).2
  change dist (ramp (width n) x) (max 0 x) < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr bound.1)]
  linarith [bound.2]

theorem approximant_slope_limit (x : ℝ) :
    Tendsto (fun n => approximantSlope n x) atTop (𝓝 (positiveSlope x)) := by
  by_cases positive : 0 < x
  · rw [positiveSlope,if_pos positive]
    have eventuallySmall := (tendsto_order.mp width_limit).2 x positive
    apply tendsto_const_nhds.congr'
    filter_upwards [eventuallySmall] with n small
    exact (slope_one (width_positive n) small.le).symm
  · rw [positiveSlope,if_neg positive]
    exact tendsto_const_nhds.congr (fun n => (slope_zero (width_positive n) (le_of_not_gt positive)).symm)

end
end SciCert.FEM.SmoothHinge
