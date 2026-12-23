import SciCert.UQ.CoupledHistoryOriginals

/-! A finite-horizon mean of any state coordinate. On each Euler segment the
integral of its affine interpolant is exactly the step length times its
midpoint. The endpoint error encloses every partial time in that step. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open Set MeasureTheory SciCert.Statistics
open ContinuousForwardOriginals (Form)
open CoupledHistoryFlow
open scoped BigOperators

private structure AverageStage (d : Nat) where
  node : Vector Form d
  error : ℚ
  midpointSum : Form
  errorSum : ℚ

private def averageStep {n d} (l : Law n d) (box : Box n) (h : ℚ) (i : Fin d)
    (s : AverageStage d) : AverageStage d :=
  let state := fun j : Fin d => s.node[j.val]
  let slopes := Vector.ofFn (l.rhs state)
  let slope := fun j : Fin d => slopes[j.val]
  let defect := maximum (List.ofFn fun j : Fin d => formBound box (linear n (l.matrix j) slope) / l.scale j)
  let e := l.advanceError s.error defect h
  ⟨Vector.ofFn (fun j => addScaled n (state j) h (slope j)),e,
    addScaled n s.midpointSum 1 (addScaled n (state i) (h/2) (slope i)),s.errorSum + e⟩

private def averageScan {n d} (l : Law n d) (box : Box n) (h : ℚ) (i : Fin d) : Nat → AverageStage d
  | 0 => ⟨Vector.ofFn l.initial,0,constant 0,0⟩
  | k+1 => averageStep l box h i (averageScan l box h i k)

/-- One pass accumulates the nominal midpoint forms and full-step error bounds
on the declared solver mesh. The scale converts the error to this state's units. -/
def World.meanCoordinate {n} (w : World n) (i : Fin w.states.length) : Form × ℚ :=
  let s := averageScan w.law w.box w.h i w.steps
  (addScaled n (constant 0) (w.steps : ℚ)⁻¹ s.midpointSum, w.law.scale i * s.errorSum / w.steps)

private def midpointSum {n d} (l : Law n d) (h : ℚ) (i : Fin d) : Nat → Form
  | 0 => constant 0
  | k+1 => addScaled n (midpointSum l h i k) 1 (l.candidate h k (h/2) i)

private theorem scan_eq {n d} (l : Law n d) (box : Box n) (h : ℚ) (i : Fin d) (k : Nat) :
    averageScan l box h i k = ⟨l.nodeVector h k,l.errors box h k,midpointSum l h i k,
      ∑ j ∈ Finset.range k, l.errors box h (j+1)⟩ := by
  induction k with
  | zero => simp [averageScan,Law.nodeVector,Law.errors,midpointSum]
  | succ k ih =>
    simp [averageScan,ih,averageStep,Law.nodeVector,Law.errors,Law.defect,Law.nodes,
      Law.derivative,Law.candidate,midpointSum,Finset.sum_range_succ]

private theorem midpointSum_value {n d} (l : Law n d) (h : ℚ) (i : Fin d) (k : Nat) (z : Fin n → ℝ) :
    (midpointSum l h i k).value z = ∑ j ∈ Finset.range k, (l.candidate h j (h/2) i).value z := by
  induction k with
  | zero => simp [midpointSum,CoupledHistoryFlow.constant_value]
  | succ k ih => simp only [midpointSum,addScaled_value,ih,Rat.cast_one,one_mul,Finset.sum_range_succ]

private theorem scalar_step (f : ℝ → ℝ) (h y d e : ℝ) (hh : 0 ≤ h)
    (cont : ContinuousOn f (Icc 0 h))
    (point : ∀ u ∈ Icc 0 h, |f u - (y+u*d)| ≤ e) :
    |(∫ u in (0:ℝ)..h, f u) - h*(y+h/2*d)| ≤ h*e := by
  have line : Continuous (fun u : ℝ => y + u*d) := continuous_const.add (continuous_id.mul continuous_const)
  have exactIntegral : (∫ u in (0:ℝ)..h, y+u*d) = h*(y+h/2*d) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (by apply Continuous.intervalIntegrable; exact continuous_id.mul continuous_const),
      intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    ring
  have bounded : ‖∫ u in (0:ℝ)..h, f u-(y+u*d)‖ ≤ e*|h-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [uIoc_of_le hh] at hu
    simpa only [Real.norm_eq_abs] using point u ⟨hu.1.le,hu.2⟩
  rw [intervalIntegral.integral_sub (cont.intervalIntegrable_of_Icc hh) (line.intervalIntegrable 0 h),
    exactIntegral,Real.norm_eq_abs,sub_zero,abs_of_nonneg hh,mul_comm e h] at bounded
  exact bounded

/-- The continuous physical mean shares the same nuisance assignment and
registered trajectory throughout the integration, under either solver error control. -/
theorem World.mean_coordinate_bound {n} (w : World n) (i : Fin w.states.length)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z) (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Physical w.h w.steps z Y) :
    |(∫ t in (0:ℝ)..((w.steps:ℝ)*(w.h:ℝ)), Y t i) / ((w.steps:ℝ)*(w.h:ℝ)) -
      (w.meanCoordinate i).1.value z| ≤ ((w.meanCoordinate i).2 : ℝ) := by
  let H : ℝ := w.h
  let N : ℝ := w.steps
  let scale : ℝ := w.law.scale i
  let node := fun k : Nat => (k:ℝ)*H
  let mid := fun k => (w.law.candidate w.h k (w.h/2) i).value z
  let err := fun k => (w.law.errors w.box w.h (k+1) : ℝ)
  let integral := fun k : Nat => ∫ t in node k..node (k+1), Y t i
  have hp : 0 < H := by
    dsimp only [H]
    exact_mod_cast w.positiveStep
  have np : 0 < N := Nat.cast_pos.mpr w.targetProbe.horizon
  have tail (k : Nat) : node (k+1) = node k + H := by simp [node,add_mul]
  have stepBounds (k : Nat) (hk : k < w.steps) :
      0 ≤ node k ∧ node k ≤ node (k+1) ∧ node (k+1) ≤ N*H :=
    ⟨mul_nonneg (Nat.cast_nonneg _) hp.le,by rw [tail]; exact le_add_of_nonneg_right hp.le,
      mul_le_mul_of_nonneg_right (by
        dsimp only [N]
        exact_mod_cast (show k+1 ≤ w.steps from hk) : ((k+1 : Nat) : ℝ) ≤ N) hp.le⟩
  have localBound (k : Nat) (hk : k < w.steps) : |integral k - H*mid k| ≤ H*scale*err k := by
    obtain ⟨lo,_,hi⟩ := stepBounds k hk
    let f := fun u => Y (node k+u) i
    have moves : MapsTo (fun u => node k+u) (Icc 0 H) (Icc 0 (N*H)) := by
      intro u hu
      exact ⟨add_nonneg lo hu.1,(add_le_add_left hu.2 _).trans (by rw [← tail k]; exact hi)⟩
    have cont : ContinuousOn f (Icc 0 H) :=
      (sol.continuous i).comp (continuous_const.add continuous_id).continuousOn moves
    have bound := scalar_step f H ((w.law.nodes w.h k i).value z) ((w.law.derivative w.h k i).value z)
      (scale * err k) hp.le cont (fun u hu =>
        w.law.partial_bound w.box w.h w.h w.steps k w.positiveStep.le le_rfl w.targetProbe.stable hk
          z (w.in_box z hz) Y sol i u hu)
    have measured : (∫ u in (0:ℝ)..H, f u) = integral k := by
      change (∫ u in (0:ℝ)..H, (fun t => Y t i) (node k+u)) = _
      rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => Y t i) (node k),add_zero]
      simp only [integral,tail]
    rw [measured] at bound
    simpa only [mid,Law.candidate,addScaled_value,Rat.cast_div,Rat.cast_ofNat,mul_assoc] using bound
  have joined : (∑ k ∈ Finset.range w.steps, integral k) = ∫ t in (0:ℝ)..(N*H), Y t i := by
    have integrable (k : Nat) (hk : k < w.steps) : IntervalIntegrable (fun t => Y t i) volume (node k) (node (k+1)) := by
      obtain ⟨lo,ordered,hi⟩ := stepBounds k hk
      exact ((sol.continuous i).mono (Icc_subset_Icc lo hi)).intervalIntegrable_of_Icc ordered
    simpa only [node,N,Nat.cast_zero,zero_mul] using intervalIntegral.sum_integral_adjacent_intervals integrable
  let mids := ∑ k ∈ Finset.range w.steps, mid k
  let errors := ∑ k ∈ Finset.range w.steps, err k
  have full : |(∫ t in (0:ℝ)..(N*H), Y t i) - H*mids| ≤ H*scale*errors := by
    rw [← joined]
    change |(∑ k ∈ Finset.range w.steps, integral k) - H*(∑ k ∈ Finset.range w.steps, mid k)| ≤
      H*scale*(∑ k ∈ Finset.range w.steps, err k)
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun k hk => localBound k (Finset.mem_range.mp hk)))
  have center : (w.meanCoordinate i).1.value z = mids / N := by
    simp only [World.meanCoordinate,scan_eq,addScaled_value,CoupledHistoryFlow.constant_value,midpointSum_value,
      Rat.cast_inv,Rat.cast_natCast,Rat.cast_zero,zero_add]
    change N⁻¹ * mids = mids / N
    ring
  have radius : ((w.meanCoordinate i).2 : ℝ) = scale*errors/N := by
    simp only [World.meanCoordinate,scan_eq,Rat.cast_div,Rat.cast_mul,Rat.cast_sum,Rat.cast_natCast] <;> rfl
  rw [center,radius]
  change |(∫ t in (0:ℝ)..(N*H), Y t i)/(N*H) - mids/N| ≤ scale*errors/N
  have total_pos := mul_pos np hp
  have scaleCenter : mids / N = H*mids/(N*H) := by field_simp [np.ne',hp.ne'] <;> ring
  have scaleRadius : scale*errors/N = (H*scale*errors)/(N*H) := by field_simp [np.ne',hp.ne'] <;> ring
  rw [scaleCenter,scaleRadius,← sub_div,abs_div,abs_of_pos total_pos]
  exact div_le_div_of_nonneg_right full total_pos.le

#print axioms World.mean_coordinate_bound
end SciCert.UQ.CoupledHistoryOriginals
