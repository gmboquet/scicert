import SciCert.UQ.DissipativeTrendWindow
import SciCert.UQ.DissipativeWindowProjection

/-! Average net accumulation of the registered physical state. The original
equation identifies the net rate with the change in state over the window.
Both physical endpoint transients are bounded on the same trajectory. -/
namespace SciCert.UQ.DissipativeWindowRate

open MeasureTheory SciCert.Statistics
open scoped BigOperators Interval
open ContinuousForwardOriginals (Form)
open AffineFeasibility (Fits)
open CoupledHistoryOriginals (World)
open CoupledHistoryForcingTrend (zeroForm zeroForm_value)
open CoupledHistoryFlow
open DissipativeWindowOriginals (Window coordinate)

def steadyReference (n : Nat) : Form := addScaled n zeroForm 0 zeroForm

def trendReference (velocities : List Form) (index : Nat) : Form := velocities[index]?.getD zeroForm

private def factor (δ t : ℚ) : ℚ := 1 / (1+δ*t)

def transient (δ radius scale start : ℚ) (win : Window) : ℚ :=
  scale*radius*(factor δ (win.lower-start) + factor δ (win.upper-start)) / (win.upper-win.lower)

noncomputable def actualRate {n} (w : World n) (win : Window)
    (Y : ℝ → Fin w.states.length → ℝ) : ℝ :=
  (Y ((win.upper-w.start : ℚ) : ℝ) w.targetProbe.state -
    Y ((win.lower-w.start : ℚ) : ℝ) w.targetProbe.state) / ((win.upper-win.lower : ℚ) : ℝ)

def Balance {n} (source : Option (World n)) (win : Window) : Prop :=
  ∀ w, source = some w → ∀ z Y, w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y →
    (∫ t in ((win.lower-w.start : ℚ) : ℝ)..((win.upper-w.start : ℚ) : ℝ),
      w.law.physicalRhs z Y w.targetProbe.state t) / ((win.upper-win.lower : ℚ) : ℝ) =
      actualRate w win Y

/-- This quantity comprises every original contribution to the state balance. -/
theorem mean_original_rhs {n} (w : World n) (win : Window) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y)
    (lo : w.start ≤ win.lower) (lt : win.lower < win.upper) (hi : win.upper ≤ w.finish) :
    (∫ t in ((win.lower-w.start : ℚ) : ℝ)..((win.upper-w.start : ℚ) : ℝ),
      w.law.physicalRhs z Y w.targetProbe.state t) / ((win.upper-win.lower : ℚ) : ℝ) =
      actualRate w win Y := by
  let T := ((w.finish-w.start : ℚ) : ℝ)
  let u := ((win.lower-w.start : ℚ) : ℝ)
  let v := ((win.upper-w.start : ℚ) : ℝ)
  let i := w.targetProbe.state
  have hu : 0 ≤ u := by exact_mod_cast sub_nonneg.mpr lo
  have huv : u ≤ v := by exact_mod_cast sub_le_sub_right lt.le w.start
  have hv : v ≤ T := by exact_mod_cast sub_le_sub_right hi w.start
  have cont : ContinuousOn (w.law.physicalRhs z Y i) (Set.Icc 0 T) := by
    unfold Law.physicalRhs
    exact (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (sol.continuous j)).add continuousOn_const
  have both := intervalIntegral.integral_add_adjacent_intervals
    ((cont.mono (Set.Icc_subset_Icc_right (huv.trans hv))).intervalIntegrable_of_Icc hu)
    ((cont.mono (Set.Icc_subset_Icc hu hv)).intervalIntegrable_of_Icc huv)
  have first := sol.equation i u ⟨hu,huv.trans hv⟩
  have last := sol.equation i v ⟨hu.trans huv,hv⟩
  unfold actualRate
  apply congrArg (fun q : ℝ => q / ((win.upper-win.lower : ℚ) : ℝ))
  linarith only [both,first,last]

private theorem damped_endpoint {n d} (l : Law n d) (z : Fin n → ℝ)
    (X : ℝ → Fin d → ℝ) (E : Fin d → ℝ) (T : ℝ) (R t : ℚ) (i : Fin d)
    (sol : l.Equation T z X) (positive : 0 < l.margin) (radius : 0 ≤ R)
    (steady : ∀ j, (∑ k, (l.matrix j k : ℝ) * E k) + (l.forcing j).value z = 0)
    (initial : ∀ j, |(l.initial j).value z - E j| ≤ (l.scale j : ℝ)*(R : ℝ))
    (time : (t : ℝ) ∈ Set.Icc 0 T) :
    |X t i - E i| ≤ ((l.scale i * R * factor l.margin t : ℚ) : ℝ) := by
  have found := DissipativeWindowMean.decay l z X E T (R : ℝ) sol positive
    (by exact_mod_cast radius) steady initial i (t : ℝ) time
  let x := (l.margin : ℝ)*(t : ℝ)
  have nonnegative : 0 ≤ x := mul_nonneg (by exact_mod_cast positive.le) time.1
  have denominator : 0 < 1+x := by linarith
  have reciprocal : Real.exp (-x) ≤ 1/(1+x) := by
    simpa only [Real.exp_neg,one_div] using
      one_div_le_one_div_of_le denominator (by linarith only [Real.add_one_le_exp x])
  have scale : 0 ≤ (l.scale i : ℝ)*(R : ℝ) :=
    mul_nonneg (by exact_mod_cast (l.scale_pos i).le) (by exact_mod_cast radius)
  simpa only [factor,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_one,x] using
    found.trans (mul_le_mul_of_nonneg_left reciprocal scale)

private theorem rate_difference (δ R s start : ℚ) (win : Window) (lt : win.lower < win.upper)
    {net reference low high : ℝ}
    (difference : net - ((win.upper-win.lower : ℚ) : ℝ)*reference = high-low)
    (first : |low| ≤ ((s*R*factor δ (win.lower-start) : ℚ) : ℝ))
    (last : |high| ≤ ((s*R*factor δ (win.upper-start) : ℚ) : ℝ)) :
    |net / ((win.upper-win.lower : ℚ) : ℝ) - reference| ≤ (transient δ R s start win : ℝ) := by
  let L := ((win.upper-win.lower : ℚ) : ℝ)
  have width : 0 < L := by exact_mod_cast sub_pos.mpr lt
  have center : net/L-reference = (net-L*reference)/L := by field_simp [width.ne'] <;> ring
  change |net/L-reference| ≤ _
  rw [center,difference,abs_div,abs_of_pos width]
  have sum := (abs_sub high low).trans (add_le_add last first)
  simp only [transient,Rat.cast_div,Rat.cast_mul,Rat.cast_add]
  apply div_le_div_of_nonneg_right _ width.le
  exact sum.trans_eq (by push_cast; ring)

theorem steady_bound {n} (w : World n) (win : Window) (forms : List Form)
    (ok : DissipativeWindowOriginals.admitted w win forms = true)
    (z : Fin n → ℝ) (hz : Fits n w.prior z) (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    |actualRate w win Y - (steadyReference n).value z| ≤
      (transient w.law.margin (DissipativeWindowOriginals.initialRadius w forms)
        (w.law.scale w.targetProbe.state) w.start win : ℝ) := by
  unfold DissipativeWindowOriginals.admitted at ok
  obtain ⟨_,_,_,lo,lt,hi,margin,_,_,balance⟩ := of_decide_eq_true ok
  let E := fun i : Fin w.states.length => (coordinate forms i).value z
  have times (t : ℚ) (a : w.start ≤ t) (b : t ≤ w.finish) :
      ((t-w.start : ℚ) : ℝ) ∈ Set.Icc 0 (((w.finish-w.start : ℚ) : ℝ)) :=
    ⟨by exact_mod_cast sub_nonneg.mpr a, by exact_mod_cast sub_le_sub_right b w.start⟩
  have atTime (t : ℚ) (a : w.start ≤ t) (b : t ≤ w.finish) :=
    damped_endpoint w.law z Y E _ (DissipativeWindowOriginals.initialRadius w forms)
      (t-w.start) w.targetProbe.state sol margin (max_nonneg _)
      (DissipativeWindowOriginals.equilibrium_identity w forms balance z)
      (DissipativeWindowOriginals.initial_distance w forms z hz) (times t a b)
  unfold actualRate
  refine rate_difference _ _ _ _ _ lt ?_
    (atTime win.lower lo (lt.le.trans hi)) (atTime win.upper (lo.trans lt.le) hi)
  simp only [steadyReference,addScaled_value,zeroForm_value,mul_zero,add_zero,sub_zero]
  ring

theorem trend_bound {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat)
    (ok : DissipativeTrendWindow.admitted w win starts velocities index = true)
    (z : Fin n → ℝ) (hz : Fits n w.prior z) (Y : ℝ → Fin w.states.length → ℝ)
    (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    |actualRate w win Y - (trendReference velocities index).value z| ≤
      (transient (DissipativeTrendWindow.residual w starts).margin (DissipativeTrendWindow.radius w starts)
        (w.law.scale w.targetProbe.state) w.start win : ℝ) := by
  unfold DissipativeTrendWindow.admitted at ok
  split at ok
  · rename_i mode
    obtain ⟨_,lo,lt,hi,positive,_,_,_,balanced,j,rfl,target,scale⟩ := of_decide_eq_true ok
    let q := w.trendLift mode
    let l := DissipativeTrendWindow.residual w starts
    let T := ((w.finish-w.start : ℚ) : ℝ)
    have times (t : ℚ) (a : w.start ≤ t) (b : t ≤ w.finish) :
        ((t-w.start : ℚ) : ℝ) ∈ Set.Icc 0 T :=
      ⟨by exact_mod_cast sub_nonneg.mpr a, by exact_mod_cast sub_le_sub_right b w.start⟩
    have admissible := times win.upper (lo.trans lt.le) hi
    have X := ((q.equation_iff T z Y (admissible.1.trans admissible.2)).mp sol).1
    let D := fun t i => q.project Y t i - DissipativeTrendWindow.part z starts velocities t i
    have hom := DissipativeTrendWindow.residual_equation w starts velocities balanced z T (q.project Y) X
    have atTime (t : ℚ) (a : w.start ≤ t) (b : t ≤ w.finish) :
        |D ((t-w.start : ℚ) : ℝ) j| ≤
          ((w.law.scale w.targetProbe.state * DissipativeTrendWindow.radius w starts * factor l.margin (t-w.start) : ℚ) : ℝ) := by
      have bound := damped_endpoint l z D (fun _ => 0) T (DissipativeTrendWindow.radius w starts) (t-w.start) j
        hom positive (max_nonneg _) (fun _ => by simp [l,DissipativeTrendWindow.residual])
        (fun i => by simpa using DissipativeTrendWindow.initial_bound w starts z hz i) (times t a b)
      simpa only [sub_zero,show l.scale j = w.law.scale w.targetProbe.state from scale] using bound
    unfold actualRate
    refine rate_difference _ _ _ _ _ lt ?_
      (atTime win.lower lo (lt.le.trans hi)) (atTime win.upper (lo.trans lt.le) hi)
    simp only [D,DissipativeTrendWindow.part,trendReference,coordinate,
      CoupledHistoryForcingTrend.Lift.project,q,target,Rat.cast_sub]
    ring
  · simp at ok

abbrev possible {n} (source : Option (World n)) (win : Window) (fit : Bool) (v : ℝ) : Prop :=
  DissipativeWindowProjection.possibleObservable source fit (fun w _ Y => actualRate w win Y) v

#print axioms mean_original_rhs
#print axioms steady_bound
#print axioms trend_bound
end SciCert.UQ.DissipativeWindowRate
