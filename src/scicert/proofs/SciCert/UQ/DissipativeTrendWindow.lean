import SciCert.UQ.DissipativeWindowOriginals

/-! Subtract an exact time-affine particular solution of the original forced
law. The physical deviation obeys the same homogeneous damped generator, so
the time-average bound applies without a mesh for the window itself. -/
namespace SciCert.UQ.DissipativeTrendWindow

open SciCert.Statistics MeasureTheory
open ContinuousForwardOriginals (Form)
open AffineFeasibility (Fits entry)
open CoupledHistoryOriginals (World trendFormat State)
open CoupledHistoryForcingTrend (Source Lift zeroForm zeroForm_value)
open CoupledHistoryFlow
open DissipativeWindowOriginals (Window Report coordinate actualMean)
open ProxyCalibration (Band)
open scoped BigOperators Interval

private def zeroCoefficients (n : Nat) (f : Form) : Prop :=
  f.base = 0 ∧ ∀ j : Fin n, entry f.coefficients j = 0

private instance (n : Nat) (f : Form) : Decidable (zeroCoefficients n f) := by
  unfold zeroCoefficients
  infer_instance

/-- Check A V + c = 0 and A E + b = V in the full shared affine coordinates. -/
def balanced {n} (w : World n) (starts velocities : List Form) : Prop :=
  ∀ i : Fin w.physicalStates.length,
    zeroCoefficients n (addScaled n (w.trendSource.trend i) 1
      (linear n (w.trendSource.matrix i) (coordinate velocities))) ∧
    zeroCoefficients n (addScaled n (addScaled n (w.trendSource.forcing i) 1
      (linear n (w.trendSource.matrix i) (coordinate starts))) (-1) (coordinate velocities i))

instance {n} (w : World n) (starts velocities : List Form) : Decidable (balanced w starts velocities) := by
  unfold balanced
  infer_instance

def residual {n} (w : World n) (starts : List Form) : Law n w.physicalStates.length where
  initial := fun i => addScaled n (w.trendSource.initial i) (-1) (coordinate starts i)
  forcing := fun _ => zeroForm
  matrix := w.trendSource.matrix
  scale := fun i => (w.physicalStates.get i).scale
  scale_pos := fun i => (w.physicalStates.get i).positive
  dissipative := true

def admitted {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat) : Bool :=
  if mode : w.originalFormat = trendFormat then
    decide (w.datum = win.datum ∧ w.start ≤ win.lower ∧ win.lower < win.upper ∧ win.upper ≤ w.finish ∧
      0 < (residual w starts).margin ∧ starts.length = w.physicalStates.length ∧
      velocities.length = w.physicalStates.length ∧
      (starts ++ velocities).all (fun f => decide (f.coefficients.length = n)) = true ∧
      balanced w starts velocities ∧
      ∃ j : Fin w.physicalStates.length, j.val = index ∧
        (w.trendLift mode).indices (.inl j) = w.targetProbe.state ∧
        (residual w starts).scale j = w.law.scale w.targetProbe.state)
  else false

def center {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat) : Form :=
  addScaled n (starts[index]?.getD zeroForm) ((win.lower+win.upper)/2-w.start)
    (velocities[index]?.getD zeroForm)

def radius {n} (w : World n) (starts : List Form) : ℚ :=
  let l := residual w starts
  maximum (List.ofFn fun i => formBound w.box (l.initial i) / l.scale i)

def spinUp {n} (w : World n) (win : Window) (starts : List Form) : ℚ :=
  1 / (1 + (residual w starts).margin * (win.lower-w.start))

def averaging {n} (w : World n) (win : Window) (starts : List Form) : ℚ :=
  min 1 (1 / ((residual w starts).margin * (win.upper-win.lower)))

def transient {n} (w : World n) (win : Window) (starts : List Form) : ℚ :=
  w.law.scale w.targetProbe.state * radius w starts * spinUp w win starts * averaging w win starts

def enclosure {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat) : Band :=
  let e := (center w win starts velocities index).range n w.box
  let r := transient w win starts
  (e.1-r,e.2+r)

def view {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat) : Report :=
  let s := w.states.get w.targetProbe.state
  ⟨w.dynamicsFormat,s.name,s.support,w.datum,"s",(w.start,w.finish),(win.lower,win.upper),
   w.originalStateNames,w.physicalStates.map State.scale,List.ofFn w.box,(residual w starts).margin,
   radius w starts,spinUp w win starts,averaging w win starts,transient w win starts,0,
   (center w win starts velocities index).range n w.box,enclosure w win starts velocities index⟩

private theorem value_zero {n} {f : Form} (h : zeroCoefficients n f) (z : Fin n → ℝ) : f.value z = 0 := by
  simp [Form.value,h.1,h.2]

private theorem reference_equations {n} (w : World n) (starts velocities : List Form)
    (check : balanced w starts velocities) (z : Fin n → ℝ) (i : Fin w.physicalStates.length) :
    (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate velocities j).value z) +
        (w.trendSource.trend i).value z = 0 ∧
      (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate starts j).value z) +
        (w.trendSource.forcing i).value z = (coordinate velocities i).value z := by
  have v := value_zero (check i).1 z
  have e := value_zero (check i).2 z
  simp only [addScaled_value,linear_value,Rat.cast_one,Rat.cast_neg,one_mul,neg_one_mul] at v e
  exact ⟨by linarith only [v],by linarith only [e]⟩

def part {n d} (z : Fin n → ℝ) (starts velocities : List Form) (t : ℝ) (i : Fin d) : ℝ :=
  (coordinate starts i).value z + t * (coordinate velocities i).value z

theorem residual_equation {n} (w : World n) (starts velocities : List Form)
    (check : balanced w starts velocities) (z : Fin n → ℝ) (T : ℝ)
    (X : ℝ → Fin w.physicalStates.length → ℝ) (sol : w.trendSource.Equation T z X) :
    (residual w starts).Equation T z (fun t i => X t i - part z starts velocities t i) := by
  let l := residual w starts
  let D := fun t i => X t i - part z starts velocities t i
  have cont (i : Fin w.physicalStates.length) : ContinuousOn (fun t => D t i) (Set.Icc 0 T) :=
    (sol.continuous i).sub (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  refine ⟨fun i => ?_,cont,?_⟩
  · simp only [D,part,zero_mul,add_zero,sol.initial,residual,addScaled_value,Rat.cast_neg,Rat.cast_one,
      neg_one_mul,sub_eq_add_neg]
  · intro i t ht
    have balances := reference_equations w starts velocities check z i
    have rhs (u : ℝ) : w.trendSource.rhs z X i u =
        l.physicalRhs z D i u + (coordinate velocities i).value z := by
      have split : (∑ j, (w.trendSource.matrix i j : ℝ) * X u j) =
          (∑ j, (w.trendSource.matrix i j : ℝ) * D u j) +
          (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate starts j).value z) +
          u * (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate velocities j).value z) := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [D,part]; ring
      have slope : (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate velocities j).value z) =
          -(w.trendSource.trend i).value z := by linarith only [balances.1]
      have intercept : (∑ j, (w.trendSource.matrix i j : ℝ) * (coordinate starts j).value z) =
          (coordinate velocities i).value z - (w.trendSource.forcing i).value z := by linarith only [balances.2]
      simp only [Source.rhs,Law.physicalRhs,l,residual,zeroForm_value,add_zero,split,slope,intercept]
      ring
    have continuous : ContinuousOn (l.physicalRhs z D i) (Set.Icc 0 t) := by
      unfold Law.physicalRhs
      apply ContinuousOn.add _ continuousOn_const
      exact continuousOn_finset_sum _ fun j _ => continuousOn_const.mul
        ((cont j).mono (Set.Icc_subset_Icc_right ht.2))
    change X t i - part z starts velocities t i =
      (l.initial i).value z + ∫ u in (0 : ℝ)..t, l.physicalRhs z D i u
    rw [sol.equation i t ht]
    simp_rw [rhs]
    rw [intervalIntegral.integral_add (continuous.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
    simp only [l,residual,part,addScaled_value,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    ring

theorem initial_bound {n} (w : World n) (starts : List Form) (z : Fin n → ℝ) (hz : Fits n w.prior z)
    (i : Fin w.physicalStates.length) :
    |((residual w starts).initial i).value z| ≤
      ((residual w starts).scale i : ℝ) * (radius w starts : ℝ) := by
  let l := residual w starts
  have row : formBound w.box (l.initial i) / l.scale i ≤ radius w starts :=
    le_maximum (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have bound : formBound w.box (l.initial i) ≤ l.scale i * radius w starts := by
    simpa only [mul_comm] using (div_le_iff₀ (l.scale_pos i)).mp row
  exact (form_bound w.box (l.initial i) z (w.in_box z hz)).trans (by exact_mod_cast bound)

theorem mean_error {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat)
    (ok : admitted w win starts velocities index = true) (z : Fin n → ℝ) (hz : Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    |actualMean w win Y - (center w win starts velocities index).value z| ≤
      (transient w win starts : ℝ) := by
  unfold admitted at ok
  split at ok
  · rename_i mode
    obtain ⟨_,lo,lt,hi,positive,_,_,_,balances,j,rfl,target,scale⟩ := of_decide_eq_true ok
    let q := w.trendLift mode
    let T := ((w.finish-w.start : ℚ) : ℝ)
    let u := ((win.lower-w.start : ℚ) : ℝ)
    let v := ((win.upper-w.start : ℚ) : ℝ)
    have hu : 0 ≤ u := by exact_mod_cast sub_nonneg.mpr lo
    have uv : u < v := by exact_mod_cast sub_lt_sub_right lt w.start
    have hv : v ≤ T := by exact_mod_cast sub_le_sub_right hi w.start
    have width : v-u = ((win.upper-win.lower : ℚ) : ℝ) := by simp only [u,v,Rat.cast_sub]; ring
    have solPhysical := ((q.equation_iff T z Y (hu.trans (uv.le.trans hv))).mp sol).1
    let D := fun t i => q.project Y t i - part z starts velocities t i
    have hom := residual_equation w starts velocities balances z T (q.project Y) solPhysical
    have nonneg : (0:ℝ) ≤ (radius w starts : ℝ) := by exact_mod_cast (max_nonneg _ : 0 ≤ radius w starts)
    have estimate := DissipativeWindowMean.window_mean (residual w starts) z D (fun _ => 0)
      T (radius w starts : ℝ) hom positive nonneg
      (fun _ => by simp [residual]) (fun i => by simpa using initial_bound w starts z hz i) j u v hu uv hv
    have reference_integral :
        (∫ t in u..v, part z starts velocities t j) =
          (v-u) * (center w win starts velocities j.val).value z := by
      unfold part
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((continuous_id.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_const,
        smul_eq_mul,intervalIntegral.integral_mul_const,integral_id]
      simp only [center,coordinate,addScaled_value,Rat.cast_sub,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,u,v]
      ring
    have average : actualMean w win Y - (center w win starts velocities j.val).value z =
        (∫ t in u..v, D t j)/(v-u) := by
      have domain : Set.Icc u v ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hu hv
      have contPart : Continuous (fun t => part z starts velocities t j) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have eq : (∫ t in u..v, D t j) =
          (∫ t in u..v, Y t w.targetProbe.state) - (v-u)*(center w win starts velocities j.val).value z := by
        change (∫ t in u..v, Y t (q.indices (.inl j)) - part z starts velocities t j) = _
        rw [show q.indices (.inl j) = w.targetProbe.state from target]
        rw [intervalIntegral.integral_sub ((sol.continuous _).mono domain).intervalIntegrable_of_Icc uv.le
          (contPart.intervalIntegrable _ _),reference_integral]
      unfold actualMean
      rw [← width,eq]
      field_simp [ne_of_gt (sub_pos.mpr uv)] <;> ring
    rw [average]
    rw [show (residual w starts).scale j = w.law.scale w.targetProbe.state from scale,width] at estimate
    simpa only [transient,spinUp,averaging,Rat.cast_mul,Rat.cast_div,Rat.cast_add,
      Rat.cast_one,Rat.cast_min,div_eq_mul_inv,one_mul,sub_zero,u] using estimate
  · simp at ok

theorem mean_enclosed {n} (w : World n) (win : Window) (starts velocities : List Form) (index : Nat)
    (ok : admitted w win starts velocities index = true) (z : Fin n → ℝ) (hz : Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y) :
    ProxyCalibration.inside (enclosure w win starts velocities index) (actualMean w win Y) := by
  obtain ⟨lo,hi⟩ := ContinuousForwardOriginals.affine_age_bounds (center w win starts velocities index)
    w.box z (w.in_box z hz)
  obtain ⟨left,right⟩ := abs_le.mp (mean_error w win starts velocities index ok z hz Y sol)
  simp only [ProxyCalibration.inside,enclosure,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith

#print axioms mean_error
#print axioms mean_enclosed
end SciCert.UQ.DissipativeTrendWindow
