import SciCert.UQ.CoupledHistoryAverage

/-! Integrate each Euler line on its overlap with a registered time interval.
The node, slope and defect use the original mesh and one nuisance assignment.
The terminal error for each individual step is valid throughout its overlap. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open Set MeasureTheory SciCert.Statistics
open ContinuousForwardOriginals (Form)
open CoupledHistoryFlow
open scoped BigOperators

namespace WindowAverage

/-- Window endpoints are elapsed times measured from the origin of the law. -/
def cut (a b t : ℚ) : ℚ := max a (min b t)

def boundary (a b h : ℚ) (k : Nat) : ℚ := cut a b ((k : ℚ)*h)

def width (a b h : ℚ) (k : Nat) : ℚ := boundary a b h (k+1) - boundary a b h k

def midpointOffset (a b h : ℚ) (k : Nat) : ℚ :=
  (boundary a b h k + boundary a b h (k+1))/2 - (k : ℚ)*h

private structure Stage (d : Nat) where
  node : Vector Form d
  error : ℚ
  area : Form
  errorArea : ℚ

private def scan {n d} (l : Law n d) (box : Box n) (h a b : ℚ) (i : Fin d) : Nat → Stage d
  | 0 => ⟨Vector.ofFn l.initial,0,constant 0,0⟩
  | k+1 =>
    let s := scan l box h a b i k
    let state := fun j : Fin d => s.node[j.val]
    let slopes := Vector.ofFn (l.rhs state)
    let slope := fun j : Fin d => slopes[j.val]
    let defect := maximum (List.ofFn fun j : Fin d => formBound box (linear n (l.matrix j) slope) / l.scale j)
    let e := l.advanceError s.error defect h
    let len := width a b h k
    ⟨Vector.ofFn (fun j => addScaled n (state j) h (slope j)), e,
      addScaled n s.area len (addScaled n (state i) (midpointOffset a b h k) (slope i)),s.errorArea+len*e⟩

private def areaSum {n d} (l : Law n d) (h a b : ℚ) (i : Fin d) : Nat → Form
  | 0 => constant 0
  | k+1 => addScaled n (areaSum l h a b i k) (width a b h k)
      (l.candidate h k (midpointOffset a b h k) i)

private theorem scan_eq {n d} (l : Law n d) (box : Box n) (h a b : ℚ) (i : Fin d) (k : Nat) :
    scan l box h a b i k = ⟨l.nodeVector h k,l.errors box h k,areaSum l h a b i k,
      ∑ j ∈ Finset.range k, width a b h j * l.errors box h (j+1)⟩ := by
  induction k with
  | zero => simp [scan,Law.nodeVector,Law.errors,areaSum]
  | succ k ih =>
    simp [scan,ih,Law.nodeVector,Law.errors,Law.defect,Law.nodes,Law.derivative,Law.candidate,areaSum,
      Finset.sum_range_succ]

private theorem areaSum_value {n d} (l : Law n d) (h a b : ℚ) (i : Fin d) (k : Nat) (z : Fin n → ℝ) :
    (areaSum l h a b i k).value z = ∑ j ∈ Finset.range k,
      (width a b h j : ℝ)*(l.candidate h j (midpointOffset a b h j) i).value z := by
  induction k with
  | zero => simp [areaSum,constant_value]
  | succ k ih => simp only [areaSum,addScaled_value,ih,Finset.sum_range_succ]

/-- Accumulation is a single pass through the original mesh. -/
def average {n d} (l : Law n d) (box : Box n) (h : ℚ) (steps : Nat) (i : Fin d) (a b : ℚ) : Form × ℚ :=
  let acc := scan l box h a b i steps
  (addScaled n (constant 0) (b-a)⁻¹ acc.area,l.scale i*acc.errorArea/(b-a))

private theorem cut_active {a b x y : ℚ} (ab : a ≤ b) (active : cut a b x < cut a b y) :
    x ≤ cut a b x ∧ cut a b y ≤ y := by
  have boundB (u : ℚ) : cut a b u ≤ b := max_le ab (min_le_left _ _)
  have boundA (u : ℚ) : a ≤ cut a b u := le_max_left _ _
  have xb : x ≤ b := by
    by_contra bad
    have eq : cut a b x = b := by simp only [cut,min_eq_left (le_of_not_ge bad),max_eq_right ab]
    rw [eq] at active
    exact (not_lt_of_ge (boundB y)) active
  have ay : a ≤ y := by
    by_contra bad
    have eq : cut a b y = a := max_eq_left ((min_le_right _ _).trans (le_of_not_ge bad))
    rw [eq] at active
    exact (not_lt_of_ge (boundA x)) active
  exact ⟨by simpa only [cut,min_eq_right xb] using (le_max_right a x),
    max_le ay (min_le_right _ _)⟩

private theorem line_integral (f : ℝ → ℝ) (u v t y d E : ℝ) (ordered : u ≤ v)
    (cont : ContinuousOn f (Icc u v))
    (point : ∀ x ∈ Icc u v, |f x-(y+(x-t)*d)| ≤ E) :
    |(∫ x in u..v, f x) - (v-u)*(y+((u+v)/2-t)*d)| ≤ (v-u)*E := by
  let line := fun x : ℝ => y+(x-t)*d
  have cl : Continuous line := continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  have exactArea : (∫ x in u..v, line x) = (v-u)*(y+((u+v)/2-t)*d) := by
    have eq : line = fun x => (y-t*d)+x*d := by funext x; dsimp [line]; ring
    have linear : IntervalIntegrable (fun x : ℝ => x*d) volume u v :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    rw [eq]
    change (∫ x in u..v, (y-t*d)+x*d) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const linear,intervalIntegral.integral_mul_const,
      integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have bounded : ‖∫ x in u..v, f x-line x‖ ≤ E*|v-u| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le ordered] at hx
    simpa only [Real.norm_eq_abs] using point x ⟨hx.1.le,hx.2⟩
  rw [intervalIntegral.integral_sub (cont.intervalIntegrable_of_Icc ordered) (cl.intervalIntegrable _ _),
    exactArea,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ordered),mul_comm E] at bounded
  exact bounded

end WindowAverage

open WindowAverage

def World.meanCoordinateBetween {n} (w : World n) (i : Fin w.states.length) (a b : ℚ) : Form × ℚ :=
  average w.law w.box w.h w.steps i a b

theorem World.mean_coordinate_between_bound {n} (w : World n) (i : Fin w.states.length) (a b : ℚ)
    (lo : 0 ≤ a) (ordered : a < b) (hi : b ≤ (w.steps:ℚ)*w.h)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Physical w.h w.steps z Y) :
    |(∫ t in (a:ℝ)..(b:ℝ), Y t i)/((b-a : ℚ) : ℝ) - (w.meanCoordinateBetween i a b).1.value z| ≤
      ((w.meanCoordinateBetween i a b).2 : ℝ) := by
  let T := fun k : Nat => boundary a b w.h k
  let W := width a b w.h
  let mid := fun k => (w.law.candidate w.h k (midpointOffset a b w.h k) i).value z
  let err := fun k : Nat => (w.law.errors w.box w.h (k+1) : ℝ)
  let scale : ℝ := w.law.scale i
  let piece := fun k : Nat => ∫ t in (T k : ℝ)..(T (k+1) : ℝ), Y t i
  have mesh (k : Nat) : (k:ℚ)*w.h ≤ ((k+1:Nat):ℚ)*w.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) w.positiveStep.le
  have mono (k : Nat) : T k ≤ T (k+1) := max_le_max_left _ (min_le_min_left _ (mesh k))
  have low (k) : 0 ≤ T k := lo.trans (le_max_left _ _)
  have high (k) : T k ≤ (w.steps:ℚ)*w.h := (max_le ordered.le (min_le_left _ _)).trans hi
  have cont (k : Nat) : ContinuousOn (fun t => Y t i) (Icc (T k : ℝ) (T (k+1) : ℝ)) :=
    (sol.continuous i).mono (Icc_subset_Icc (by exact_mod_cast low k) (by exact_mod_cast high (k+1)))
  have part (k : Nat) (hk : k < w.steps) :
      |piece k - (W k : ℝ)*mid k| ≤ scale*((W k : ℝ)*err k) := by
    by_cases active : T k < T (k+1)
    · obtain ⟨xl,xh⟩ := cut_active (a := a) (b := b) (x := (k:ℚ)*w.h) (y := ((k+1:Nat):ℚ)*w.h) ordered.le active
      have xl' : (k:ℝ)*(w.h:ℝ) ≤ (T k : ℝ) := by exact_mod_cast xl
      have tail : ((k+1 : Nat) : ℚ)*w.h = (k:ℚ)*w.h + w.h := by simp [add_mul]
      have endBound : T (k+1) ≤ (k:ℚ)*w.h + w.h := xh.trans_eq tail
      have xh' : (T (k+1) : ℝ) ≤ (k:ℝ)*w.h + w.h := by exact_mod_cast endBound
      let node : ℝ := (k:ℝ)*w.h
      let y := (w.law.nodes w.h k i).value z
      let d := (w.law.derivative w.h k i).value z
      have point (x : ℝ) (hx : x ∈ Icc (T k : ℝ) (T (k+1) : ℝ)) :
          |Y x i-(y+(x-node)*d)| ≤ scale*err k := by
        have hu : x-node ∈ Icc (0:ℝ) (w.h:ℝ) := by
          dsimp [node]
          exact ⟨sub_nonneg.mpr (xl'.trans hx.1),by linarith [hx.2,xh']⟩
        have bound := w.law.partial_bound w.box w.h w.h w.steps k w.positiveStep.le le_rfl
          w.targetProbe.stable hk z (w.in_box z hz) Y sol i (x-node) hu
        change |Y (node+(x-node)) i-(y+(x-node)*d)| ≤ scale*err k at bound
        rwa [show node+(x-node) = x by ring] at bound
      have bound := line_integral (fun t => Y t i) (T k : ℝ) (T (k+1) : ℝ) node y d
        (scale*err k) (by exact_mod_cast mono k) (cont k) point
      have center : mid k = y+(((T k : ℝ)+(T (k+1) : ℝ))/2-node)*d := by
        simp only [mid,Law.candidate,addScaled_value,midpointOffset,Rat.cast_sub,Rat.cast_div,Rat.cast_add,
          Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast,T,node,y,d]
      have len : (W k : ℝ) = (T (k+1):ℝ)-(T k:ℝ) := by simp only [W,width,T,Rat.cast_sub]
      rw [center,len]
      simpa only [piece,mul_left_comm,mul_comm,mul_assoc] using bound
    · have eq : T (k+1) = T k := le_antisymm (le_of_not_gt active) (mono k)
      have zero : W k = 0 := sub_eq_zero.mpr eq
      simp [piece,eq,zero]
  have first : T 0 = a := by simp [T,boundary,cut,min_eq_right (lo.trans ordered.le),max_eq_left lo]
  have last : T w.steps = b := by simp only [T,boundary,cut,min_eq_left hi,max_eq_right ordered.le]
  have joined : ∑ k ∈ Finset.range w.steps, piece k = ∫ t in (a:ℝ)..(b:ℝ), Y t i := by
    have integrable (k : Nat) (_ : k < w.steps) : IntervalIntegrable (fun t => Y t i) volume
        (T k : ℝ) (T (k+1) : ℝ) := (cont k).intervalIntegrable_of_Icc (by exact_mod_cast mono k)
    simpa only [piece,first,last] using intervalIntegral.sum_integral_adjacent_intervals integrable
  let area := ∑ k ∈ Finset.range w.steps, (W k : ℝ)*mid k
  let errors := ∑ k ∈ Finset.range w.steps, (W k : ℝ)*err k
  have full : |(∫ t in (a:ℝ)..(b:ℝ), Y t i)-area| ≤ scale*errors := by
    rw [← joined]
    dsimp only [area,errors]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => part k (Finset.mem_range.mp hk))
  let duration : ℝ := ((b-a:ℚ):ℝ)
  have positive : 0 < duration := Rat.cast_pos.mpr (sub_pos.mpr ordered)
  have center : (w.meanCoordinateBetween i a b).1.value z = area/duration := by
    simp only [World.meanCoordinateBetween,average,scan_eq,addScaled_value,constant_value,areaSum_value,
      Rat.cast_inv,Rat.cast_zero,zero_add]
    change duration⁻¹*area = area/duration
    ring
  have radius : ((w.meanCoordinateBetween i a b).2 : ℝ) = scale*errors/duration := by
    simp only [World.meanCoordinateBetween,average,scan_eq,Rat.cast_div,Rat.cast_mul,Rat.cast_sum] <;> rfl
  rw [center,radius,← sub_div,abs_div,abs_of_pos positive]
  exact div_le_div_of_nonneg_right full positive.le

#print axioms World.mean_coordinate_between_bound
end SciCert.UQ.CoupledHistoryOriginals
