import Mathlib.Topology.Order.IntermediateValue
import SciCert.UQ.CoupledHistoryAttainment

/-! Constructive inner target intervals for one coupled physical history.
Both endpoint assignments satisfy the same selected calibration bands. Along
their connecting segment the calibrated ODE target is continuous, even when
the numerical reduction has nonzero error. -/
namespace SciCert.UQ.CoupledHistoryAttainedRange

open SciCert.Statistics Set
open AffineProjection (Interval inside covers normalize value)
open CoupledHistoryOriginals (World signal canonical_signal_continuous)
open CoupledHistoryConflict (assignment)
open CoupledHistoryAttainment (branchPointOK branch_point_sound branchFits branch_convex branch_compatible
  canonical_reduction_enclosed)

/-- Component indices use the original reconstructed channel order. -/
structure Branch where
  indices : List Nat
  lowerPoint : List ℚ
  upperPoint : List ℚ
  nominal : Interval
  attained : Option Interval
  deriving DecidableEq

private def bracket {n} (w : World n) (p : Interval) : Interval :=
  let s := w.targetProbe.structural
  let r := w.target.radius - s
  (p.1+r-s,p.2-r+s)

private def interval? {n} (w : World n) (p : Interval) : Option Interval :=
  let b := bracket w p
  if b.1 ≤ b.2 then some b else none

def branchOK {n} (w : World n) (b : Branch) : Bool :=
  (branchPointOK w b.indices b.lowerPoint && branchPointOK w b.indices b.upperPoint) &&
    decide (WindowEvent.atPoint n w.target.base w.target.coefficients b.lowerPoint = b.nominal.1 ∧
      WindowEvent.atPoint n w.target.base w.target.coefficients b.upperPoint = b.nominal.2 ∧
      b.nominal.1 ≤ b.nominal.2 ∧ b.attained = interval? w b.nominal)

def intervals (branches : List Branch) : List Interval := normalize (branches.filterMap Branch.attained)

private theorem points {n} (w : World n) (b : Branch) (ok : branchOK w b = true) :
    branchFits w b.indices (assignment n b.lowerPoint) ∧ branchFits w b.indices (assignment n b.upperPoint) ∧
      value n w.target.base w.target.coefficients (assignment n b.lowerPoint) = (b.nominal.1 : ℝ) ∧
      value n w.target.base w.target.coefficients (assignment n b.upperPoint) = (b.nominal.2 : ℝ) ∧
      b.attained = interval? w b.nominal := by
  simp only [branchOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lower,upper⟩,lo,hi,_,interval⟩ := ok
  refine ⟨branch_point_sound w b.indices b.lowerPoint lower,branch_point_sound w b.indices b.upperPoint upper,
    ?_,?_,interval⟩
  · exact (WindowEvent.atPoint_real n w.target.base w.target.coefficients b.lowerPoint).trans
      (congrArg (fun q : ℚ => (q : ℝ)) lo)
  · exact (WindowEvent.atPoint_real n w.target.base w.target.coefficients b.upperPoint).trans
      (congrArg (fun q : ℚ => (q : ℝ)) hi)

/-- Each accepted branch has a coherent original trajectory, including a branch
whose reduction error leaves no guaranteed target interval. -/
theorem branch_coherent {n} (w : World n) (b : Branch) (ok : branchOK w b = true) :
    CoupledHistoryConflict.coherent w := by
  let z := assignment n b.lowerPoint
  exact ⟨z,w.law.trajectory z,branch_compatible w b.indices z (points w b ok).1⟩

theorem branch_inhabited {n} (w : World n) (b : Branch) (ok : branchOK w b = true) :
    ∃ y, w.realizable true y := (CoupledHistoryConflict.coherent_iff w).mp (branch_coherent w b ok)

private theorem selected_bracket {n} (w : World n) (p band : Interval) (selected : interval? w p = some band) :
    bracket w p = band := by
  by_cases ordered : (bracket w p).1 ≤ (bracket w p).2
  · simpa [interval?,ordered] using selected
  · simp [interval?,ordered] at selected

/-- Every target in this bracket has a physical witness on the single
accepted branch. Structural discrepancy is an allowed target offset. Only
the solver and chronological reduction error consumes the endpoint margin. -/
theorem branch_attained {n} (w : World n) (b : Branch) (ok : branchOK w b = true) {band : Interval}
    (selected : b.attained = some band) (y : ℝ) (member : inside y band) : w.realizable true y := by
  obtain ⟨fitA,fitB,atA,atB,record⟩ := points w b ok
  have selected' := selected_bracket w b.nominal band (record.symm.trans selected)
  rw [← selected'] at member
  let A := assignment n b.lowerPoint
  let B := assignment n b.upperPoint
  let z := fun t : ℝ => (1-t) • A + t • B
  let s := (w.targetProbe.structural : ℝ)
  let R := ((w.target.radius-w.targetProbe.structural : ℚ) : ℝ)
  let d := fun t : ℝ => (2*t-1)*s
  let F := fun t : ℝ => signal w.targetProbe (z t) (w.law.trajectory (z t)) 0 + d t
  have nonnegative : 0 ≤ s := Rat.cast_nonneg.mpr w.targetStructuralNonnegative
  have fits (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : branchFits w b.indices (z t) :=
    branch_convex w b.indices fitA fitB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have delta (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |d t| ≤ s := by
    have low : -(1 : ℝ) ≤ 2*t-1 := by linarith [ht.1]
    have high : 2*t-1 ≤ (1 : ℝ) := by linarith [ht.2]
    apply abs_le.mpr
    exact ⟨by simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right low nonnegative,
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right high nonnegative⟩
  have leftCont : Continuous (fun t : ℝ => (1-t) • A) := (continuous_const.sub continuous_id).smul continuous_const
  have cz : Continuous z := leftCont.add (continuous_id.smul continuous_const)
  have cd : Continuous d := by dsimp only [d]; fun_prop
  have continuous : Continuous F := ((canonical_signal_continuous w.targetProbe).comp cz).add cd
  have ba := canonical_reduction_enclosed w.targetProbe A
    (w.in_box A (branch_compatible w b.indices A fitA).1) w.targetStructuralNonnegative
  have bb := canonical_reduction_enclosed w.targetProbe B
    (w.in_box B (branch_compatible w b.indices B fitB).1) w.targetStructuralNonnegative
  change |signal w.targetProbe A (w.law.trajectory A) 0 -
    value n w.target.base w.target.coefficients A| ≤ R at ba
  change |signal w.targetProbe B (w.law.trajectory B) 0 -
    value n w.target.base w.target.coefficients B| ≤ R at bb
  rw [atA] at ba
  rw [atB] at bb
  have bracketLo : (b.nominal.1 : ℝ)+R-s ≤ y := by
    simpa only [inside,bracket,R,s,Rat.cast_add,Rat.cast_sub] using member.1
  have bracketHi : y ≤ (b.nominal.2 : ℝ)-R+s := by
    simpa only [inside,bracket,R,s,Rat.cast_add,Rat.cast_sub] using member.2
  have e0 : F 0 = signal w.targetProbe A (w.law.trajectory A) 0 - s := by simp [F,z,d,sub_eq_add_neg]
  have e1 : F 1 = signal w.targetProbe B (w.law.trajectory B) 0 + s := by norm_num [F,z,d]
  have bounds : y ∈ Icc (F 0) (F 1) := by
    rw [e0,e1]
    exact ⟨by linarith [(abs_le.mp ba).2],by linarith [(abs_le.mp bb).1]⟩
  obtain ⟨t,ht,found⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) continuous.continuousOn bounds
  obtain ⟨prior,flow,sensors⟩ := branch_compatible w b.indices (z t) (fits t ht)
  refine ⟨z t,w.law.trajectory (z t),prior,flow,fun _ => sensors,d t,delta t ht,?_⟩
  simpa only [F,signal,add_zero] using found.symm

/-- The normalized union contains only realizable target values. -/
theorem bounds_sound {n} (w : World n) (branches : List Branch) (checked : branches.all (branchOK w) = true)
    (y : ℝ) (covered : covers y (intervals branches)) : w.realizable true y := by
  have raw := (AffineProjection.covers_normalize y (branches.filterMap Branch.attained)).mp covered
  obtain ⟨band,member,hit⟩ := (ProxyPrediction.covers_iff y _).mp raw
  obtain ⟨b,used,pick⟩ := List.mem_filterMap.mp member
  exact branch_attained w b (List.all_eq_true.mp checked b used) pick y hit

theorem inhabited {n} (w : World n) (branches : List Branch) (checked : branches.all (branchOK w) = true)
    (present : branches ≠ []) : ∃ y, w.realizable true y := by
  cases branches with
  | nil => exact False.elim (present rfl)
  | cons b bs => exact branch_inhabited w b (List.all_eq_true.mp checked b (by simp))

#print axioms branch_coherent
#print axioms branch_inhabited
#print axioms branch_attained
#print axioms bounds_sound
#print axioms inhabited

end SciCert.UQ.CoupledHistoryAttainedRange
