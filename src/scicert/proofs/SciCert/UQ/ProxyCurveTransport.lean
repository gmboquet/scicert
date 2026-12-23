import SciCert.UQ.ProxyCalibrationOriginals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Transport bounded input error through an original continuous polygonal
proxy curve. The slope bound uses the segments that meet the interior of
the particular input enclosure. Shared knots have one calibrated value. -/
namespace SciCert.UQ.ProxyCurveTransport

open ProxyCalibration (Band Segment inside)
open ProxyCalibrationOriginals (segmentsOf)

def between (a b : Band) : Segment := ⟨a.1,b.1,a.2,b.2⟩

@[simp] theorem segments_cons (a b : Band) (rest : List Band) :
    segmentsOf (a :: b :: rest) = between a b :: segmentsOf (b :: rest) := rfl

def relevant (limits : Band) (s : Segment) : Bool :=
  decide ((limits.1 < limits.2 ∧ s.x0 < limits.2 ∧ limits.1 < s.x1) ∨
    (limits.1 = limits.2 ∧ s.x0 ≤ limits.1 ∧ limits.1 ≤ s.x1))

def localSlope (limits : Band) : List Segment → ℚ
  | [] => 0
  | s :: rest =>
    max (if relevant limits s then |s.slope| else 0) (localSlope limits rest)

theorem localSlope_nonneg (limits : Band) (segments : List Segment) : 0 ≤ localSlope limits segments := by
  induction segments with
  | nil => exact le_rfl
  | cons s rest ih => exact ih.trans (le_max_right _ _)

theorem slope_le_local {limits : Band} {segments : List Segment} {s : Segment} (member : s ∈ segments)
    (overlap : relevant limits s = true) : |s.slope| ≤ localSlope limits segments := by
  induction segments with
  | nil => simp at member
  | cons next rest ih =>
    rw [List.mem_cons] at member
    rcases member with rfl | member
    · simp only [localSlope, overlap, if_true]
      exact le_max_left _ _
    · exact (ih member).trans (le_max_right _ _)

def lastKnot (a : Band) : List Band → Band
  | [] => a
  | b :: rest => lastKnot b rest

theorem lastKnot_is_last (a : Band) (rest : List Band) :
    (a :: rest).getLast? = some (lastKnot a rest) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.getLast?_cons_cons, lastKnot]
    exact ih b

noncomputable def curveValue (a : Band) (rest : List Band) (x : ℝ) : ℝ :=
  match rest with
  | [] => (a.2 : ℝ)
  | b :: tail => if x ≤ (b.1 : ℝ) then (between a b).value x else curveValue b tail x

noncomputable def value (knots : List Band) : ℝ → ℝ :=
  match knots with
  | [] => fun _ => 0
  | first :: rest => curveValue first rest

theorem curveValue_measurable (first : Band) (rest : List Band) : Measurable (curveValue first rest) := by
  induction rest generalizing first with
  | nil => exact measurable_const
  | cons b tail ih =>
    let s := between first b
    have linear : Measurable s.value :=
      measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) linear (ih b)

theorem value_measurable (knots : List Band) : Measurable (value knots) := by
  cases knots with
  | nil => exact measurable_const
  | cons a tail => exact curveValue_measurable a tail

private theorem between_left (a b : Band) : (between a b).value (a.1 : ℝ) = (a.2 : ℝ) := by
  simp [between, Segment.value]

private theorem between_right (a b : Band) (strict : a.1 < b.1) :
    (between a b).value (b.1 : ℝ) = (b.2 : ℝ) := by
  have nonzero : (b.1 : ℝ) - a.1 ≠ 0 := by exact_mod_cast (sub_pos.mpr strict).ne'
  simp only [between, Segment.value, Segment.slope, Rat.cast_div, Rat.cast_sub]
  field_simp [nonzero] <;> ring

private theorem valid_head {a b : Band} {rest : List Band}
    (valid : ∀ s ∈ segmentsOf (a :: b :: rest), s.x0 < s.x1) : a.1 < b.1 :=
  valid (between a b) (by simp)

private theorem valid_tail {a b : Band} {rest : List Band}
    (valid : ∀ s ∈ segmentsOf (a :: b :: rest), s.x0 < s.x1) :
    ∀ s ∈ segmentsOf (b :: rest), s.x0 < s.x1 := fun s h => valid s (by simp [h])

private theorem value_at_first (a : Band) (rest : List Band)
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1) :
    curveValue a rest (a.1 : ℝ) = (a.2 : ℝ) := by
  cases rest with
  | nil => rfl
  | cons b tail =>
    have first : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (valid_head valid).le
    simp [curveValue,first,between_left]

private theorem starts_before {a : Band} {rest : List Band} {s : Segment}
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1) (member : s ∈ segmentsOf (a :: rest)) :
    a.1 ≤ s.x0 := by
  induction rest generalizing a with
  | nil => simp [segmentsOf] at member
  | cons b tail ih =>
    rw [segments_cons,List.mem_cons] at member
    rcases member with rfl | later
    · exact le_rfl
    · exact (valid_head valid).le.trans (ih (valid_tail valid) later)

theorem segments_nodup (a : Band) (rest : List Band)
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1) : (segmentsOf (a :: rest)).Nodup := by
  induction rest generalizing a with
  | nil => simp [segmentsOf]
  | cons b tail ih =>
    rw [segments_cons, List.nodup_cons]
    refine ⟨?_, ih b (valid_tail valid)⟩
    intro repeated
    have ordered : b.1 ≤ a.1 := starts_before (valid_tail valid) repeated
    exact (not_le_of_gt (valid_head valid)) ordered

/-- Every input between the first and last knots has an original segment. -/
theorem covered_segment (a b : Band) (rest : List Band) (x : ℝ)
    (left : (a.1 : ℝ) ≤ x) (right : x ≤ ((lastKnot b rest).1 : ℝ)) :
    ∃ s ∈ segmentsOf (a :: b :: rest), inside (s.x0,s.x1) x := by
  induction rest generalizing a b with
  | nil => exact ⟨between a b, by simp, left, right⟩
  | cons c tail ih =>
    by_cases here : x ≤ (b.1 : ℝ)
    · exact ⟨between a b, by simp, left, here⟩
    · have further : x ≤ ((lastKnot c tail).1 : ℝ) := right
      obtain ⟨s,member,position⟩ := ih b c (le_of_not_ge here) further
      refine ⟨s, ?_, position⟩
      rw [segments_cons]
      exact List.mem_cons_of_mem _ member

/-- Distinct original segments have disjoint open input intervals. -/
theorem interior_unique {a : Band} {rest : List Band} {s t : Segment} {x : ℝ}
    (valid : ∀ q ∈ segmentsOf (a :: rest), q.x0 < q.x1)
    (first : s ∈ segmentsOf (a :: rest)) (second : t ∈ segmentsOf (a :: rest))
    (sx : (s.x0 : ℝ) < x ∧ x < (s.x1 : ℝ)) (tx : (t.x0 : ℝ) < x ∧ x < (t.x1 : ℝ)) :
    s = t := by
  induction rest generalizing a with
  | nil => simp [segmentsOf] at first
  | cons b tail ih =>
    simp only [segments_cons,List.mem_cons] at first second
    rcases first with rfl | earlier <;> rcases second with rfl | later
    · rfl
    · exfalso
      have hs : (b.1 : ℝ) ≤ (t.x0 : ℝ) := by exact_mod_cast starts_before (valid_tail valid) later
      exact (not_lt_of_ge (hs.trans tx.1.le)) sx.2
    · exfalso
      have ht : (b.1 : ℝ) ≤ (s.x0 : ℝ) := by exact_mod_cast starts_before (valid_tail valid) earlier
      exact (not_lt_of_ge (ht.trans sx.1.le)) tx.2
    · exact ih (valid_tail valid) earlier later

/-- Evaluate an original segment on its own support. This includes either
side of a knot, with the value shared by both segments. -/
theorem value_on_segment {a : Band} {rest : List Band} {s : Segment} {x : ℝ}
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1)
    (member : s ∈ segmentsOf (a :: rest)) (position : inside (s.x0,s.x1) x) :
    curveValue a rest x = s.value x := by
  induction rest generalizing a with
  | nil => simp [segmentsOf] at member
  | cons b tail ih =>
    rw [segments_cons,List.mem_cons] at member
    rcases member with rfl | member
    · have endpoint : x ≤ (b.1 : ℝ) := position.2
      rw [curveValue, if_pos endpoint]
    · have later := ih (valid_tail valid) member
      by_cases before : x ≤ (b.1 : ℝ)
      · have atLeast : (b.1 : ℝ) ≤ (s.x0 : ℝ) := by exact_mod_cast starts_before (valid_tail valid) member
        have atKnot : x = (b.1 : ℝ) := le_antisymm before (atLeast.trans position.1)
        rw [atKnot, curveValue, if_pos le_rfl, between_right a b (valid_head valid)]
        rw [atKnot, value_at_first b tail (valid_tail valid)] at later
        exact later
      · simpa only [curveValue, if_neg before] using later

private theorem segment_error (s : Segment) {x y m : ℝ}
    (slope : |(s.slope : ℝ)| ≤ m) :
    |s.value y - s.value x| ≤ m * |y-x| := by
  rw [show s.value y - s.value x = (s.slope : ℝ)*(y-x) by simp [Segment.value] <;> ring, abs_mul]
  exact mul_le_mul_of_nonneg_right slope (abs_nonneg _)

private theorem relevant_between (limits : Band) (s : Segment) (x y : ℝ)
    (lo : (limits.1 : ℝ) ≤ x) (hi : y ≤ (limits.2 : ℝ)) (xy : x < y)
    (left : (s.x0 : ℝ) ≤ x) (right : y ≤ (s.x1 : ℝ)) :
    relevant limits s = true := by
  have span : limits.1 < limits.2 := by exact_mod_cast lo.trans_lt (xy.trans_le hi)
  have lower : s.x0 < limits.2 := by exact_mod_cast left.trans_lt (xy.trans_le hi)
  have higher : limits.1 < s.x1 := by exact_mod_cast lo.trans_lt (xy.trans_le right)
  simp [relevant,span,lower,higher]

private theorem ordered_gap (a : Band) (rest : List Band) (limits : Band) (m : ℝ)
    (nonneg : 0 ≤ m)
    (slopes : ∀ s ∈ segmentsOf (a :: rest), relevant limits s = true → |(s.slope : ℝ)| ≤ m)
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1) (x y : ℝ)
    (start : (a.1 : ℝ) ≤ x) (lo : (limits.1 : ℝ) ≤ x) (xy : x ≤ y)
    (hi : y ≤ (limits.2 : ℝ)) :
    |curveValue a rest y - curveValue a rest x| ≤ m*(y-x) := by
  induction rest generalizing a x y with
  | nil => simpa [curveValue] using mul_nonneg nonneg (sub_nonneg.mpr xy)
  | cons b tail ih =>
    let s := between a b
    have tailSlope : ∀ t ∈ segmentsOf (b :: tail), relevant limits t = true → |(t.slope : ℝ)| ≤ m :=
      fun t member active => slopes t (by simp [member]) active
    have onHead (u v : ℝ) (l : (limits.1 : ℝ) ≤ u) (h : v ≤ (limits.2 : ℝ))
        (u₀ : (a.1 : ℝ) ≤ u) (v₁ : v ≤ (b.1 : ℝ)) (ordered : u ≤ v) :
        |s.value v - s.value u| ≤ m*(v-u) := by
      rcases lt_or_eq_of_le ordered with diff | rfl
      · have active := relevant_between limits s u v l h diff u₀ v₁
        have bound := slopes s (by simp [s]) active
        simpa [abs_of_nonneg (sub_nonneg.mpr ordered)] using segment_error s bound (x := u) (y := v)
      · simp
    by_cases before : y ≤ (b.1 : ℝ)
    · simpa only [curveValue, if_pos before, if_pos (xy.trans before)] using
        onHead x y lo hi start before xy
    · by_cases bothLater : (b.1 : ℝ) < x
      · simpa only [curveValue, if_neg before, if_neg (not_le.mpr bothLater)] using
          ih b tailSlope (valid_tail valid) x y bothLater.le lo xy hi
      · have first : x ≤ (b.1 : ℝ) := le_of_not_gt bothLater
        simp only [curveValue, if_neg before, if_pos first]
        let knot := (b.1 : ℝ)
        have right := ih b tailSlope (valid_tail valid) knot y le_rfl (lo.trans first)
          (le_of_not_ge before) hi
        have left := onHead x knot lo ((le_of_not_ge before).trans hi) start le_rfl first
        rw [value_at_first b tail (valid_tail valid)] at right
        rw [show s.value knot = (b.2 : ℝ) from between_right a b (valid_head valid)] at left
        exact (abs_sub_le _ (b.2 : ℝ) _).trans (by nlinarith only [right,left])

/-- The nominal and actual inputs are in one interval of the original curve.
Only slopes within that interval are charged. -/
theorem local_error (a : Band) (rest : List Band) (limits : Band) (x y : ℝ)
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1)
    (covered : a.1 ≤ limits.1)
    (left : inside limits x) (right : inside limits y) :
    |curveValue a rest y - curveValue a rest x| ≤
      (localSlope limits (segmentsOf (a :: rest)) : ℝ) * |y-x| := by
  let m := localSlope limits (segmentsOf (a :: rest))
  have nonneg : 0 ≤ (m : ℝ) := by exact_mod_cast localSlope_nonneg limits (segmentsOf (a :: rest))
  have slopes (s : Segment) (member : s ∈ segmentsOf (a :: rest)) (active : relevant limits s = true) :
      |(s.slope : ℝ)| ≤ (m : ℝ) := by exact_mod_cast slope_le_local member active
  have coverage : (a.1 : ℝ) ≤ (limits.1 : ℝ) := by exact_mod_cast covered
  by_cases xy : x ≤ y
  · rw [abs_of_nonneg (sub_nonneg.mpr xy)]
    exact ordered_gap a rest limits m nonneg slopes valid x y (coverage.trans left.1) left.1 xy right.2
  · have yx : y ≤ x := le_of_not_ge xy
    rw [abs_sub_comm (curveValue a rest y) (curveValue a rest x),
      abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr yx)]
    exact ordered_gap a rest limits m nonneg slopes valid y x (coverage.trans right.1) right.1 yx left.2

/-- The output radius includes the registered calibration discrepancy after
transporting the sum of trajectory reduction and physical structural errors. -/
theorem output_error (a : Band) (rest : List Band) (limits : Band) (x y calibrated : ℝ) (r δ : ℚ)
    (valid : ∀ s ∈ segmentsOf (a :: rest), s.x0 < s.x1)
    (covered : a.1 ≤ limits.1)
    (nominal : inside limits x) (actual : inside limits y)
    (response : |y-x| ≤ (r : ℝ))
    (calibration : |calibrated-curveValue a rest y| ≤ (δ : ℝ)) :
    |calibrated-curveValue a rest x| ≤ (localSlope limits (segmentsOf (a :: rest))*r+δ : ℚ) := by
  have slope : 0 ≤ (localSlope limits (segmentsOf (a :: rest)) : ℝ) := by
    exact_mod_cast localSlope_nonneg limits (segmentsOf (a :: rest))
  calc
    _ ≤ |calibrated-curveValue a rest y| + |curveValue a rest y-curveValue a rest x| := abs_sub_le _ _ _
    _ ≤ (δ : ℝ) + (localSlope limits (segmentsOf (a :: rest)) : ℝ) * (r : ℝ) :=
      add_le_add calibration ((local_error a rest limits x y valid covered nominal actual).trans
        (mul_le_mul_of_nonneg_left response slope))
    _ = _ := by simp [Rat.cast_add,Rat.cast_mul,add_comm]

#print axioms covered_segment
#print axioms interior_unique
#print axioms value_on_segment
#print axioms local_error
#print axioms output_error
end SciCert.UQ.ProxyCurveTransport
