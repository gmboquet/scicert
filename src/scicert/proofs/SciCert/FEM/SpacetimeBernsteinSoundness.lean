import SciCert.FEM.SpacetimeSurrogate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Analytic soundness of one tensor Bernstein box for the registered donor
polynomials. The physical coordinate can be degenerate, signed or translated.
The degree cap is the one checked on the original model-map wire. -/
namespace SciCert.FEM.SpacetimeBernsteinSoundness

noncomputable section

open scoped BigOperators
open SciCert.FEM.SpacetimeSurrogate
  (DenseTerm ParameterBox Polynomial PreparedTensor TensorControlValue affineForm applyControl? bounds? controlFactor
    controlRow controlTerms? dyadicBounds? dyadicMidpoint nonlinearBounds? nonzeroTerms prepareTensor?
    tensorBounds? tensorBounds_enclosesControl tensorNames tensorTables tensorTerms unitPowerControl unitPolynomialControl)

private def basis (degree index : Nat) (t : ℝ) : ℝ :=
  (degree.choose index : ℝ) * t ^ index * (1 - t) ^ (degree - index)

private theorem basis_nonnegative (degree index : Nat) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ basis degree index t := by
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1 _))
    (pow_nonneg (sub_nonneg.mpr h.2) _)

private theorem basis_partition (degree : Nat) (t : ℝ) :
    (∑ i : Fin (degree + 1), basis degree i t) = 1 := by
  rw [← Finset.sum_range (fun i => basis degree i t)]
  calc
    (∑ i ∈ Finset.range (degree + 1), basis degree i t) =
        ∑ i ∈ Finset.range (degree + 1), t ^ i * (1 - t) ^ (degree - i) * (degree.choose i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold basis
      ring
    _ = (t + (1 - t)) ^ degree := (add_pow t (1 - t) degree).symm
    _ = 1 := by rw [show t + (1 - t) = 1 by ring, one_pow]

theorem castControlFactor (degree index power : Nat) (lo hi : ℚ) :
    (↑(controlFactor degree index power lo hi) : ℝ) = controlFactor degree index power (lo : ℝ) (hi : ℝ) := by
  unfold controlFactor
  generalize List.range (min index power + 1) = entries
  induction entries with
  | nil => simp
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_div, ih]

set_option maxHeartbeats 1200000 in
/-- The computed row expresses a physical-coordinate monomial in the
Bernstein basis of the registered degree on the unit interval. -/
theorem controlFactor_expansion (degree power : Nat) (withinDegree : power ≤ degree)
    (withinFormat : degree ≤ 4) (lo hi t : ℝ) :
    (∑ index : Fin (degree + 1), basis degree index t * controlFactor degree index power lo hi) =
      (lo + (hi - lo) * t) ^ power := by
  rw [← Finset.sum_range (fun i => basis degree i t * controlFactor degree i power lo hi)]
  interval_cases degree <;> interval_cases power <;>
    norm_num [Finset.sum_range_succ, basis, controlFactor, Nat.choose, List.range_eq_range', List.range'] <;>
    ring

set_option maxHeartbeats 1600000 in
private theorem unitPowerControl_expansion (degree power : Nat) (withinDegree : power ≤ degree)
    (withinFormat : degree ≤ 5) (t : ℝ) :
    (∑ index : Fin (degree + 1), basis degree index t * unitPowerControl degree index power) = t ^ power := by
  rw [← Finset.sum_range (fun i => basis degree i t * unitPowerControl degree i power)]
  interval_cases degree <;> interval_cases power <;>
    norm_num [Finset.sum_range_succ, basis, unitPowerControl, Nat.choose] <;> ring

/-- Bound a computed power polynomial using the exact rational Bernstein
coefficients and the real nonnegative weights on the whole unit interval. -/
theorem unitPolynomial_abs_le {m degree : Nat} (coefficient : Fin m → ℚ) (power : Fin m → Nat)
    (degrees : ∀ term, power term ≤ degree) (supported : degree ≤ 5) {t : ℝ}
    (inside : 0 ≤ t ∧ t ≤ 1) {radius : ℚ}
    (controls : ∀ index, |unitPolynomialControl degree coefficient power index| ≤ radius) :
    |∑ term : Fin m, (coefficient term : ℝ) * t ^ power term| ≤ (radius : ℝ) := by
  let control := unitPolynomialControl degree coefficient power
  have castControl (index : Fin (degree + 1)) : (control index : ℝ) =
      ∑ term, (coefficient term : ℝ) * unitPowerControl degree index (power term) := by
    simp [control, unitPolynomialControl, unitPowerControl, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  have expands : (∑ index : Fin (degree + 1), basis degree index t * (control index : ℝ)) =
      ∑ term : Fin m, (coefficient term : ℝ) * t ^ power term := by
    simp only [castControl, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro term _
    simp only [mul_left_comm (basis degree _ t) (coefficient term : ℝ)]
    rw [← Finset.mul_sum, unitPowerControl_expansion degree (power term) (degrees term) supported]
  have bounded (index : Fin (degree + 1)) : |(control index : ℝ)| ≤ (radius : ℝ) := by
    exact_mod_cast controls index
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (degree + 1)))) fun index _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bounded index)).1 (basis_nonnegative degree index inside)
  have upper := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (degree + 1)))) fun index _ =>
    mul_le_mul_of_nonneg_left (abs_le.mp (bounded index)).2 (basis_nonnegative degree index inside)
  rw [← expands, abs_le]
  exact ⟨by simpa only [← Finset.sum_mul, basis_partition, one_mul] using lower,
    by simpa only [← Finset.sum_mul, basis_partition, one_mul] using upper⟩

abbrev TensorIndex {n : Nat} (degree : Fin n → Nat) :=
  (axis : Fin n) → Fin (degree axis + 1)

private def tensorWeight {n : Nat} (degree : Fin n → Nat) (index : TensorIndex degree) (t : Fin n → ℝ) :
    ℝ :=
  ∏ axis, basis (degree axis) (index axis) (t axis)

private theorem tensorWeight_nonnegative {n : Nat} (degree : Fin n → Nat)
    (index : TensorIndex degree) (t : Fin n → ℝ) (unit : ∀ axis, 0 ≤ t axis ∧ t axis ≤ 1) :
    0 ≤ tensorWeight degree index t := by
  unfold tensorWeight
  apply Finset.prod_nonneg
  intro axis _
  exact basis_nonnegative (degree axis) (index axis) (unit axis)

private theorem tensorWeight_partition {n : Nat} (degree : Fin n → Nat) (t : Fin n → ℝ) :
    (∑ index : TensorIndex degree, tensorWeight degree index t) = 1 := by
  unfold tensorWeight
  rw [← Fintype.prod_sum (fun (axis : Fin n) (index : Fin (degree axis + 1)) =>
    basis (degree axis) index (t axis))]
  simp only [basis_partition, Finset.prod_const_one]

/-- The tensor control is a sum of products of the very factors used in the
native recursive evaluator. The term roster need not have distinct powers. -/
def tensorControl {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (lo hi : Fin n → ℚ) (coefficient : Term → ℚ)
    (powers : Term → Fin n → Nat) (index : TensorIndex degree) : ℚ :=
  ∑ term, coefficient term *
    ∏ axis, controlFactor (degree axis) (index axis) (powers term axis) (lo axis) (hi axis)

def evaluatePolynomial {n : Nat} {Term : Type*} [Fintype Term]
    (coefficient : Term → ℚ) (powers : Term → Fin n → Nat) (point : Fin n → ℝ) : ℝ :=
  ∑ term, (coefficient term : ℝ) * ∏ axis, (point axis) ^ (powers term axis)

private theorem tensorExpansion {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (lo hi : Fin n → ℚ) (coefficient : Term → ℚ)
    (powers : Term → Fin n → Nat) (t : Fin n → ℝ)
    (validPower : ∀ term axis, powers term axis ≤ degree axis)
    (validDegree : ∀ axis, degree axis ≤ 4) :
    (∑ index : TensorIndex degree, tensorWeight degree index t *
      (tensorControl degree lo hi coefficient powers index : ℝ)) =
      evaluatePolynomial coefficient powers (fun axis =>
        (lo axis : ℝ) + (↑(hi axis) - ↑(lo axis)) * t axis) := by
  simp only [tensorWeight, tensorControl, evaluatePolynomial, Rat.cast_sum, Rat.cast_prod, Rat.cast_mul,
    castControlFactor]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro term _
  calc
    _ = (coefficient term : ℝ) * (∑ index : TensorIndex degree,
        ∏ axis, basis (degree axis) (index axis) (t axis) *
          controlFactor (degree axis) (index axis) (powers term axis) (lo axis : ℝ) (hi axis : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro index _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [← Fintype.prod_sum (fun (axis : Fin n) (index : Fin (degree axis + 1)) =>
        basis (degree axis) index (t axis) *
          controlFactor (degree axis) index (powers term axis) (lo axis : ℝ) (hi axis : ℝ))]
      refine congrArg (fun value : ℝ => (coefficient term : ℝ) * value) ?_
      apply Finset.prod_congr rfl
      intro axis _
      exact controlFactor_expansion (degree axis) (powers term axis)
        (validPower term axis) (validDegree axis) (lo axis) (hi axis) (t axis)

private theorem normalizedCoordinate {lo hi point : ℝ} (inside : lo ≤ point ∧ point ≤ hi) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ lo + (hi - lo) * t = point := by
  rcases eq_or_lt_of_le (inside.1.trans inside.2) with collapsed | wide
  · have same : point = lo := le_antisymm (inside.2.trans_eq collapsed.symm) inside.1
    refine ⟨0, le_refl _, zero_le_one, ?_⟩
    simp [same]
  · have width : 0 < hi - lo := sub_pos.mpr wide
    refine ⟨(point - lo) / (hi - lo), div_nonneg (sub_nonneg.mpr inside.1) width.le, ?_, ?_⟩
    · exact (div_le_iff₀ width).2 (by simpa only [one_mul] using sub_le_sub_right inside.2 lo)
    · field_simp [ne_of_gt width] <;> ring

/-- If rational endpoints enclose all computed tensor controls on this box,
they enclose the real polynomial on the whole closed physical box. -/
theorem tensorBox_range {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (lo hi : Fin n → ℚ) (coefficient : Term → ℚ)
    (powers : Term → Fin n → Nat) (point : Fin n → ℝ) (lower upper : ℚ)
    (validPower : ∀ term axis, powers term axis ≤ degree axis)
    (validDegree : ∀ axis, degree axis ≤ 4)
    (inside : ∀ axis, (lo axis : ℝ) ≤ point axis ∧ point axis ≤ (hi axis : ℝ))
    (bounded : ∀ index, lower ≤ tensorControl degree lo hi coefficient powers index ∧
      tensorControl degree lo hi coefficient powers index ≤ upper) :
    (lower : ℝ) ≤ evaluatePolynomial coefficient powers point ∧
      evaluatePolynomial coefficient powers point ≤ (upper : ℝ) := by
  let t : Fin n → ℝ := fun axis => Classical.choose (normalizedCoordinate (inside axis))
  have properties (axis : Fin n) : 0 ≤ t axis ∧ t axis ≤ 1 ∧
      (lo axis : ℝ) + (↑(hi axis) - ↑(lo axis)) * t axis = point axis :=
    Classical.choose_spec (normalizedCoordinate (inside axis))
  have unit (axis : Fin n) : 0 ≤ t axis ∧ t axis ≤ 1 :=
    ⟨(properties axis).1, (properties axis).2.1⟩
  have coordinate : (fun axis => (lo axis : ℝ) + (↑(hi axis) - ↑(lo axis)) * t axis) = point :=
    funext fun axis => (properties axis).2.2
  have expand := tensorExpansion degree lo hi coefficient powers t validPower validDegree
  rw [coordinate] at expand
  rw [← expand]
  constructor
  · calc
      (lower : ℝ) = ∑ index : TensorIndex degree, tensorWeight degree index t * (lower : ℝ) := by
        rw [← Finset.sum_mul, tensorWeight_partition, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro index _
        exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (bounded index).1)
          (tensorWeight_nonnegative degree index t unit)
  · calc
      _ ≤ ∑ index : TensorIndex degree, tensorWeight degree index t * (upper : ℝ) := by
        apply Finset.sum_le_sum
        intro index _
        exact mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (bounded index).2)
          (tensorWeight_nonnegative degree index t unit)
      _ = (upper : ℝ) := by rw [← Finset.sum_mul, tensorWeight_partition, one_mul]

/-- Each point of a closed box belongs to one of its two closed children.
Points on the shared face belong to both children. -/
theorem insideBisection {n : Nat} (lo hi : Fin n → ℚ) (axis : Fin n) (point : Fin n → ℝ)
    (inside : ∀ i, (lo i : ℝ) ≤ point i ∧ point i ≤ (hi i : ℝ)) :
    (∀ i, (lo i : ℝ) ≤ point i ∧ point i ≤ (Function.update hi axis (dyadicMidpoint lo hi axis) i : ℝ)) ∨
    (∀ i, (Function.update lo axis (dyadicMidpoint lo hi axis) i : ℝ) ≤ point i ∧ point i ≤ (hi i : ℝ)) := by
  rcases le_total (point axis) (dyadicMidpoint lo hi axis : ℝ) with before | after
  · left
    intro i
    refine ⟨(inside i).1, ?_⟩
    by_cases same : i = axis
    · subst i
      simpa only [Function.update_self] using before
    · simpa only [Function.update_of_ne same] using (inside i).2
  · right
    intro i
    refine ⟨?_, (inside i).2⟩
    by_cases same : i = axis
    · subst i
      simpa only [Function.update_self] using after
    · simpa only [Function.update_of_ne same] using (inside i).1

/-- Each leaf reports bounds on every tensor control on its exact child box.
Each internal node records the hull of its two children. -/
inductive DyadicControlCover {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (coefficient : Term → ℚ) (powers : Term → Fin n → Nat) :
    (Fin n → ℚ) → (Fin n → ℚ) → ℚ → ℚ → Prop
  | leaf (lo hi : Fin n → ℚ) (lower upper : ℚ)
      (bounded : ∀ index, lower ≤ tensorControl degree lo hi coefficient powers index ∧
        tensorControl degree lo hi coefficient powers index ≤ upper) :
      DyadicControlCover degree coefficient powers lo hi lower upper
  | bisect (lo hi : Fin n → ℚ) (axis : Fin n) (lowerLeft upperLeft lowerRight upperRight : ℚ)
      (left : DyadicControlCover degree coefficient powers lo
        (Function.update hi axis (dyadicMidpoint lo hi axis)) lowerLeft upperLeft)
      (right : DyadicControlCover degree coefficient powers
        (Function.update lo axis (dyadicMidpoint lo hi axis)) hi lowerRight upperRight) :
      DyadicControlCover degree coefficient powers lo hi (min lowerLeft lowerRight) (max upperLeft upperRight)

private theorem scaleIndexedTerms {n m : Nat}
    (degree : Fin (n + 1) → Nat) (lo hi : Fin (n + 1) → ℚ) (coefficient : Fin m → ℚ)
    (powers : Fin m → Fin (n + 1) → Nat) (index : TensorIndex degree)
    (valid : ∀ term axis, powers term axis ≤ degree axis) :
    controlTerms? (controlRow (degree 0) (lo 0, hi 0) (index 0)) (tensorTerms coefficient powers) =
      some (tensorTerms (fun term => coefficient term *
        controlFactor (degree 0) (index 0) (powers term 0) (lo 0) (hi 0))
        (fun term axis => powers term axis.succ)) := by
  let input := fun term : Fin m => (List.ofFn (powers term), coefficient term)
  let scaled := fun term : Fin m =>
    (List.ofFn (fun axis : Fin n => powers term axis.succ),
      coefficient term * controlFactor (degree 0) (index 0) (powers term 0) (lo 0) (hi 0))
  let row := controlRow (degree 0) (lo 0, hi 0) (index 0)
  change (List.ofFn input).mapM (applyControl? row) = some (List.ofFn scaled)
  have element : applyControl? row ∘ input = fun term => some (scaled term) := by
    funext term
    have width : powers term 0 < degree 0 + 1 := Nat.lt_succ_of_le (valid term 0)
    simp [input, scaled, row, Function.comp_def, List.ofFn_succ, applyControl?, controlRow, Array.getElem?_ofFn, width]
  rw [List.ofFn_eq_map (f := input), List.mapM_map, element]
  simpa only [List.ofFn_eq_map] using (List.mapM_pure (m := Option)
    (l := List.finRange m) (f := scaled))

/-- Every analytic tensor index is present in the exact generated tables.
Following its row at each coordinate multiplies each original term by that
coordinate's control contribution and sums only after the last coordinate. -/
theorem tensorControl_path {n m : Nat}
    (degree : Fin n → Nat) (lo hi : Fin n → ℚ) (coefficient : Fin m → ℚ)
    (powers : Fin m → Fin n → Nat) (index : TensorIndex degree)
    (valid : ∀ term axis, powers term axis ≤ degree axis) :
    TensorControlValue (tensorTables degree lo hi) (tensorTerms coefficient powers)
      (tensorControl degree lo hi coefficient powers index) := by
  induction n generalizing coefficient with
  | zero =>
    have value : tensorControl degree lo hi coefficient powers index =
        ((tensorTerms coefficient powers).map Prod.snd).sum := by
      simp [tensorControl, tensorTerms, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [value]
    simpa [tensorTables] using TensorControlValue.leaf (tensorTerms coefficient powers)
  | succ n ih =>
    let localCoefficient := fun term => coefficient term *
      controlFactor (degree 0) (index 0) (powers term 0) (lo 0) (hi 0)
    let row := controlRow (degree 0) (lo 0, hi 0) (index 0)
    let tailDegree := fun axis : Fin n => degree axis.succ
    let tailLo := fun axis : Fin n => lo axis.succ
    let tailHi := fun axis : Fin n => hi axis.succ
    let tailPowers := fun term (axis : Fin n) => powers term axis.succ
    let tailIndex : TensorIndex tailDegree := fun axis => index axis.succ
    have present : row ∈ List.ofFn (controlRow (degree 0) (lo 0, hi 0)) :=
      List.mem_ofFn.mpr ⟨index 0, rfl⟩
    have scaled : controlTerms? row (tensorTerms coefficient powers) =
        some (tensorTerms localCoefficient tailPowers) :=
      scaleIndexedTerms degree lo hi coefficient powers index valid
    have tail := ih (degree := tailDegree) (lo := tailLo) (hi := tailHi)
      (coefficient := localCoefficient) (powers := tailPowers) (index := tailIndex)
      (fun term axis => valid term axis.succ)
    have value : tensorControl degree lo hi coefficient powers index =
        tensorControl tailDegree tailLo tailHi localCoefficient tailPowers tailIndex := by
      unfold tensorControl
      apply Finset.sum_congr rfl
      intro term _
      rw [Fin.prod_univ_succ]
      simp only [localCoefficient, tailDegree, tailLo, tailHi, tailPowers, tailIndex, mul_assoc]
    rw [value]
    simpa only [tensorTables, List.ofFn_succ] using TensorControlValue.branch row present scaled tail

/-- An accepted recursive hull supplies the leaf bound once each tensor index
is related to its table path over the same dense input terms. -/
theorem evaluatedControlLeaf {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (lo hi : Fin n → ℚ) (coefficient : Term → ℚ)
    (powers : Term → Fin n → Nat) (axes : List (List (Array ℚ))) (input : List DenseTerm)
    (lower upper : ℚ)
    (aligned : ∀ index, TensorControlValue axes input (tensorControl degree lo hi coefficient powers index))
    (accepted : tensorBounds? axes input = some (lower, upper)) :
    DyadicControlCover degree coefficient powers lo hi lower upper := by
  apply DyadicControlCover.leaf
  intro index
  exact tensorBounds_enclosesControl (aligned index) accepted

/-- A certified dyadic control cover encloses the polynomial on the entire
original physical parameter box, including all subdivision faces. -/
theorem dyadicCover_range {n : Nat} {Term : Type*} [Fintype Term]
    (degree : Fin n → Nat) (coefficient : Term → ℚ) (powers : Term → Fin n → Nat)
    (point : Fin n → ℝ)
    (validPower : ∀ term axis, powers term axis ≤ degree axis)
    (validDegree : ∀ axis, degree axis ≤ 4)
    {lo hi : Fin n → ℚ} {lower upper : ℚ}
    (checked : DyadicControlCover degree coefficient powers lo hi lower upper)
    (inside : ∀ i, (lo i : ℝ) ≤ point i ∧ point i ≤ (hi i : ℝ)) :
    (lower : ℝ) ≤ evaluatePolynomial coefficient powers point ∧
      evaluatePolynomial coefficient powers point ≤ (upper : ℝ) := by
  induction checked with
  | leaf lo hi lower upper bounded =>
    exact tensorBox_range degree lo hi coefficient powers point lower upper validPower validDegree inside bounded
  | bisect lo hi axis lowerLeft upperLeft lowerRight upperRight _left _right leftIH rightIH =>
    rcases insideBisection lo hi axis point inside with inLeft | inRight
    · have leaf := leftIH inLeft
      exact ⟨(Rat.cast_le.mpr (min_le_left lowerLeft lowerRight)).trans leaf.1,
        leaf.2.trans (Rat.cast_le.mpr (le_max_left upperLeft upperRight))⟩
    · have leaf := rightIH inRight
      exact ⟨(Rat.cast_le.mpr (min_le_right lowerLeft lowerRight)).trans leaf.1,
        leaf.2.trans (Rat.cast_le.mpr (le_max_right upperLeft upperRight))⟩

/-- A successful evaluation of the actual dyadic program produces a cover
whose leaves bound every control generated from the same indexed terms. -/
theorem dyadicBounds_cover {n m : Nat}
    (degree : Fin n → Nat) (coefficient : Fin m → ℚ) (powers : Fin m → Fin n → Nat)
    (splitAxes : List (Fin n)) (fuel position : Nat) (lo hi : Fin n → ℚ)
    (valid : ∀ term axis, powers term axis ≤ degree axis)
    {result : ℚ × ℚ}
    (accepted : dyadicBounds? degree (tensorTerms coefficient powers) splitAxes fuel position lo hi = some result) :
    DyadicControlCover degree coefficient powers lo hi result.1 result.2 := by
  induction fuel generalizing position lo hi result with
  | zero =>
    cases result with
    | mk lower upper =>
      apply evaluatedControlLeaf degree lo hi coefficient powers (tensorTables degree lo hi)
        (tensorTerms coefficient powers) lower upper
      · intro index
        exact tensorControl_path degree lo hi coefficient powers index valid
      · exact accepted
  | succ fuel ih =>
    rw [dyadicBounds?] at accepted
    obtain ⟨axis, _, children⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨left, leftResult, remaining⟩ := Option.bind_eq_some_iff.mp children
    obtain ⟨right, rightResult, finish⟩ := Option.bind_eq_some_iff.mp remaining
    have leftCover := ih (position := position + 1) (lo := lo)
      (hi := Function.update hi axis (dyadicMidpoint lo hi axis)) leftResult
    have rightCover := ih (position := position + 1) (lo := Function.update lo axis (dyadicMidpoint lo hi axis))
      (hi := hi) rightResult
    have enclosure : (min left.1 right.1, max left.2 right.2) = result := Option.some.inj finish
    rw [← enclosure]
    exact DyadicControlCover.bisect lo hi axis left.1 left.2 right.1 right.2 leftCover rightCover

/-- Connect the accepted rational dyadic result to the real polynomial over
the whole registered physical box. -/
theorem dyadicBounds_range {n m : Nat}
    (degree : Fin n → Nat) (coefficient : Fin m → ℚ) (powers : Fin m → Fin n → Nat)
    (splitAxes : List (Fin n)) (fuel position : Nat) (lo hi : Fin n → ℚ)
    (point : Fin n → ℝ) (validPower : ∀ term axis, powers term axis ≤ degree axis)
    (validDegree : ∀ axis, degree axis ≤ 4)
    (inside : ∀ i, (lo i : ℝ) ≤ point i ∧ point i ≤ (hi i : ℝ))
    {result : ℚ × ℚ}
    (accepted : dyadicBounds? degree (tensorTerms coefficient powers) splitAxes fuel position lo hi = some result) :
    (result.1 : ℝ) ≤ evaluatePolynomial coefficient powers point ∧
      evaluatePolynomial coefficient powers point ≤ (result.2 : ℝ) := by
  exact dyadicCover_range degree coefficient powers point validPower validDegree
    (dyadicBounds_cover degree coefficient powers splitAxes fuel position lo hi validPower accepted) inside

private theorem foldMaximum_ge_base {A : Type*} (weight : A → Nat) (terms : List A) (base : Nat) :
    base ≤ terms.foldl (fun maximum term => max maximum (weight term)) base := by
  induction terms generalizing base with
  | nil => exact le_rfl
  | cons first rest ih =>
    exact (le_max_left base (weight first)).trans (ih (max base (weight first)))

private theorem foldMaximum_ge_term {A : Type*} (weight : A → Nat) (terms : List A) (base : Nat)
    {term : A} (present : term ∈ terms) :
    weight term ≤ terms.foldl (fun maximum row => max maximum (weight row)) base := by
  induction terms generalizing base with
  | nil => simp at present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with equal | later
    · subst term
      exact (le_max_right base (weight first)).trans
        (foldMaximum_ge_base weight rest (max base (weight first)))
    · exact ih (max base (weight first)) later

private theorem power_le_prepared_degree (input : PreparedTensor) (term : Fin input.terms.size)
    (axis : Fin input.axes.size) : input.power term axis ≤ input.degrees axis := by
  have cached : input.degrees axis = input.degree axis := by
    simp only [PreparedTensor.degrees, Array.getElem_ofFn, Fin.eta]
  rw [cached]
  exact foldMaximum_ge_term (fun row => input.axisPower axis row.1) input.terms.toList 0
    (Array.getElem_mem_toList term.isLt)

def PreparedInside (input : PreparedTensor) (point : String → ℝ) : Prop :=
  ∀ axis : Fin input.axes.size, (input.lo axis : ℝ) ≤ point input.axes[axis.val].1 ∧
    point input.axes[axis.val].1 ≤ (input.hi axis : ℝ)

def evaluatePrepared (input : PreparedTensor) (point : String → ℝ) : ℝ :=
  evaluatePolynomial input.coefficient input.power (fun axis => point input.axes[axis.val].1)

/-- The nonlinear evaluator checks the maximum degree and constructs the
dense terms and subdivision from the same prepared sparse data. -/
theorem preparedTensor_range (input : PreparedTensor) (depth : Nat) (point : String → ℝ)
    {result : ℚ × ℚ} (accepted : input.run depth = some result) (inside : PreparedInside input point) :
    (result.1 : ℝ) ≤ evaluatePrepared input point ∧ evaluatePrepared input point ≤ (result.2 : ℝ) := by
  unfold PreparedTensor.run at accepted
  by_cases format : input.withinWireDegree input.degrees = true
  · have validDegree (axis : Fin input.axes.size) : input.degrees axis ≤ 4 := by
      have registered : (List.finRange input.axes.size).all (fun i => decide (input.degrees i ≤ 4)) = true := format
      have passed := List.all_eq_true.mp registered axis (List.mem_finRange axis)
      exact of_decide_eq_true passed
    simp [format] at accepted
    exact dyadicBounds_range input.degrees input.coefficient input.power (input.splitAxes input.degrees)
      (if (input.splitAxes input.degrees).isEmpty then 0 else depth) 0 input.lo input.hi
      (fun axis => point input.axes[axis.val].1) (power_le_prepared_degree input) validDegree inside
      (by simpa using accepted)
  · simp [format] at accepted

private theorem mapM_source {A B : Type} (f : A → Option B) (inputs : List A)
    {outputs : List B} (computed : inputs.mapM f = some outputs) {output : B} (present : output ∈ outputs) :
    ∃ input ∈ inputs, f input = some output := by
  induction inputs generalizing outputs with
  | nil =>
    have empty : outputs = [] := by simpa using computed.symm
    simp [empty] at present
  | cons first rest ih =>
    rw [List.mapM_cons] at computed
    cases head : f first with
    | none => simp [head] at computed
    | some value =>
      cases tail : rest.mapM f with
      | none => simp [head, tail] at computed
      | some values =>
        have same : outputs = value :: values := by simpa [head, tail] using computed.symm
        subst outputs
        rcases List.mem_cons.mp present with equal | later
        · subst output
          exact ⟨first, by simp, head⟩
        · obtain ⟨input, found, issued⟩ := ih tail later
          exact ⟨input, by simp [found], issued⟩

/-- Preparation keeps the active sparse terms and takes each indexed box
interval from the same original named coordinate. -/
theorem prepareTensor_originals (box : ParameterBox) (form : Polynomial)
    (input : PreparedTensor) (built : prepareTensor? box form = some input) :
    input.terms.toList = form ∧ ∀ axis : Fin input.axes.size,
      box.lookup input.axes[axis.val].1 = some (input.lo axis, input.hi axis) := by
  unfold prepareTensor? at built
  obtain ⟨axes, selected, returned⟩ := Option.bind_eq_some_iff.mp built
  have same : PreparedTensor.mk axes.toArray form.toArray = input := Option.some.inj returned
  subst input
  constructor
  · simp
  · intro axis
    let row := axes.toArray[axis.val]'axis.isLt
    have member : row ∈ axes := by
      simpa only [List.toList_toArray] using (Array.getElem_mem_toList (xs := axes.toArray) axis.isLt)
    obtain ⟨name, _, selectedRow⟩ := mapM_source _ _ selected member
    obtain ⟨band, fromOriginal, issued⟩ := Option.bind_eq_some_iff.mp selectedRow
    have origin : (name, band) = row := Option.some.inj issued
    change box.lookup row.1 = some (row.2.1, row.2.2)
    rw [← origin]
    exact fromOriginal

private theorem mapM_preservesFirst {A B : Type} (f : A → Option (A × B))
    (first : ∀ a b, f a = some b → b.1 = a) (names : List A) {rows : List (A × B)}
    (selected : names.mapM f = some rows) : rows.map Prod.fst = names := by
  induction names generalizing rows with
  | nil =>
    have empty : rows = [] := by simpa using selected.symm
    simp [empty]
  | cons name rest ih =>
    rw [List.mapM_cons] at selected
    obtain ⟨head, found, tail⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨other, remaining, issued⟩ := Option.bind_eq_some_iff.mp tail
    have exactRows : head :: other = rows := Option.some.inj issued
    rw [← exactRows, List.map_cons, first name head found, ih remaining]

/-- The prepared axis labels are the canonical roster of the active terms. -/
theorem prepareTensor_labels (box : ParameterBox) (form : Polynomial)
    (input : PreparedTensor) (built : prepareTensor? box form = some input) :
    input.axes.toList.map Prod.fst = tensorNames form := by
  unfold prepareTensor? at built
  obtain ⟨axes, lookup, returned⟩ := Option.bind_eq_some_iff.mp built
  have same : PreparedTensor.mk axes.toArray form.toArray = input := Option.some.inj returned
  subst input
  change axes.map Prod.fst = tensorNames form
  apply mapM_preservesFirst _ _ (tensorNames form) lookup
  intro name row found
  obtain ⟨band, _, issued⟩ := Option.bind_eq_some_iff.mp found
  have exactRow : (name, band) = row := Option.some.inj issued
  rw [← exactRow]

def OriginalInside (box : ParameterBox) (point : String → ℝ) : Prop :=
  ∀ name band, box.lookup name = some band → (band.1 : ℝ) ≤ point name ∧ point name ≤ (band.2 : ℝ)

/-- Recover the actual tensor and its enclosure from the nonlinear dispatch.
The real parameter point ranges over the original named physical box. -/
theorem bounds_nonlinear_range (box : ParameterBox) (form : Polynomial) (depth : Nat)
    (point : String → ℝ) {result : ℚ × ℚ} (nonlinear : affineForm (nonzeroTerms form) = false)
    (inside : OriginalInside box point) (accepted : bounds? box form depth = some result) :
    ∃ input, prepareTensor? box (nonzeroTerms form) = some input ∧
      input.terms.toList = nonzeroTerms form ∧
      (result.1 : ℝ) ≤ evaluatePrepared input point ∧ evaluatePrepared input point ≤ (result.2 : ℝ) := by
  have tensorAccepted : nonlinearBounds? box (nonzeroTerms form) depth = some result := by
    simpa [bounds?, nonlinear] using accepted
  obtain ⟨input, built, evaluated⟩ := Option.bind_eq_some_iff.mp tensorAccepted
  obtain ⟨terms, coordinates⟩ := prepareTensor_originals box (nonzeroTerms form) input built
  refine ⟨input, built, terms, preparedTensor_range input depth point evaluated ?_⟩
  intro axis
  exact inside input.axes[axis.val].1 (input.lo axis, input.hi axis) (coordinates axis)

#print axioms castControlFactor
#print axioms controlFactor_expansion
#print axioms unitPolynomial_abs_le
#print axioms tensorBox_range
#print axioms evaluatedControlLeaf
#print axioms tensorControl_path
#print axioms dyadicCover_range
#print axioms dyadicBounds_cover
#print axioms dyadicBounds_range
#print axioms prepareTensor_originals
#print axioms prepareTensor_labels
#print axioms bounds_nonlinear_range
end
end SciCert.FEM.SpacetimeBernsteinSoundness
