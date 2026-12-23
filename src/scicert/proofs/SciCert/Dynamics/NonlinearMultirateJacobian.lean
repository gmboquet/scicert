import SciCert.Dynamics.NonlinearMultirateEndpointSource
import SciCert.UQ.CoupledDissipation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interval Jacobian for the original sparse multirate model. The diagonal
retains its signed upper endpoint. Only off-diagonal entries use absolute
values, with the original state scales on both sides of each coupling. -/
namespace SciCert.Dynamics.NonlinearMultirateJacobian

open SciCert.Dynamics.NonlinearMultirateEndpointSource (Band Model State Term)
open scoped BigOperators

private def addBand (a b : Band) : Band := (a.1 + b.1, a.2 + b.2)

private def multiplyBand (a b : Band) : Band :=
  (min (min (a.1 * b.1) (a.2 * b.1)) (min (a.1 * b.2) (a.2 * b.2)),
    max (max (a.1 * b.1) (a.2 * b.1)) (max (a.1 * b.2) (a.2 * b.2)))

private def powerBand (band : Band) (power : Nat) : Band :=
  if power = 0 then (1, 1) else
    let left := band.1 ^ power
    let right := band.2 ^ power
    let lower := if power % 2 = 0 ∧ band.1 ≤ 0 ∧ 0 ≤ band.2 then 0 else min left right
    (lower, max left right)

def exponent {n : Nat} (term : Term) (axis : Fin n) : Nat :=
  (term.powers[axis.val]?).getD 0

private def derivativeExponent {n : Nat} (term : Term) (differentiate axis : Fin n) : Nat :=
  exponent term axis - (if axis = differentiate then 1 else 0)

private def termDerivativeBand {n : Nat} (states : Fin n → State) (term : Term) (axis : Fin n) : Band :=
  let coefficient := term.coefficient * (exponent term axis : ℚ)
  (List.ofFn fun j => powerBand (states j).domain (derivativeExponent term axis j)).foldl
    multiplyBand (coefficient, coefficient)

def derivativeBand {n : Nat} (states : Fin n → State) (equation : List Term) (axis : Fin n) : Band :=
  equation.foldr (fun term sum => addBand (termDerivativeBand states term axis) sum) (0, 0)

def rowUpper {n : Nat} (states : Fin n → State) (equation : List Term) (row : Fin n) : Rat :=
  (derivativeBand states equation row).2 +
    ∑ column ∈ Finset.univ.erase row,
      let band := derivativeBand states equation column
      max |band.1| |band.2| * (states column).scale / (states row).scale

structure StabilityData (model : Model) where
  equationCount : model.equations.length = model.states.length
  positiveScales : model.states.all (fun state => decide (0 < state.scale)) = true

def StabilityData.state {model : Model} (_ : StabilityData model) (i : Fin model.states.length) : State :=
  model.states[i]

def StabilityData.equation {model : Model} (source : StabilityData model) (i : Fin model.states.length) : List Term :=
  model.equations[i.val]'(by rw [source.equationCount]; exact i.isLt)

def StabilityData.upper {model : Model} (source : StabilityData model) (first : Fin model.states.length) : Rat :=
  let bound := fun row => rowUpper source.state (source.equation row) row
  (List.ofFn bound).foldl max (bound first)

structure CheckedStability (model : Model) where
  source : StabilityData model
  first : Fin model.states.length

def CheckedStability.upper {model : Model} (checked : CheckedStability model) : Rat :=
  checked.source.upper checked.first

def checkedStability? (model : Model) : Option (CheckedStability model) := do
  if nonempty : 0 < model.states.length then
    if same : model.equations.length = model.states.length then
      if positive : model.states.all (fun state => decide (0 < state.scale)) = true then
        some ⟨⟨same, positive⟩, ⟨0, nonempty⟩⟩
      else none
    else none
  else none

noncomputable section

private def InBand (band : Band) (value : ℝ) : Prop :=
  (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)

def Inside {n : Nat} (states : Fin n → State) (point : Fin n → ℝ) : Prop :=
  ∀ axis, InBand (states axis).domain (point axis)

private theorem addBand_contains {a b : Band} {x y : ℝ} (hx : InBand a x) (hy : InBand b y) :
    InBand (addBand a b) (x + y) := by
  exact ⟨by simpa only [addBand, Rat.cast_add] using add_le_add hx.1 hy.1,
    by simpa only [addBand, Rat.cast_add] using add_le_add hx.2 hy.2⟩

private theorem scale_between (coefficient : ℝ) {lower upper point : ℝ} (lo : lower ≤ point) (hi : point ≤ upper) :
    min (coefficient * lower) (coefficient * upper) ≤ coefficient * point ∧
      coefficient * point ≤ max (coefficient * lower) (coefficient * upper) := by
  by_cases sign : 0 ≤ coefficient
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo sign),
      (mul_le_mul_of_nonneg_left hi sign).trans (le_max_right _ _)⟩
  · have negative := le_of_not_ge sign
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi negative),
      (mul_le_mul_of_nonpos_left lo negative).trans (le_max_left _ _)⟩

private theorem multiplyBand_contains {a b : Band} {x y : ℝ} (hx : InBand a x) (hy : InBand b y) :
    InBand (multiplyBand a b) (x * y) := by
  have x1 := scale_between (b.1 : ℝ) hx.1 hx.2
  have x2 := scale_between (b.2 : ℝ) hx.1 hx.2
  have yx := scale_between x hy.1 hy.2
  rw [mul_comm x (b.1 : ℝ), mul_comm x (b.2 : ℝ)] at yx
  have lower := (min_le_min x1.1 x2.1).trans yx.1
  have upper := yx.2.trans (max_le_max x1.2 x2.2)
  exact ⟨by simpa only [multiplyBand, Rat.cast_min, Rat.cast_mul, mul_comm] using lower,
    by simpa only [multiplyBand, Rat.cast_max, Rat.cast_mul, mul_comm] using upper⟩

private theorem powerBand_contains {band : Band} {value : ℝ} (inside : InBand band value) (power : Nat) :
    InBand (powerBand band power) (value ^ power) := by
  by_cases zero : power = 0
  · subst power
    simp [powerBand, InBand]
  by_cases parity : power % 2 = 0
  · have even := Nat.even_iff.mpr parity
    have absolute : |value| ≤ max |(band.1 : ℝ)| |(band.2 : ℝ)| := by
      apply abs_le.mpr
      constructor
      · exact (neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le (band.1 : ℝ)).trans inside.1)
      · exact inside.2.trans ((le_abs_self (band.2 : ℝ)).trans (le_max_right _ _))
    have upper : value ^ power ≤ max ((band.1 : ℝ) ^ power) ((band.2 : ℝ) ^ power) := by
      rw [← even.pow_abs value]
      rcases le_total |(band.1 : ℝ)| |(band.2 : ℝ)| with order | order
      · rw [max_eq_right order] at absolute
        exact (pow_le_pow_left₀ (abs_nonneg _) absolute power).trans (by rw [even.pow_abs]; exact le_max_right _ _)
      · rw [max_eq_left order] at absolute
        exact (pow_le_pow_left₀ (abs_nonneg _) absolute power).trans (by rw [even.pow_abs]; exact le_max_left _ _)
    by_cases spans : band.1 ≤ 0 ∧ 0 ≤ band.2
    · simpa only [InBand, powerBand, if_neg zero, parity, true_and, if_pos spans, Rat.cast_zero, Rat.cast_max, Rat.cast_pow]
        using And.intro (even.pow_nonneg value) upper
    · have lower : min ((band.1 : ℝ) ^ power) ((band.2 : ℝ) ^ power) ≤ value ^ power := by
        by_cases startsNegative : band.1 ≤ 0
        · have finishQ : band.2 ≤ 0 := le_of_not_ge (fun ends => spans ⟨startsNegative, ends⟩)
          have finish : (band.2 : ℝ) ≤ 0 := by exact_mod_cast finishQ
          have nonpositive := inside.2.trans finish
          have order : |(band.2 : ℝ)| ≤ |value| := by
            simpa only [abs_of_nonpos finish, abs_of_nonpos nonpositive] using neg_le_neg inside.2
          have below := pow_le_pow_left₀ (abs_nonneg (band.2 : ℝ)) order power
          exact (min_le_right _ _).trans (by simpa only [even.pow_abs] using below)
        · have start : (0 : ℝ) ≤ band.1 := by exact_mod_cast le_of_not_ge startsNegative
          exact (min_le_left _ _).trans (pow_le_pow_left₀ start inside.1 power)
      simpa only [InBand, powerBand, if_neg zero, parity, true_and, if_neg spans, Rat.cast_min, Rat.cast_max, Rat.cast_pow]
        using And.intro lower upper
  · have odd : Odd power := Nat.not_even_iff_odd.mp (fun even => parity (Nat.even_iff.mp even))
    have lower := (min_le_left ((band.1 : ℝ) ^ power) ((band.2 : ℝ) ^ power)).trans (odd.pow_le_pow.mpr inside.1)
    have upper := (odd.pow_le_pow.mpr inside.2).trans (le_max_right ((band.1 : ℝ) ^ power) ((band.2 : ℝ) ^ power))
    simpa only [InBand, powerBand, if_neg zero, parity, false_and, if_false, Rat.cast_min, Rat.cast_max, Rat.cast_pow]
      using And.intro lower upper

def «partial» {n : Nat} (equation : List Term) (axis : Fin n) (point : Fin n → ℝ) : ℝ :=
  (equation.map fun term => (term.coefficient : ℝ) * (exponent term axis : ℝ) *
    ∏ j, point j ^ derivativeExponent term axis j).sum

def fieldValue {n : Nat} (equation : List Term) (point : Fin n → ℝ) : ℝ :=
  (equation.map fun term => (term.coefficient : ℝ) * ∏ j, point j ^ exponent term j).sum

private theorem termAlong_hasDerivAt {n : Nat} (term : Term) (origin direction : Fin n → ℝ) (time : ℝ) :
    let point := fun j => origin j + time * direction j
    HasDerivAt (fun elapsed => (term.coefficient : ℝ) * ∏ j, (origin j + elapsed * direction j) ^ exponent term j)
      (∑ j, (term.coefficient : ℝ) * (exponent term j : ℝ) *
        (∏ k, point k ^ derivativeExponent term j k) * direction j) time := by
  let point := fun j => origin j + time * direction j
  have coordinates (j : Fin n) : HasDerivAt (fun elapsed => (origin j + elapsed * direction j) ^ exponent term j)
      ((exponent term j : ℝ) * point j ^ (exponent term j - 1) * direction j) time := by
    have affine : HasDerivAt (fun elapsed => origin j + elapsed * direction j) (direction j) time := by
      simpa using ((hasDerivAt_id time).mul_const (direction j)).const_add (origin j)
    exact affine.fun_pow _
  have derives : HasDerivAt (fun elapsed => (term.coefficient : ℝ) * ∏ j, (origin j + elapsed * direction j) ^ exponent term j)
      ((term.coefficient : ℝ) * ∑ j, (∏ k ∈ Finset.univ.erase j, point k ^ exponent term k) *
        ((exponent term j : ℝ) * point j ^ (exponent term j - 1) * direction j)) time := by
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun j _ => coordinates j)).const_mul (term.coefficient : ℝ)
  have split (j : Fin n) : (∏ k, point k ^ derivativeExponent term j k) =
      point j ^ (exponent term j - 1) * ∏ k ∈ Finset.univ.erase j, point k ^ exponent term k := by
    calc
      _ = point j ^ derivativeExponent term j j *
          ∏ k ∈ Finset.univ.erase j, point k ^ derivativeExponent term j k :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
      _ = _ := by
        simp only [derivativeExponent]
        congr 1
        apply Finset.prod_congr rfl
        intro k member
        simp [Finset.ne_of_mem_erase member]
  have exactDerivative : ((term.coefficient : ℝ) * ∑ j, (∏ k ∈ Finset.univ.erase j, point k ^ exponent term k) *
        ((exponent term j : ℝ) * point j ^ (exponent term j - 1) * direction j)) =
      ∑ j, (term.coefficient : ℝ) * (exponent term j : ℝ) *
        (∏ k, point k ^ derivativeExponent term j k) * direction j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [split]
    ring
  exact derives.congr_deriv exactDerivative

/-- The interval rows enclose the actual derivative of the original
polynomial field along any affine chord of the state box. -/
theorem fieldAlong_hasDerivAt {n : Nat} (equation : List Term) (origin direction : Fin n → ℝ) (time : ℝ) :
    HasDerivAt (fun elapsed => fieldValue equation (fun j => origin j + elapsed * direction j))
      (∑ j, «partial» equation j (fun k => origin k + time * direction k) * direction j) time := by
  induction equation with
  | nil => simpa [fieldValue, «partial»] using hasDerivAt_const time (0 : ℝ)
  | cons term rest ih =>
    simpa only [fieldValue, «partial», List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib] using
      (termAlong_hasDerivAt term origin direction time).add ih

private theorem product_fold_contains (inputs : List (Band × ℝ)) (initial : Band) (value : ℝ)
    (start : InBand initial value) (bounds : ∀ input ∈ inputs, InBand input.1 input.2) :
    InBand ((inputs.map Prod.fst).foldl multiplyBand initial) (value * (inputs.map Prod.snd).prod) := by
  induction inputs generalizing initial value with
  | nil => simpa using start
  | cons next tail ih =>
    have first := multiplyBand_contains start (bounds next List.mem_cons_self)
    have rest := ih _ _ first (fun input member => bounds input (List.mem_cons_of_mem _ member))
    simpa only [List.map_cons, List.foldl_cons, List.prod_cons, mul_assoc] using rest

private theorem termDerivativeBand_contains {n : Nat} (states : Fin n → State) (term : Term) (axis : Fin n)
    (point : Fin n → ℝ) (inside : Inside states point) :
    InBand (termDerivativeBand states term axis)
      ((term.coefficient : ℝ) * (exponent term axis : ℝ) * ∏ j, point j ^ derivativeExponent term axis j) := by
  let factors := List.ofFn fun j : Fin n =>
    (powerBand (states j).domain (derivativeExponent term axis j), point j ^ derivativeExponent term axis j)
  let factor := term.coefficient * (exponent term axis : ℚ)
  have bounded (input : Band × ℝ) (member : input ∈ factors) : InBand input.1 input.2 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    exact powerBand_contains (inside j) _
  have scalar : InBand (factor, factor) (factor : ℝ) := ⟨le_rfl, le_rfl⟩
  have computed := product_fold_contains factors (factor, factor) (factor : ℝ) scalar bounded
  simpa only [factors, List.map_ofFn, List.prod_ofFn, Function.comp_def, factor, Rat.cast_mul,
    Rat.cast_natCast, termDerivativeBand] using computed

theorem derivativeBand_contains {n : Nat} (states : Fin n → State) (equation : List Term) (axis : Fin n)
    (point : Fin n → ℝ) (inside : Inside states point) :
    InBand (derivativeBand states equation axis) («partial» equation axis point) := by
  induction equation with
  | nil => simp [derivativeBand, «partial», InBand]
  | cons term rest ih =>
    exact addBand_contains (termDerivativeBand_contains states term axis point inside) ih

theorem rowUpper_sound {n : Nat} (states : Fin n → State) (equation : List Term) (row : Fin n)
    (point : Fin n → ℝ) (inside : Inside states point) (positive : ∀ i, 0 < (states i).scale) :
    «partial» equation row point + (∑ col ∈ Finset.univ.erase row,
      |«partial» equation col point| * (states col).scale / (states row).scale) ≤
      (rowUpper states equation row : ℝ) := by
  have diagonal := (derivativeBand_contains states equation row point inside).2
  have offDiagonal (column : Fin n) : |«partial» equation column point| * (states column).scale / (states row).scale ≤
      (↑(max |(derivativeBand states equation column).1| |(derivativeBand states equation column).2| *
        (states column).scale / (states row).scale) : ℝ) := by
    let band := derivativeBand states equation column
    have enclosed := derivativeBand_contains states equation column point inside
    have magnitude : |«partial» equation column point| ≤ max |(band.1 : ℝ)| |(band.2 : ℝ)| := by
      apply abs_le.mpr
      exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans enclosed.1),
        enclosed.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    have divided := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right magnitude (Rat.cast_nonneg.mpr (positive column).le))
      (Rat.cast_nonneg.mpr (positive row).le)
    simpa only [band, Rat.cast_div, Rat.cast_mul, Rat.cast_max, Rat.cast_abs] using divided
  simpa only [rowUpper, Rat.cast_add, Rat.cast_sum] using
    add_le_add diagonal (Finset.sum_le_sum fun column _ => offDiagonal column)

private theorem foldMaximum_ge (values : List ℚ) (initial value : ℚ) (member : value ∈ values) :
    value ≤ values.foldl max initial := by
  have accumulator_le (rows : List ℚ) (base : ℚ) : base ≤ rows.foldl max base := by
    induction rows generalizing base with
    | nil => exact le_rfl
    | cons first rest ih => exact (le_max_left base first).trans (ih (max base first))
  induction values generalizing initial with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact (le_max_right _ _).trans (accumulator_le rest _)
    · exact ih (max initial first) later

theorem StabilityData.scale_positive {model : Model} (source : StabilityData model) (i : Fin model.states.length) :
    0 < (source.state i).scale :=
  of_decide_eq_true (List.all_eq_true.mp source.positiveScales _ (List.getElem_mem i.isLt))

theorem CheckedStability.row_sound {model : Model} (checked : CheckedStability model)
    (row : Fin model.states.length) (point : Fin model.states.length → ℝ) (inside : Inside checked.source.state point) :
    let equation := checked.source.equation row
    let scale := fun i => ((checked.source.state i).scale : ℝ)
    «partial» equation row point + (∑ col ∈ Finset.univ.erase row, |«partial» equation col point| * scale col / scale row) ≤
      (checked.upper : ℝ) := by
  apply (rowUpper_sound checked.source.state (checked.source.equation row) row point inside checked.source.scale_positive).trans
  have bounded : rowUpper checked.source.state (checked.source.equation row) row ≤ checked.upper := by
    unfold CheckedStability.upper StabilityData.upper
    apply foldMaximum_ge
    exact List.mem_ofFn.mpr ⟨row, rfl⟩
  exact_mod_cast bounded

private theorem chord_inside {n : Nat} (states : Fin n → State) (left right : Fin n → ℝ)
    (leftInside : Inside states left) (rightInside : Inside states right) {time : ℝ} (inside : time ∈ Set.Icc 0 1) :
    Inside states (fun i => left i + time * (right i - left i)) := by
  intro i
  have complement : 0 ≤ 1 - time := sub_nonneg.mpr inside.2
  have lower := add_le_add (mul_le_mul_of_nonneg_left (leftInside i).1 complement)
    (mul_le_mul_of_nonneg_left (rightInside i).1 inside.1)
  have upper := add_le_add (mul_le_mul_of_nonneg_left (leftInside i).2 complement)
    (mul_le_mul_of_nonneg_left (rightInside i).2 inside.1)
  exact ⟨by nlinarith only [lower], by nlinarith only [upper]⟩

/-- The signed row bound controls the true polynomial field difference at
an active scaled coordinate, including negative logarithmic norm bounds. -/
theorem CheckedStability.fieldDifference_le {model : Model} (checked : CheckedStability model)
    (left right : Fin model.states.length → ℝ) (leftInside : Inside checked.source.state left)
    (rightInside : Inside checked.source.state right) (row : Fin model.states.length)
    (sign radius : ℝ) (unitSign : |sign| = 1) (nonnegative : 0 ≤ radius)
    (active : sign * (right row - left row) = (checked.source.state row).scale * radius)
    (bounded : ∀ column, |right column - left column| ≤ (checked.source.state column).scale * radius) :
    sign * (fieldValue (checked.source.equation row) right - fieldValue (checked.source.equation row) left) ≤
      (checked.upper : ℝ) * (checked.source.state row).scale * radius := by
  let equation := checked.source.equation row
  let scale := fun i => ((checked.source.state i).scale : ℝ)
  let direction := fun i => right i - left i
  let point := fun (time : ℝ) i => left i + time * direction i
  let value := fun time => fieldValue equation (point time)
  let derivative := fun time => ∑ i, «partial» equation i (point time) * direction i
  have derives (time : ℝ) : HasDerivAt value (derivative time) time := fieldAlong_hasDerivAt equation left direction time
  obtain ⟨time, member, slope⟩ := exists_hasDerivAt_eq_slope value derivative (by norm_num : (0 : ℝ) < 1)
    (fun time _ => (derives time).continuousAt.continuousWithinAt) (fun time _ => derives time)
  have pointInside : Inside checked.source.state (point time) :=
    chord_inside checked.source.state left right leftInside rightInside ⟨member.1.le, member.2.le⟩
  have scalePositive : 0 < scale row := Rat.cast_pos.mpr (checked.source.scale_positive row)
  have scaled : «partial» equation row (point time) * scale row +
      (∑ col ∈ Finset.univ.erase row, |«partial» equation col (point time)| * scale col) ≤ (checked.upper : ℝ) * scale row := by
    have multiplied := mul_le_mul_of_nonneg_right (checked.row_sound row (point time) pointInside) scalePositive.le
    simpa only [equation, scale, add_mul, Finset.sum_mul, div_mul_cancel₀ _ scalePositive.ne'] using multiplied
  have atMax := SciCert.UQ.CoupledFlowCalculus.row_at_max
    (fun i => «partial» equation i (point time)) direction scale row sign radius (-(checked.upper : ℝ)) unitSign nonnegative
    (by simpa only [neg_neg] using scaled) active bounded
  have pointZero : point 0 = left := by funext i; simp [point]
  have pointOne : point 1 = right := by funext i; dsimp [point, direction]; ring
  have endpoints : derivative time = fieldValue equation right - fieldValue equation left := by
    simpa only [value, pointZero, pointOne, sub_zero, div_one] using slope
  change sign * derivative time ≤ _ at atMax
  rw [endpoints] at atMax
  simpa only [equation, scale, neg_neg] using atMax

def StabilitySound (model : Model) (upper : Rat) : Prop :=
  ∃ checked : CheckedStability model, checkedStability? model = some checked ∧ checked.upper = upper ∧
    ∀ (row : Fin model.states.length) (point : Fin model.states.length → ℝ),
      Inside checked.source.state point →
      let equation := checked.source.equation row
      let scale := fun i => ((checked.source.state i).scale : ℝ)
      «partial» equation row point + (∑ col ∈ Finset.univ.erase row, |«partial» equation col point| * scale col / scale row) ≤
        (upper : ℝ)

theorem stabilitySound_of_accept {model : Model} {checked : CheckedStability model}
    (accepted : checkedStability? model = some checked) : StabilitySound model checked.upper :=
  ⟨checked, accepted, rfl, checked.row_sound⟩

end

#print axioms checkedStability?
#print axioms derivativeBand_contains
#print axioms fieldAlong_hasDerivAt
#print axioms CheckedStability.row_sound
#print axioms CheckedStability.fieldDifference_le
#print axioms stabilitySound_of_accept

end SciCert.Dynamics.NonlinearMultirateJacobian
