import SciCert.Dynamics.NonlinearMultirateEndpointSource
import SciCert.Dynamics.NonlinearMultirateJacobian
import SciCert.FEM.SpacetimeBernsteinSoundness

/-! Exact power-basis substitution of each affine component on a merged
segment, followed by a Bernstein enclosure of its continuous ODE defect. -/
namespace SciCert.Dynamics.NonlinearMultirateDefect

open SciCert.Dynamics.NonlinearMultirateEndpointSource (LinkedSegments Model Request Segment Term Trajectory segments? segments_cover)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability exponent fieldValue)
open SciCert.FEM.SpacetimeSurrogate (unitPolynomialControl)
open SciCert.FEM.SpacetimeBernsteinSoundness (unitPolynomial_abs_le)
open scoped BigOperators

abbrev Coefficients := List Rat

private def addPolynomial : Coefficients → Coefficients → Coefficients
  | [], right => right
  | left, [] => left
  | a :: left, b :: right => (a + b) :: addPolynomial left right

private def scalePolynomial (factor : Rat) (coefficients : Coefficients) : Coefficients :=
  coefficients.map (factor * ·)

private def multiplyAffine (left right : Rat) (coefficients : Coefficients) : Coefficients :=
  addPolynomial (scalePolynomial left coefficients) (0 :: scalePolynomial (right - left) coefficients)

private def multiplyPower (left right : Rat) : Nat → Coefficients → Coefficients
  | 0, coefficients => coefficients
  | n + 1, coefficients => multiplyAffine left right (multiplyPower left right n coefficients)

private def trim : Coefficients → Coefficients
  | [] => []
  | head :: tail =>
    let rest := trim tail
    if head = 0 ∧ rest.isEmpty then [] else head :: rest

private abbrev Axis := Rat × Rat × Nat

private def axes (segment : Segment) (term : Term) : List Axis :=
  List.zipWith (fun endpoints power => (endpoints.1, endpoints.2, power))
    (segment.left.zip segment.right) term.powers

private def substitute (inputs : List Axis) (constant : Rat) : Coefficients :=
  inputs.foldr (fun axis polynomial => multiplyPower axis.1 axis.2.1 axis.2.2 polynomial) [constant]

def slope (segment : Segment) (component : Nat) : Rat :=
  ((segment.right[component]?).getD 0 - (segment.left[component]?).getD 0) /
    (segment.interval.2 - segment.interval.1)

def defectPolynomial (segment : Segment) (equation : List Term) (component : Nat) : Coefficients :=
  trim (addPolynomial [slope segment component]
    (equation.foldr (fun term polynomial => addPolynomial
      (substitute (axes segment term) (-term.coefficient)) polynomial) []))

def controlRadius (coefficients : Coefficients) : Rat :=
  let degree := coefficients.length - 1
  let controls := List.ofFn fun index : Fin (degree + 1) =>
    |unitPolynomialControl degree (fun i : Fin coefficients.length => coefficients[i]) Fin.val index|
  controls.foldl max 0

structure SegmentDefects where
  segment : Segment
  polynomials : List Coefficients
  deriving DecidableEq

def SegmentDefects.radii (checked : SegmentDefects) : List Rat :=
  checked.polynomials.map controlRadius

def SegmentDefects.weightedDefect (model : Model) (checked : SegmentDefects) : Rat :=
  (List.ofFn fun i : Fin model.states.length => (checked.radii[i.val]?).getD 0 / model.states[i].scale).foldl max 0

private def alignedPowers (model : Model) : Bool :=
  model.equations.all fun equation => equation.all fun term => decide (term.powers.length = model.states.length)

def segmentDefects? (model : Model) (segment : Segment) : Option SegmentDefects := do
  let n := model.states.length
  guard (segment.interval.1 < segment.interval.2 ∧ segment.left.length = n ∧
    segment.right.length = n ∧ model.equations.length = n ∧ alignedPowers model)
  let polynomials := model.equations.zipIdx.map fun row => defectPolynomial segment row.1 row.2
  guard (polynomials.all fun coefficients => decide (coefficients.length ≤ 6))
  return ⟨segment, polynomials⟩

def runDefects? (model : Model) (request : Request) (trajectory : Trajectory) : Option (List SegmentDefects) := do
  let path ← segments? request trajectory
  guard (!path.isEmpty)
  path.mapM (segmentDefects? model)

noncomputable section

private def evaluate (t : ℝ) : Coefficients → ℝ
  | [] => 0
  | q :: rest => (q : ℝ) + t * evaluate t rest

private theorem evaluate_add (t : ℝ) (left right : Coefficients) :
    evaluate t (addPolynomial left right) = evaluate t left + evaluate t right := by
  induction left generalizing right with
  | nil => simp [addPolynomial, evaluate]
  | cons a rest ih =>
    cases right with
    | nil => simp [addPolynomial, evaluate]
    | cons b tail =>
      simp only [addPolynomial, evaluate, Rat.cast_add, ih]
      ring

private theorem evaluate_scale (t : ℝ) (factor : ℚ) (coefficients : Coefficients) :
    evaluate t (scalePolynomial factor coefficients) = (factor : ℝ) * evaluate t coefficients := by
  induction coefficients with
  | nil => simp [scalePolynomial, evaluate]
  | cons q rest ih =>
    change (↑(factor * q) : ℝ) + t * evaluate t (scalePolynomial factor rest) = _
    rw [Rat.cast_mul, ih]
    simp only [evaluate]
    ring

private theorem evaluate_multiplyAffine (t : ℝ) (left right : ℚ) (coefficients : Coefficients) :
    evaluate t (multiplyAffine left right coefficients) =
      ((left : ℝ) + ((right : ℝ) - left) * t) * evaluate t coefficients := by
  rw [multiplyAffine, evaluate_add, evaluate_scale]
  change (left : ℝ) * evaluate t coefficients + (↑(0 : ℚ) + t * evaluate t (scalePolynomial (right-left) coefficients)) = _
  rw [evaluate_scale, Rat.cast_zero, Rat.cast_sub]
  ring

private theorem evaluate_multiplyPower (t : ℝ) (left right : ℚ) (power : Nat) (coefficients : Coefficients) :
    evaluate t (multiplyPower left right power coefficients) =
      ((left : ℝ) + ((right : ℝ) - left) * t) ^ power * evaluate t coefficients := by
  induction power with
  | zero => simp [multiplyPower]
  | succ n ih => rw [multiplyPower, evaluate_multiplyAffine, ih, pow_succ]; ring

private theorem evaluate_trim (t : ℝ) (coefficients : Coefficients) :
    evaluate t (trim coefficients) = evaluate t coefficients := by
  induction coefficients with
  | nil => rfl
  | cons q rest ih =>
    by_cases empty : q = 0 ∧ trim rest = []
    · obtain ⟨zero, allZero⟩ := empty
      have vanishes : evaluate t rest = 0 := by simpa [allZero, evaluate] using ih.symm
      simp [trim, zero, allZero, evaluate, vanishes]
    · simp [trim, List.isEmpty_iff, empty, evaluate, ih]

private def axisValue (t : ℝ) (axis : Axis) : ℝ :=
  ((axis.1 : ℝ) + ((axis.2.1 : ℝ) - axis.1) * t) ^ axis.2.2

private theorem evaluate_substitute (t : ℝ) (inputs : List Axis) (constant : ℚ) :
    evaluate t (substitute inputs constant) = (constant : ℝ) * (inputs.map (axisValue t)).prod := by
  induction inputs with
  | nil => simp [substitute, evaluate]
  | cons first rest ih =>
    change evaluate t (multiplyPower first.1 first.2.1 first.2.2 (substitute rest constant)) = _
    rw [evaluate_multiplyPower, ih]
    simp only [List.map_cons, List.prod_cons, axisValue]
    ring

/-- The residual of the continuous piecewise-affine candidate, evaluated at
the normalized time of this segment. The signed term keeps its dependence
on the same time for every coordinate. -/
def residual (segment : Segment) (equation : List Term) (component : Nat) (t : ℝ) : ℝ :=
  (slope segment component : ℝ) - (equation.map fun term =>
    (term.coefficient : ℝ) * ((axes segment term).map (axisValue t)).prod).sum

def normalizedPoint {n : Nat} (segment : Segment) (time : ℝ) (i : Fin n) : ℝ :=
  let left : ℝ := (segment.left[i.val]?).getD 0
  let right : ℝ := (segment.right[i.val]?).getD 0
  left + (right - left) * time

private theorem axes_from_coordinates {n : Nat} (segment : Segment) (term : Term)
    (left : segment.left.length = n) (right : segment.right.length = n) (powers : term.powers.length = n) :
    axes segment term = List.ofFn (fun i : Fin n =>
      ((segment.left[i.val]?).getD 0, (segment.right[i.val]?).getD 0, exponent term i)) := by
  apply List.ext_getElem?
  intro i
  by_cases available : i < n
  · have l : i < segment.left.length := by simpa only [left] using available
    have r : i < segment.right.length := by simpa only [right] using available
    have p : i < term.powers.length := by simpa only [powers] using available
    simp only [axes, List.getElem?_ofFn, dif_pos available, List.zip_eq_zipWith, List.getElem?_zipWith,
      List.getElem?_eq_getElem l, List.getElem?_eq_getElem r, List.getElem?_eq_getElem p, exponent, Option.getD_some]
  · have absent : segment.left.length ≤ i := by simpa only [left] using Nat.le_of_not_gt available
    simp only [axes, List.getElem?_ofFn, dif_neg available, List.zip_eq_zipWith, List.getElem?_zipWith,
      List.getElem?_eq_none absent]

theorem residual_eq_field {n : Nat} (segment : Segment) (equation : List Term) (component : Fin n) (t : ℝ)
    (left : segment.left.length = n) (right : segment.right.length = n)
    (aligned : ∀ term ∈ equation, term.powers.length = n) :
    residual segment equation component.val t =
      (slope segment component.val : ℝ) - fieldValue equation (normalizedPoint (n := n) segment t) := by
  unfold residual fieldValue
  have termValue (term : Term) (member : term ∈ equation) :
      (term.coefficient : ℝ) * ((axes segment term).map (axisValue t)).prod =
        (term.coefficient : ℝ) * ∏ j : Fin n, normalizedPoint segment t j ^ exponent term j := by
    rw [axes_from_coordinates segment term left right (aligned term member)]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def, axisValue, normalizedPoint]
  rw [List.map_congr_left termValue]

private theorem evaluate_defectPolynomial (segment : Segment) (equation : List Term) (component : Nat) (t : ℝ) :
    evaluate t (defectPolynomial segment equation component) = residual segment equation component t := by
  have terms (rows : List Term) : evaluate t (rows.foldr (fun term polynomial =>
      addPolynomial (substitute (axes segment term) (-term.coefficient)) polynomial) []) =
      -(rows.map fun term => (term.coefficient : ℝ) * ((axes segment term).map (axisValue t)).prod).sum := by
    induction rows with
    | nil => simp [evaluate]
    | cons head rest ih =>
      simp only [List.foldr_cons, evaluate_add, evaluate_substitute, Rat.cast_neg, List.map_cons, List.sum_cons, ih]
      ring
  rw [defectPolynomial, evaluate_trim, evaluate_add, terms]
  simp [evaluate, residual, sub_eq_add_neg]

private theorem evaluate_eq_sum (t : ℝ) (coefficients : Coefficients) :
    evaluate t coefficients = ∑ index : Fin coefficients.length, (coefficients[index] : ℝ) * t ^ index.val := by
  induction coefficients with
  | nil => simp [evaluate]
  | cons first rest ih =>
    let term (index : Fin (rest.length + 1)) : ℝ :=
      ((first :: rest)[index] : ℝ) * t ^ index.val
    change evaluate t (first :: rest) = ∑ index, term index
    rw [Fin.sum_univ_succ term, evaluate, ih]
    simp only [term, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro index _
    have coefficient : (first :: rest)[index.succ] = rest[index] := rfl
    rw [coefficient]
    ring

theorem foldMaximum_ge (values : List ℚ) (initial value : ℚ) (member : value ∈ values) :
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

theorem polynomial_abs_le (coefficients : Coefficients) (supported : coefficients.length ≤ 6)
    {t : ℝ} (inside : 0 ≤ t ∧ t ≤ 1) : |evaluate t coefficients| ≤ (controlRadius coefficients : ℝ) := by
  rw [evaluate_eq_sum]
  apply unitPolynomial_abs_le (degree := coefficients.length - 1) _ Fin.val
  · intro index
    have valid := index.isLt
    omega
  · omega
  · exact inside
  · intro index
    unfold controlRadius
    apply foldMaximum_ge
    exact List.mem_ofFn.mpr ⟨index, rfl⟩

/-- The exact computed Bernstein radius encloses the original continuous
segment defect for this component at every time in the segment. -/
theorem defectPolynomial_abs_le (segment : Segment) (equation : List Term) (component : Nat)
    (supported : (defectPolynomial segment equation component).length ≤ 6) {t : ℝ}
    (inside : 0 ≤ t ∧ t ≤ 1) :
    |residual segment equation component t| ≤ (controlRadius (defectPolynomial segment equation component) : ℝ) := by
  rw [← evaluate_defectPolynomial]
  exact polynomial_abs_le _ supported inside

def SegmentDefectsSound (model : Model) (checked : SegmentDefects) : Prop :=
  ∀ component : Fin model.equations.length, ∃ radius,
    checked.radii[component.val]? = some radius ∧
    ∀ t : ℝ, 0 ≤ t ∧ t ≤ 1 →
      |residual checked.segment model.equations[component] component.val t| ≤ (radius : ℝ)

theorem segmentDefects_sound {model : Model} {segment : Segment} {checked : SegmentDefects}
    (accepted : segmentDefects? model segment = some checked) : SegmentDefectsSound model checked := by
  unfold segmentDefects? at accepted
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, within, issued⟩ := Option.bind_eq_some_iff.mp next
  have same := Option.some.inj issued
  rw [← same]
  intro component
  have indexed : model.equations.zipIdx[component.val]? = some (model.equations[component], component.val) := by
    simp [List.getElem?_eq_getElem component.isLt]
  let polynomial := defectPolynomial segment model.equations[component] component.val
  have found : ((model.equations.zipIdx.map fun row => defectPolynomial segment row.1 row.2)[component.val]?) =
      some polynomial := by
    rw [List.getElem?_map, indexed] <;> rfl
  have supported := (Option.guard_eq_some' ()).mp within
  have bound : polynomial.length ≤ 6 :=
    of_decide_eq_true (List.all_eq_true.mp supported polynomial (List.mem_of_getElem? found))
  refine ⟨controlRadius polynomial, ?_, ?_⟩
  · rw [SegmentDefects.radii, List.getElem?_map, found] <;> rfl
  · intro t inside
    exact defectPolynomial_abs_le segment model.equations[component] component.val bound inside

theorem segmentDefects_source {model : Model} {segment : Segment} {checked : SegmentDefects}
    (accepted : segmentDefects? model segment = some checked) :
    checked.segment = segment ∧ segment.interval.1 < segment.interval.2 ∧
      segment.left.length = model.states.length ∧ segment.right.length = model.states.length ∧
      ∀ equation ∈ model.equations, ∀ term ∈ equation, term.powers.length = model.states.length := by
  unfold segmentDefects? at accepted
  obtain ⟨_, valid, continued⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, issued⟩ := Option.bind_eq_some_iff.mp continued
  obtain ⟨ordered, left, right, _, powers⟩ := (Option.guard_eq_some' ()).mp valid
  refine ⟨(congrArg SegmentDefects.segment (Option.some.inj issued)).symm, ordered, left, right, ?_⟩
  intro equation member term used
  unfold alignedPowers at powers
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp powers equation member) term used)

theorem SegmentDefects.weightedDefect_bounds {model : Model} (checked : SegmentDefects) (stability : CheckedStability model)
    (i : Fin model.states.length) {radius : Rat} (recorded : checked.radii[i.val]? = some radius) :
    (radius : ℝ) ≤ (stability.source.state i).scale * (checked.weightedDefect model : ℝ) := by
  have normalized : radius / (stability.source.state i).scale ≤ checked.weightedDefect model := by
    unfold weightedDefect
    apply foldMaximum_ge
    exact List.mem_ofFn.mpr ⟨i, by simp [recorded, SciCert.Dynamics.NonlinearMultirateJacobian.StabilityData.state]⟩
  have absolute := (div_le_iff₀ (stability.source.scale_positive i)).mp normalized
  rw [mul_comm] at absolute
  exact_mod_cast absolute

def RunDefectsSound (model : Model) (request : Request) (trajectory : Trajectory)
    (defects : List SegmentDefects) : Prop :=
  ∃ path, segments? request trajectory = some path ∧
    path.mapM (segmentDefects? model) = some defects ∧
    ∀ checked ∈ defects, SegmentDefectsSound model checked

theorem runDefects_sound {model : Model} {request : Request} {trajectory : Trajectory} {defects : List SegmentDefects}
    (accepted : runDefects? model request trajectory = some defects) : RunDefectsSound model request trajectory defects := by
  unfold runDefects? at accepted
  obtain ⟨path, exactSegments, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp next
  refine ⟨path, exactSegments, mapped, ?_⟩
  intro checked member
  obtain ⟨_, _, checkedRow⟩ := SciCert.Wire.Fields.mapM_member_input mapped member
  exact segmentDefects_sound checkedRow

private theorem reconstructs_path {model : Model} {segments : List Segment} {defects : List SegmentDefects}
    (accepted : segments.mapM (segmentDefects? model) = some defects) :
    defects.map SegmentDefects.segment = segments := by
  induction segments generalizing defects with
  | nil =>
    have issued : [] = defects := Option.some.inj accepted
    rw [← issued] <;> rfl
  | cons before rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨first, read, next⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, mapped, issued⟩ := Option.bind_eq_some_iff.mp next
    have same := Option.some.inj issued
    rw [← same, List.map_cons, (segmentDefects_source read).1, ih mapped]

theorem runDefects_cover {model : Model} {request : Request} {trajectory : Trajectory} {defects : List SegmentDefects}
    (sound : RunDefectsSound model request trajectory defects) :
    let segments := defects.map SegmentDefects.segment
    LinkedSegments segments ∧ (segments.head?.map (fun row => row.interval.1)) = some request.horizon.1 ∧
      (segments.getLast?.map (fun row => row.interval.2)) = some request.horizon.2 ∧
      (segments.head?.map Segment.left) = some trajectory.openingValues := by
  obtain ⟨_, read, original, _⟩ := sound
  simpa only [reconstructs_path original] using segments_cover read

theorem runDefects_ordered {model : Model} {request : Request} {trajectory : Trajectory} {defects : List SegmentDefects}
    (sound : RunDefectsSound model request trajectory defects) :
    ∀ row ∈ defects, row.segment.interval.1 < row.segment.interval.2 := by
  obtain ⟨_, _, computed, _⟩ := sound
  intro row member
  obtain ⟨_, _, accepted⟩ := SciCert.Wire.Fields.mapM_member_input computed member
  obtain ⟨original, ordered, _, _, _⟩ := segmentDefects_source accepted
  rw [original]
  exact ordered

end

#print axioms runDefects?
#print axioms defectPolynomial_abs_le
#print axioms residual_eq_field
#print axioms segmentDefects_sound
#print axioms segmentDefects_source
#print axioms SegmentDefects.weightedDefect_bounds
#print axioms runDefects_sound
#print axioms runDefects_cover

end SciCert.Dynamics.NonlinearMultirateDefect
