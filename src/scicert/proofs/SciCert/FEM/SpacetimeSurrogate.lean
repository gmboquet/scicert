import SciCert.FEM.SpacetimeRemapUncertainty
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Function.Basic

/-! Exact arithmetic for donor models on a shared original parameter box.
Projection and signed subtraction precede every enclosure. -/
namespace SciCert.FEM.SpacetimeSurrogate

open SciCert.FEM.SpacetimeRemapUncertainty (Band DonorResponse)
open scoped BigOperators

abbrev Powers := List (String × Nat)
abbrev Polynomial := List (Powers × Rat)
abbrev ParameterBox := List (String × Band)
abbrev Point := List (String × Rat)
abbrev DonorModels := List (String × Polynomial)

structure ModelPair where
  box : ParameterBox
  point : Point
  reference : DonorModels
  surrogate : DonorModels
  depth : Option Nat
  referencePin : String
  surrogatePin : String

def addTerm (powers : Powers) (amount : Rat) : Polynomial → Polynomial
  | [] => [(powers, amount)]
  | (key, prior) :: rest =>
    if powers = key then (key, prior + amount) :: rest else (key, prior) :: addTerm powers amount rest

def addScaled (target input : Polynomial) (scale : Rat) : Polynomial :=
  input.foldl (fun acc (powers, value) => addTerm powers (scale * value) acc) target

def evaluateAt? (point : Point) (form : Polynomial) : Option Rat := do
  let terms ← form.mapM fun (powers, amount) => do
    let factors ← powers.mapM fun (axis, power) => do
      let coordinate ← point.lookup axis
      return coordinate ^ power
    return amount * factors.prod
  return terms.sum

def donorProjectionInput? (means : DonorModels) (donor : DonorResponse) : Option (Polynomial × Rat) := do
  let form ← means.lookup donor.name
  return (form, donor.mean)

def project? (means : DonorModels) (donors : List DonorResponse) : Option Polynomial := do
  let terms ← donors.mapM (donorProjectionInput? means)
  return terms.foldl (fun result (form, scale) => addScaled result form scale) []

private def affine (powers : Powers) : Bool :=
  match powers with
  | [] | [(_, 1)] => true
  | _ => false

def affineTermBounds? (box : ParameterBox) : Powers × Rat → Option Band
  | ([], amount) => some (amount, amount)
  | ([(axis, 1)], amount) => do
    let (lo, hi) ← box.lookup axis
    let low := amount * lo
    let high := amount * hi
    return (min low high, max low high)
  | _ => none

def affineBounds? (box : ParameterBox) (form : Polynomial) : Option Band := do
  let ranges ← form.mapM (affineTermBounds? box)
  return ((ranges.map Prod.fst).sum, (ranges.map Prod.snd).sum)

private def mergeBounds (left right : Band) : Band :=
  (min left.1 right.1, max left.2 right.2)

/-- One univariate control contribution for the physical-coordinate monomial.
The checker evaluates this formula in rationals and the range theorem uses
the same formula over the reals. -/
def controlFactor {K : Type*} [Field K] (degree index power : Nat) (lo hi : K) : K :=
  let width := hi - lo
  ((List.range (min index power + 1)).map fun k =>
    (Nat.choose power k : K) * lo ^ (power - k) * width ^ k *
      ((Nat.choose index k : K) / (Nat.choose degree k : K))).sum

/-- Exact univariate control coefficients on [0, 1]. -/
def unitPowerControl {K : Type*} [Field K] (degree index power : Nat) : K :=
  (index.choose power : K) / (degree.choose power : K)

def unitPolynomialControl {m : Nat} (degree : Nat) (coefficient : Fin m → ℚ) (power : Fin m → Nat)
    (index : Fin (degree + 1)) : ℚ :=
  ∑ term : Fin m, coefficient term * unitPowerControl degree index (power term)

def controlRow (degree : Nat) (band : Band) (index : Fin (degree + 1)) : Array Rat :=
  Array.ofFn fun power : Fin (degree + 1) =>
    controlFactor degree index power band.1 band.2

def tensorTables {n : Nat} (degrees : Fin n → Nat) (lo hi : Fin n → Rat) : List (List (Array Rat)) :=
  List.ofFn fun axis => List.ofFn (controlRow (degrees axis) (lo axis, hi axis))

abbrev DenseTerm := List Nat × Rat

def tensorTerms {n m : Nat} (coefficient : Fin m → Rat) (powers : Fin m → Fin n → Nat) : List DenseTerm :=
  List.ofFn fun term => (List.ofFn (powers term), coefficient term)

def applyControl? (control : Array Rat) : DenseTerm → Option DenseTerm
  | (power :: tail, value) => do
    let factor ← control[power]?
    return (tail, value * factor)
  | ([], _) => none

def controlTerms? (control : Array Rat) (terms : List DenseTerm) : Option (List DenseTerm) :=
  terms.mapM (applyControl? control)

-- For a fixed control index, multiply that coordinate's factor into each
-- monomial. The leaf sum is a single tensor Bernstein coefficient.
def tensorBounds? : List (List (Array Rat)) → List DenseTerm → Option Band
  | [], terms =>
    let value := (terms.map Prod.snd).sum
    some (value, value)
  | controls :: rest, terms => do
    let childBounds ← controls.mapM fun control => do
      let child ← controlTerms? control terms
      tensorBounds? rest child
    let first :: tail := childBounds | none
    return tail.foldl mergeBounds first

/-- One path through the evaluated table for each physical coordinate. -/
inductive TensorControlValue :
    List (List (Array Rat)) → List DenseTerm → Rat → Prop
  | leaf (terms : List DenseTerm) :
      TensorControlValue [] terms ((terms.map Prod.snd).sum)
  | branch {rows : List (Array Rat)} {axes : List (List (Array Rat))} {terms child : List DenseTerm}
      {value : Rat} (row : Array Rat) (present : row ∈ rows)
      (scaled : controlTerms? row terms = some child) (entry : TensorControlValue axes child value) :
      TensorControlValue (rows :: axes) terms value

private theorem mapM_select {A B : Type} (f : A → Option B) (inputs : List A)
    {outputs : List B} (computed : inputs.mapM f = some outputs) {input : A} (present : input ∈ inputs) :
    ∃ output ∈ outputs, f input = some output := by
  induction inputs generalizing outputs with
  | nil => simp at present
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
        · subst input
          exact ⟨value, by simp, head⟩
        · obtain ⟨output, found, selected⟩ := ih tail later
          exact ⟨output, by simp [found], selected⟩

private theorem hull_encloses (selected first : Band) (remaining : List Band)
    (used : selected ∈ first :: remaining) :
    (remaining.foldl mergeBounds first).1 ≤ selected.1 ∧
      selected.2 ≤ (remaining.foldl mergeBounds first).2 := by
  induction remaining generalizing selected first with
  | nil =>
    have equal : selected = first := by simpa using used
    subst selected
    exact ⟨le_rfl, le_rfl⟩
  | cons next rest ih =>
    change (rest.foldl mergeBounds (mergeBounds first next)).1 ≤ selected.1 ∧
      selected.2 ≤ (rest.foldl mergeBounds (mergeBounds first next)).2
    let joined := mergeBounds first next
    have merged := ih (selected := joined) (first := joined) (by simp)
    rcases List.mem_cons.mp used with head | after
    · subst selected
      exact ⟨merged.1.trans (min_le_left _ _), (le_max_left _ _).trans merged.2⟩
    · rcases List.mem_cons.mp after with second | tail
      · subst selected
        exact ⟨merged.1.trans (min_le_right _ _), (le_max_right _ _).trans merged.2⟩
      · exact ih (selected := selected) (first := joined) (List.mem_cons_of_mem _ tail)

/-- The native recursive evaluator's min and max enclose every tensor control
selected by one row per coordinate. -/
theorem tensorBounds_enclosesControl {axes : List (List (Array Rat))} {terms : List DenseTerm}
    {value : Rat} {result : Band} (entry : TensorControlValue axes terms value)
    (accepted : tensorBounds? axes terms = some result) :
    result.1 ≤ value ∧ value ≤ result.2 := by
  induction entry generalizing result with
  | leaf terms =>
    have same : ((terms.map Prod.snd).sum, (terms.map Prod.snd).sum) = result :=
      Option.some.inj accepted
    rw [← same]
    exact ⟨le_rfl, le_rfl⟩
  | @branch rows axes terms child value row present scaled _entry ih =>
    rw [tensorBounds?] at accepted
    obtain ⟨children, computed, finished⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨subrange, member, subtree⟩ := mapM_select _ rows computed present
    have checkedChild : tensorBounds? axes child = some subrange := by simpa [scaled] using subtree
    have enclosed := ih checkedChild
    cases children with
    | nil => simp at member
    | cons first rest =>
      have same : rest.foldl mergeBounds first = result := Option.some.inj finished
      rw [← same]
      have hull := hull_encloses subrange first rest member
      exact ⟨hull.1.trans enclosed.1, enclosed.2.trans hull.2⟩

/-- The two registered dyadic children of one physical interval. -/
def bisectBand (band : Band) : Band × Band :=
  let middle := (band.1 + band.2) / 2
  ((band.1, middle), (middle, band.2))

def dyadicMidpoint {n : Nat} (lo hi : Fin n → Rat) (axis : Fin n) : Rat :=
  (bisectBand (lo axis, hi axis)).1.2

/-- Reuse the same indexed tensor terms on both branches. An axis update
preserves every other parameter's physical interval and control degree. -/
def dyadicBounds? {n : Nat} (degrees : Fin n → Nat) (form : List DenseTerm) (splitAxes : List (Fin n)) :
    Nat → Nat → (Fin n → Rat) → (Fin n → Rat) → Option Band
  | 0, _, lo, hi => tensorBounds? (tensorTables degrees lo hi) form
  | fuel + 1, position, lo, hi => do
    let axis ← splitAxes[position % splitAxes.length]?
    let middle := dyadicMidpoint lo hi axis
    let lower ← dyadicBounds? degrees form splitAxes fuel (position + 1) lo (Function.update hi axis middle)
    let upper ← dyadicBounds? degrees form splitAxes fuel (position + 1) (Function.update lo axis middle) hi
    return mergeBounds lower upper

structure PreparedTensor where
  axes : Array (String × Band)
  terms : Array (Powers × Rat)

namespace PreparedTensor

def lo (input : PreparedTensor) (axis : Fin input.axes.size) : Rat := input.axes[axis.val].2.1
def hi (input : PreparedTensor) (axis : Fin input.axes.size) : Rat := input.axes[axis.val].2.2

def coefficient (input : PreparedTensor) (term : Fin input.terms.size) : Rat := input.terms[term.val].2

def axisPower (input : PreparedTensor) (axis : Fin input.axes.size) (powers : Powers) : Nat :=
  (powers.lookup input.axes[axis.val].1).getD 0

def power (input : PreparedTensor) (term : Fin input.terms.size) (axis : Fin input.axes.size) : Nat :=
  input.axisPower axis input.terms[term.val].1

def degree (input : PreparedTensor) (axis : Fin input.axes.size) : Nat :=
  input.terms.toList.foldl (fun maximum term => max maximum (input.axisPower axis term.1)) 0

def degrees (input : PreparedTensor) : Fin input.axes.size → Nat :=
  let cached := Array.ofFn input.degree
  fun axis => cached[axis.val]'(by simpa [cached] using axis.isLt)

def splitAxes (input : PreparedTensor) (degrees : Fin input.axes.size → Nat) : List (Fin input.axes.size) :=
  (List.finRange input.axes.size).filter (fun axis => decide (input.lo axis < input.hi axis ∧ 1 < degrees axis))

def withinWireDegree (input : PreparedTensor) (degrees : Fin input.axes.size → Nat) : Bool :=
  (List.finRange input.axes.size).all (fun axis => decide (degrees axis ≤ 4))

def run (input : PreparedTensor) (depth : Nat) : Option Band :=
  let degrees := input.degrees
  if input.withinWireDegree degrees then
    let split := input.splitAxes degrees
    dyadicBounds? degrees (tensorTerms input.coefficient input.power) split
      (if split.isEmpty then 0 else depth) 0 input.lo input.hi
  else none

end PreparedTensor

def tensorNames (form : Polynomial) : List String :=
  ((form.flatMap fun (powers, _) => powers.map Prod.fst).dedup).stableSort (fun a b => decide (a ≤ b))

def prepareTensor? (box : ParameterBox) (form : Polynomial) : Option PreparedTensor := do
  let axes ← (tensorNames form).mapM fun name => do
    let band ← box.lookup name
    return (name, band)
  return ⟨axes.toArray, form.toArray⟩

/-- The nonlinear route uses the indexed tensor prepared from the active
sparse terms and the original wire box. -/
def nonlinearBounds? (box : ParameterBox) (form : Polynomial) (depth : Nat) : Option Band := do
  let prepared ← prepareTensor? box form
  prepared.run depth

def nonzeroTerms (form : Polynomial) : Polynomial :=
  form.filter fun term => decide (term.2 ≠ 0)

def affineForm (form : Polynomial) : Bool :=
  form.all (fun term => affine term.1)

/-- Recompute the rational controls on every registered dyadic box. Only
nonlinear, nondegenerate coordinates are split. Shared cancellations occur
before the active coordinates and their maximum degrees are selected. -/
def bounds? (box : ParameterBox) (form : Polynomial) (depth : Nat) : Option Band :=
  let activeForm := nonzeroTerms form
  if affineForm activeForm then affineBounds? box activeForm else
    nonlinearBounds? box activeForm depth

structure Enclosure where
  reference : Band
  surrogate : Band
  discrepancy : Band

def enclose? (pair : ModelPair) (donors : List DonorResponse) : Option Enclosure := do
  let reference ← project? pair.reference donors
  let surrogate ← project? pair.surrogate donors
  let difference := addScaled reference surrogate (-1)
  let depth := pair.depth.getD 0
  let r ← bounds? pair.box reference depth
  let s ← bounds? pair.box surrogate depth
  let d ← bounds? pair.box difference depth
  return ⟨r, s, d⟩

#print axioms tensorBounds_enclosesControl
end SciCert.FEM.SpacetimeSurrogate
