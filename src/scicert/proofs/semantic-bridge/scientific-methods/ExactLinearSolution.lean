import NumericalDescriptions

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates SciCert.MatrixBounds
open scoped BigOperators

/- Search is separated from certification. The finite rational elimination
   routine may fail; its output is accepted only after independently checking
   EVERY equation against the original decoded matrix and right-hand side.
   No solver-success flag or algorithm-correctness assumption is trusted. -/
def gaussianColumn {n : Nat} (rows : Vector (Vector Rat (n+1)) n) (column : Fin n) :
    Option (Vector (Vector Rat (n+1)) n) := do
  let c : Fin (n+1) := ⟨column.val,Nat.lt_succ_of_lt column.isLt⟩
  let pivot ← (List.finRange n).find? (fun i => decide (column.val ≤ i.val) && decide ((rows.get i).get c ≠ 0))
  let swapped := fun i => if i = column then rows.get pivot else if i = pivot then rows.get column else rows.get i
  let denominator := (swapped column).get c
  if _nonzero : denominator ≠ 0 then
    let normalized : Vector Rat (n+1) := Vector.ofFn (fun j => (swapped column).get j/denominator)
    some (Vector.ofFn (fun i => if i = column then normalized else
      Vector.ofFn (fun j => (swapped i).get j-(swapped i).get c*normalized.get j)))
  else none

def gaussianSearch {n : Nat} (matrix : Fin n → Fin n → Rat) (rhs : Fin n → Rat) : Option (Vector Rat n) := do
  let initial : Vector (Vector Rat (n+1)) n := Vector.ofFn (fun i => Vector.ofFn (fun j =>
    if bound : j.val < n then matrix i ⟨j.val,bound⟩ else rhs i))
  let reduced ← (List.finRange n).foldlM gaussianColumn initial
  some (Vector.ofFn (fun i => (reduced.get i).get ⟨n,Nat.lt_succ_self n⟩))

structure ExactSolution {entries reference} (unique : Graph.UniqueEntries entries) (model : ModelView entries reference) where
  value : ModelIndex model → Rat
  equation : ∀ i,∑ j,matrixDenote model.matrix i j*value j = rationalRhs unique model i

def certifyExactSolution {entries reference} (unique : Graph.UniqueEntries entries) (model : ModelView entries reference) :
    Option (ExactSolution unique model) := do
  let candidate ← gaussianSearch (matrixDenote model.matrix) (rationalRhs unique model)
  if checked : ∀ i,∑ j,matrixDenote model.matrix i j*candidate.get j = rationalRhs unique model i then
    some ⟨candidate.get,checked⟩
  else none

theorem ExactSolution.real_solves {entries reference} (unique : Graph.UniqueEntries entries)
    (model : ModelView entries reference) (certificate : ExactSolution unique model) :
    applyMatrix (realMatrix model.matrix) (fun i => (certificate.value i : ℝ)) = realRhs unique model := by
  funext i
  have lifted := congrArg (fun q : Rat => (q : ℝ)) (certificate.equation i)
  simpa only [applyMatrix,realMatrix,realRhs,Rat.cast_sum,Rat.cast_mul] using lifted

theorem ExactSolution.coefficient {entries reference} (unique : Graph.UniqueEntries entries)
    (model : ModelView entries reference) (stable : MatrixStability model.matrix) (certificate : ExactSolution unique model) :
    modelCoefficient unique model stable = (certificate.value (modelCoordinate model) : ℝ) := by
  have identity := solution_is_unitSolution unique model stable _ (certificate.real_solves unique model)
  exact (congrFun identity (modelCoordinate model)).symm

structure ExactRange {entries reference} (unique : Graph.UniqueEntries entries) (model : ModelView entries reference) where
  solution : ExactSolution unique model
  lower : model.object.payload.value.outputRange.lower.value ≤ solution.value (modelCoordinate model)
  upper : solution.value (modelCoordinate model) ≤ model.object.payload.value.outputRange.upper.value

def certifyExactRange {entries reference} (unique : Graph.UniqueEntries entries) (model : ModelView entries reference) :
    Option (ExactRange unique model) := do
  let solution ← certifyExactSolution unique model
  if lower : model.object.payload.value.outputRange.lower.value ≤ solution.value (modelCoordinate model) then
    if upper : solution.value (modelCoordinate model) ≤ model.object.payload.value.outputRange.upper.value then
      some ⟨solution,lower,upper⟩
    else none
  else none

theorem ExactRange.sound {entries reference} (unique : Graph.UniqueEntries entries) (model : ModelView entries reference)
    (stable : MatrixStability model.matrix) (certificate : ExactRange unique model) :
    ((model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelCoefficient unique model stable ∧
    modelCoefficient unique model stable ≤ ((model.object.payload.value.outputRange.upper.value : Rat) : ℝ) := by
  rw [certificate.solution.coefficient unique model stable]
  exact ⟨by exact_mod_cast certificate.lower,by exact_mod_cast certificate.upper⟩

#print axioms certifyExactSolution
#print axioms ExactSolution.real_solves
#print axioms ExactSolution.coefficient
#print axioms ExactRange.sound
end SciCert.Scientific.Methods
