import ScientificMatrixMeaning

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open SciCert.MatrixBounds
open scoped BigOperators

abbrev ModelIndex {entries reference} (m : ModelView entries reference) :=
  Fin m.matrix.space.payload.value.dimension.val

def modelCoordinate {entries reference} (m : ModelView entries reference) : ModelIndex m :=
  ⟨m.object.payload.value.coordinate,m.coordinate⟩

def rationalRhs {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) : ModelIndex m → Rat :=
  fun i => (m.rhs.object.payload.value.values[i.val]'(by rw [model_rhs_extent unique m]; exact i.isLt)).value

def realRhs {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) : ModelIndex m → ℝ :=
  fun i => ((rationalRhs unique m i : Rat) : ℝ)

/- Meaning is defined only with a well-posedness witness. In particular there is
   no zero/default mean for a singular matrix. The witness is verifier evidence,
   not an additional input to the equation. -/
noncomputable def unitSolution {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) : ModelIndex m → ℝ :=
  (matrix_solution_exists_unique stable (realRhs unique m)).choose

theorem unitSolution_solves {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) :
    applyMatrix (realMatrix m.matrix) (unitSolution unique m stable) = realRhs unique m :=
  (matrix_solution_exists_unique stable (realRhs unique m)).choose_spec.1

theorem solution_is_unitSolution {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix)
    (u : ModelIndex m → ℝ) (solves : applyMatrix (realMatrix m.matrix) u = realRhs unique m) :
    u = unitSolution unique m stable :=
  (matrix_solution_exists_unique stable (realRhs unique m)).choose_spec.2 u solves

theorem unitSolution_witness_independent {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (first second : MatrixStability m.matrix) :
    unitSolution unique m first = unitSolution unique m second :=
  solution_is_unitSolution unique m second _ (unitSolution_solves unique m first)

noncomputable def modelCoefficient {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) : ℝ :=
  unitSolution unique m stable (modelCoordinate m)

noncomputable def modelOutput {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) (input : ℝ) : ℝ :=
  input * modelCoefficient unique m stable

theorem modelCoefficient_witness_independent {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (first second : MatrixStability m.matrix) :
    modelCoefficient unique m first = modelCoefficient unique m second :=
  congrFun (unitSolution_witness_independent unique m first second) (modelCoordinate m)

theorem scaled_unitSolution_solves {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) (input : ℝ) :
    applyMatrix (realMatrix m.matrix) (fun i => input * unitSolution unique m stable i) =
      fun i => input * realRhs unique m i := by
  have scaled := (linearMap (realMatrix m.matrix)).map_smul input (unitSolution unique m stable)
  change applyMatrix (realMatrix m.matrix) (fun i => input * unitSolution unique m stable i) =
    fun i => input * applyMatrix (realMatrix m.matrix) (unitSolution unique m stable) i at scaled
  rw [unitSolution_solves] at scaled
  exact scaled

theorem scaled_solution_coordinate {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix)
    (input : ℝ) (u : ModelIndex m → ℝ)
    (solves : applyMatrix (realMatrix m.matrix) u = fun i => input * realRhs unique m i) :
    u (modelCoordinate m) = modelOutput unique m stable input := by
  obtain ⟨v,_,only⟩ := matrix_solution_exists_unique stable (fun i => input * realRhs unique m i)
  have identity := (only u solves).trans (only _ (scaled_unitSolution_solves unique m stable input)).symm
  exact congrFun identity (modelCoordinate m)

/- An explicit semantic predicate, not a consequence of the model payload's
   declared output_range. A separate certificate must discharge it. -/
def OutputRange {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) : Prop :=
  ∀ input ∈ ({0,1} : Set ℝ),
    ((m.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelOutput unique m stable input ∧
    modelOutput unique m stable input ≤ ((m.object.payload.value.outputRange.upper.value : Rat) : ℝ)

theorem outputRange_iff {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) (stable : MatrixStability m.matrix) :
    OutputRange unique m stable ↔
      ((m.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ 0 ∧
      0 ≤ ((m.object.payload.value.outputRange.upper.value : Rat) : ℝ) ∧
      ((m.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelCoefficient unique m stable ∧
      modelCoefficient unique m stable ≤ ((m.object.payload.value.outputRange.upper.value : Rat) : ℝ) := by
  constructor
  · intro h
    have zero := h 0 (by simp)
    have one := h 1 (by simp)
    simpa only [modelOutput,zero_mul,one_mul] using And.intro zero.1 (And.intro zero.2 one)
  · rintro ⟨lo0,hi0,loq,hiq⟩ input member
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at member
    rcases member with rfl | rfl
    · simpa only [modelOutput,zero_mul] using And.intro lo0 hi0
    · simpa only [modelOutput,one_mul] using And.intro loq hiq

#print axioms unitSolution_solves
#print axioms solution_is_unitSolution
#print axioms unitSolution_witness_independent
#print axioms modelCoefficient_witness_independent
#print axioms scaled_unitSolution_solves
#print axioms scaled_solution_coordinate
#print axioms outputRange_iff
end SciCert.Scientific.Predicates
