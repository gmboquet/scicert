import CoreAtoms
import SciCert.Semantics

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates
open SciCert.MatrixBounds
open MeasureTheory

/- An arbitrary physical world indexed by COMPLETE nominal references. A
   description/identifier is not a coercion between targets or evidence of truth. -/
abbrev World := Graph.Ref → SciCert.Bernoulli.Parameter → ℝ

noncomputable def coreMeaning {entries Γ raw} (unique : Graph.UniqueEntries entries)
    (world : World) (ρ : Env realModel Γ) : CoreAtom entries Γ raw → Prop
  | .matrixStable _ matrix bound =>
    0 < quantityDenote ρ bound ∧ ∀ x,
      (quantityDenote ρ bound : ℝ)^2 * squareNorm x ≤ squareNorm (applyMatrix (realMatrix matrix) x)
  | .vectorError _ model candidate rhs error =>
    (∃! u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs) ∧
    ∀ u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs →
      Real.sqrt (squareNorm (fun i => u i - realCandidate unique candidate i)) ≤ quantityDenote ρ error
  | .qoiError _ model candidate rhs coordinate error =>
    (∃! u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs) ∧
    ∀ u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs →
      |u (coordinateDenote ρ coordinate) - realCandidate unique candidate (coordinateDenote ρ coordinate)| ≤ quantityDenote ρ error
  | .pointwise _ m candidate error =>
    (∀ bit : Bool,∀ u,applyMatrix (realMatrix m.model.matrix) u =
      (fun i => (if bit then (1 : ℝ) else 0) * realRhs unique m.model i) →
      u (modelCoordinate m.model) = SciCert.Bernoulli.output (modelCoefficient unique m.model m.stable) bit) ∧
    (((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ 0 ∧
      0 ≤ ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
    (((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelCoefficient unique m.model m.stable ∧
      modelCoefficient unique m.model m.stable ≤ ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
    ∀ bit,SciCert.Procedure.bitLower ((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ)
      (realCandidate unique candidate (modelCoordinate m.model)) (quantityDenote ρ error) bit ≤
        SciCert.Bernoulli.output (modelCoefficient unique m.model m.stable) bit ∧
      SciCert.Bernoulli.output (modelCoefficient unique m.model m.stable) bit ≤
        SciCert.Procedure.bitUpper ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)
          (realCandidate unique candidate (modelCoordinate m.model)) (quantityDenote ρ error) bit
  | .expLower argument lower => (quantityDenote ρ lower : ℝ) ≤ Real.exp (quantityDenote ρ argument)
  | .meanCoverage _ p => MeanCoverage unique p.procedure p.stable
  | .physicalCoverage _ p targetRef _ _ discrepancy =>
    SciCert.Semantics.physicalCoverage p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (world targetRef.raw) (quantityDenote ρ discrepancy) (procedureFailure p.procedure)
  | .discrepancy _ m targetRef _ _ discrepancy =>
    SciCert.Semantics.discrepancy (modelCoefficient unique m.model m.stable) (world targetRef.raw) (quantityDenote ρ discrepancy)
  | .parameterNonempty _ _ => ∃ θ : ℝ,0 ≤ θ ∧ θ ≤ 1
  | .parameterInClass _ _ parameter => (0 : ℝ) ≤ quantityDenote ρ parameter ∧ quantityDenote ρ parameter ≤ (1 : ℝ)
  | .coverageMembership _ p parameter observations =>
    SciCert.Semantics.membership p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (quantityDenote ρ parameter) (denote ρ observations.term)

theorem meanCoverage_same_shared_meaning {entries reference} (unique : Graph.UniqueEntries entries)
    (p : MeanProcedure entries reference) :
    MeanCoverage unique p.procedure p.stable ↔
    SciCert.Semantics.meanCoverage p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (procedureFailure p.procedure) := Iff.rfl

theorem meanCoverage_witness_independent {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (first second : MatrixStability p.experiment.model.matrix) :
    MeanCoverage unique p first ↔ MeanCoverage unique p second := by
  exact Iff.of_eq (congrArg (fun q : ℝ => SciCert.Semantics.meanCoverage
    p.experiment.object.payload.value.count.val q (procedureLower p) (procedureUpper p)
    (procedureNumerical p) (procedureRadius p) (procedureFailure p))
      (modelCoefficient_witness_independent unique p.experiment.model first second))

#print axioms meanCoverage_same_shared_meaning
#print axioms meanCoverage_witness_independent
end SciCert.Scientific.Claims
