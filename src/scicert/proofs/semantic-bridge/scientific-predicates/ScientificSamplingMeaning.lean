import ScientificNumericalMeaning
import NumericTextMeaning
import SciCert.TotalProcedure

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open scoped BigOperators
open MeasureTheory ProbabilityTheory

/- The declared law is a mathematical interpretation of an experiment payload.
   It does not establish that an actual data-acquisition process sampled it. -/
noncomputable def experimentLaw {entries reference} (e : ExperimentView entries reference)
    (parameter : SciCert.Bernoulli.Parameter) : Measure (Fin e.object.payload.value.count.val → Bool) :=
  SciCert.Bernoulli.law e.object.payload.value.count.val parameter

instance experimentLaw_probability {entries reference} (e : ExperimentView entries reference)
    (parameter : SciCert.Bernoulli.Parameter) : IsProbabilityMeasure (experimentLaw e parameter) :=
  SciCert.Bernoulli.law_probability _ _

noncomputable def experimentMean {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) (stable : MatrixStability e.model.matrix)
    (parameter : SciCert.Bernoulli.Parameter) : ℝ :=
  parameter.val * modelCoefficient unique e.model stable

noncomputable def experimentSample {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) (stable : MatrixStability e.model.matrix)
    (i : Fin e.object.payload.value.count.val) (data : Fin e.object.payload.value.count.val → Bool) : ℝ :=
  modelOutput unique e.model stable (if data i then 1 else 0)

theorem experimentSample_eq {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) (stable : MatrixStability e.model.matrix)
    (i : Fin e.object.payload.value.count.val) (data : Fin e.object.payload.value.count.val → Bool) :
    experimentSample unique e stable i data =
      SciCert.Bernoulli.sample e.object.payload.value.count.val (modelCoefficient unique e.model stable) i data := by
  cases h : data i <;> simp [experimentSample,modelOutput,SciCert.Bernoulli.sample,SciCert.Bernoulli.output,h]

theorem experiment_sample_mean {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) (stable : MatrixStability e.model.matrix)
    (parameter : SciCert.Bernoulli.Parameter) (i : Fin e.object.payload.value.count.val) :
    ∫ data, experimentSample unique e stable i data ∂experimentLaw e parameter = experimentMean unique e stable parameter := by
  simp_rw [experimentSample_eq]
  exact SciCert.Bernoulli.sample_expectation _ _ _ _

theorem sample_is_equation_coordinate {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) (stable : MatrixStability e.model.matrix)
    (i : Fin e.object.payload.value.count.val) (data : Fin e.object.payload.value.count.val → Bool)
    (u : ModelIndex e.model → ℝ)
    (solves : SciCert.MatrixBounds.applyMatrix (realMatrix e.model.matrix) u =
      fun j => (if data i then (1 : ℝ) else 0) * realRhs unique e.model j) :
    u (modelCoordinate e.model) = experimentSample unique e stable i data :=
  scaled_solution_coordinate unique e.model stable _ u solves

def procedureLower {entries reference} (p : ProcedureView entries reference) : ℝ :=
  ((p.experiment.model.object.payload.value.outputRange.lower.value : Rat) : ℝ)
def procedureUpper {entries reference} (p : ProcedureView entries reference) : ℝ :=
  ((p.experiment.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)
def procedureRadius {entries reference} (p : ProcedureView entries reference) : ℝ :=
  ((p.object.payload.value.radius.value : Rat) : ℝ)
def procedureFailure {entries reference} (p : ProcedureView entries reference) : ℝ :=
  ((p.object.payload.value.failure.value : Rat) : ℝ)
def procedureNumerical {entries reference} (p : ProcedureView entries reference) : ℝ :=
  ((p.object.payload.value.numerical.value : Rat) : ℝ)

noncomputable def MeanCoverage {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix) : Prop :=
  ∀ parameter : SciCert.Bernoulli.Parameter,
    ∀ trace : SciCert.Procedure.Trace p.experiment.object.payload.value.count.val
      (modelCoefficient unique p.experiment.model stable) (procedureNumerical p),
    (experimentLaw p.experiment parameter).real {data | ¬
      (SciCert.Procedure.intervalLower trace (procedureLower p) (procedureRadius p) data ≤
        experimentMean unique p.experiment stable parameter ∧
      experimentMean unique p.experiment stable parameter ≤
        SciCert.Procedure.intervalUpper trace (procedureUpper p) (procedureRadius p) data)} ≤ procedureFailure p

/- Selection may depend on every retained draw, including failures correlated
   with input. The underlying fixed-n, product-law obligations are not weakened. -/
theorem meanCoverage_all_executions {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (range : OutputRange unique p.experiment.model stable)
    (width : procedureLower p < procedureUpper p)
    (concentration : 2 / procedureFailure p ≤ Real.exp
      (2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2)) :
    MeanCoverage unique p stable := by
  obtain ⟨lowerZero,upperZero,lowerMean,upperMean⟩ := (outputRange_iff _ _ _).mp range
  have valid := p.object.payload.valid
  have radius : 0 ≤ procedureRadius p := by unfold procedureRadius; exact_mod_cast valid.2.2.1
  have failure : 0 < procedureFailure p := by unfold procedureFailure; exact_mod_cast valid.1
  exact SciCert.Procedure.mean_coverage _ p.experiment.object.payload.value.count.property
    _ _ _ _ _ _ width lowerZero upperZero lowerMean upperMean radius failure concentration

theorem numerical_statistical_composition {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (numerical : NumericalCertificate unique p.experiment.model (procedureCandidate p) stable)
    (range : RangeCertificate unique p.experiment.model (procedureCandidate p) stable numerical)
    (width : procedureLower p < procedureUpper p)
    (concentration : 2 / procedureFailure p ≤ Real.exp
      (2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2)) :
    MeanCoverage unique p stable :=
  meanCoverage_all_executions unique p stable (rangeCertificate_sound _ _ _ _ _ range) width concentration

/- Every numeric literal used above retains an independently specified meaning
   in the characters of the decoded JSON string. Escaping/byte decoding is the
   separately audited strict-JSON obligation. -/
theorem numeric_literal_original_meaning (literal : RationalLiteral) :
    SciCert.Scientific.NumericText.RationalText literal.spelling literal.value :=
  (SciCert.Scientific.NumericText.rationalSpells_iff_text _ _).mp literal.meaning

#print axioms experimentSample_eq
#print axioms experiment_sample_mean
#print axioms sample_is_equation_coordinate
#print axioms meanCoverage_all_executions
#print axioms numerical_statistical_composition
#print axioms numeric_literal_original_meaning
end SciCert.Scientific.Predicates
