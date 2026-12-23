import ScientificSamplingMeaning

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open MeasureTheory

/- Construct an actual member of the quantified execution family from the
   source-bound candidate certificate. The error must be the procedure's encoded
   budget. Fallback can depend on all observed data; every draw remains present. -/
noncomputable def certifiedTrace {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (cert : NumericalCertificate unique p.experiment.model (procedureCandidate p) stable)
    (binding : cert.error = p.object.payload.value.numerical.value)
    (fallback : Fin p.experiment.object.payload.value.count.val → (Fin p.experiment.object.payload.value.count.val → Bool) → Bool) :
    SciCert.Procedure.Trace p.experiment.object.payload.value.count.val
      (modelCoefficient unique p.experiment.model stable) (procedureNumerical p) where
  candidate := fun i data => if data i then realCandidate unique (procedureCandidate p) (modelCoordinate p.experiment.model) else 0
  error := fun i data => if data i then (cert.error : ℝ) else 0
  fallback := fallback
  valid := by
    intro i data _
    have hn : 0 ≤ (cert.error : ℝ) := by exact_mod_cast cert.nonnegative
    have he : (cert.error : ℝ) = procedureNumerical p := congrArg (fun q : Rat => (q : ℝ)) binding
    have bound := numerical_coordinate_error unique p.experiment.model (procedureCandidate p) stable cert
      (modelCoordinate p.experiment.model)
    cases h : data i
    · simp only [h,Bool.false_eq_true,ite_false,SciCert.Bernoulli.sample,SciCert.Bernoulli.output,cond_false,sub_self,abs_zero,le_refl,true_and]
      exact ⟨he ▸ hn,True.intro⟩
    · simpa only [h,ite_true,SciCert.Bernoulli.sample,SciCert.Bernoulli.output,cond_true,modelCoefficient] using
        And.intro hn (And.intro he.le bound)

theorem certifiedTrace_coverage {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (cert : NumericalCertificate unique p.experiment.model (procedureCandidate p) stable)
    (binding : cert.error = p.object.payload.value.numerical.value)
    (range : RangeCertificate unique p.experiment.model (procedureCandidate p) stable cert)
    (width : procedureLower p < procedureUpper p)
    (concentration : 2 / procedureFailure p ≤ Real.exp
      (2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2))
    (fallback : Fin p.experiment.object.payload.value.count.val → (Fin p.experiment.object.payload.value.count.val → Bool) → Bool)
    (parameter : SciCert.Bernoulli.Parameter) :
    (experimentLaw p.experiment parameter).real {data | ¬
      (SciCert.Procedure.intervalLower (certifiedTrace unique p stable cert binding fallback) (procedureLower p) (procedureRadius p) data ≤
        experimentMean unique p.experiment stable parameter ∧
      experimentMean unique p.experiment stable parameter ≤
        SciCert.Procedure.intervalUpper (certifiedTrace unique p stable cert binding fallback) (procedureUpper p) (procedureRadius p) data)} ≤ procedureFailure p :=
  numerical_statistical_composition unique p stable cert range width concentration parameter _

noncomputable def CoverageSuccess {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (parameter : SciCert.Bernoulli.Parameter) (data : Fin p.experiment.object.payload.value.count.val → Bool) : Prop :=
  ∀ trace : SciCert.Procedure.Trace p.experiment.object.payload.value.count.val
      (modelCoefficient unique p.experiment.model stable) (procedureNumerical p),
    SciCert.Procedure.intervalLower trace (procedureLower p) (procedureRadius p) data ≤
      experimentMean unique p.experiment stable parameter ∧
    experimentMean unique p.experiment stable parameter ≤
      SciCert.Procedure.intervalUpper trace (procedureUpper p) (procedureRadius p) data

/- This is a simultaneous event, stronger than a separate probability statement
   for each trace. Selection closure in TotalProcedure is essential here. -/
theorem simultaneousMeanCoverage {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (stable : MatrixStability p.experiment.model.matrix)
    (coverage : MeanCoverage unique p stable) (parameter : SciCert.Bernoulli.Parameter) :
    (experimentLaw p.experiment parameter).real {data | ¬ CoverageSuccess unique p stable parameter data} ≤ procedureFailure p := by
  classical
  have simultaneous := SciCert.Procedure.simultaneous_of_uniform (experimentLaw p.experiment parameter)
    (procedureLower p) (procedureUpper p) (procedureRadius p) (experimentMean unique p.experiment stable parameter)
    (procedureFailure p) (coverage parameter)
  simpa only [CoverageSuccess,not_forall] using simultaneous

#print axioms certifiedTrace_coverage
#print axioms simultaneousMeanCoverage
end SciCert.Scientific.Predicates
