import ScientificConcentration

namespace SciCert.Scientific.Predicates
open SciCert.Wire SciCert.Scientific.Objects
open MeasureTheory

/- A proof-carrying query of an original packet. This experimental certificate
   does not replace registered certificate/root syntax or hash confirmation. -/
structure ProcedureCertificate (bytes : List UInt8) (limits : Limits) (reference : TypedRef "procedure") where
  source : PacketObject bytes limits "procedure" ProcedureView reference
  stable : MatrixStability source.view.experiment.model.matrix
  numerical : NumericalCertificate source.unique source.view.experiment.model (procedureCandidate source.view) stable
  budget : numerical.error = source.view.object.payload.value.numerical.value
  range : RangeCertificate source.unique source.view.experiment.model (procedureCandidate source.view) stable numerical
  concentration : ConcentrationCertificate source.view

def certifyProcedure (bytes : List UInt8) (limits : Limits) (reference : TypedRef "procedure")
    (degree : Nat) : Option (ProcedureCertificate bytes limits reference) := do
  let source ← resolvePacketObject resolveProcedure bytes limits reference
  let stable ← certifyMatrix source.view.experiment.model.matrix
  let numerical ← certifyNumerical source.unique source.view.experiment.model (procedureCandidate source.view) stable
    source.view.object.payload.value.numerical.value
  if budget : numerical.error = source.view.object.payload.value.numerical.value then
    let range ← certifyRange source.unique source.view.experiment.model (procedureCandidate source.view) stable numerical
    let concentration ← certifyConcentration source.view degree
    some ⟨source,stable,numerical,budget,range,concentration⟩
  else none

theorem procedureCertificate_original_source {bytes limits reference} (cert : ProcedureCertificate bytes limits reference) :
    Graph.decodePacketBytes bytes limits = .ok cert.source.packet ∧
    cert.source.view.object.entry.object.payload = procedureValue cert.source.view.object.payload.value :=
  ⟨cert.source.original,cert.source.view.object.payload.source⟩

theorem procedureCertificate_meanCoverage {bytes limits reference} (cert : ProcedureCertificate bytes limits reference) :
    MeanCoverage cert.source.unique cert.source.view cert.stable := by
  obtain ⟨width,concentration⟩ := concentrationCertificate_sound _ cert.concentration
  exact numerical_statistical_composition _ _ _ cert.numerical cert.range width concentration

theorem procedureCertificate_simultaneous {bytes limits reference} (cert : ProcedureCertificate bytes limits reference)
    (parameter : SciCert.Bernoulli.Parameter) :
    (experimentLaw cert.source.view.experiment parameter).real
      {data | ¬ CoverageSuccess cert.source.unique cert.source.view cert.stable parameter data} ≤ procedureFailure cert.source.view :=
  simultaneousMeanCoverage _ _ _ (procedureCertificate_meanCoverage cert) parameter

theorem procedureCertificate_execution {bytes limits reference} (cert : ProcedureCertificate bytes limits reference)
    (fallback : Fin cert.source.view.experiment.object.payload.value.count.val →
      (Fin cert.source.view.experiment.object.payload.value.count.val → Bool) → Bool)
    (parameter : SciCert.Bernoulli.Parameter) :
    (experimentLaw cert.source.view.experiment parameter).real {data | ¬
      (SciCert.Procedure.intervalLower
        (certifiedTrace cert.source.unique cert.source.view cert.stable cert.numerical cert.budget fallback)
        (procedureLower cert.source.view) (procedureRadius cert.source.view) data ≤
          experimentMean cert.source.unique cert.source.view.experiment cert.stable parameter ∧
       experimentMean cert.source.unique cert.source.view.experiment cert.stable parameter ≤
         SciCert.Procedure.intervalUpper
           (certifiedTrace cert.source.unique cert.source.view cert.stable cert.numerical cert.budget fallback)
           (procedureUpper cert.source.view) (procedureRadius cert.source.view) data)} ≤ procedureFailure cert.source.view :=
  procedureCertificate_meanCoverage cert parameter _

#print axioms procedureCertificate_original_source
#print axioms procedureCertificate_meanCoverage
#print axioms procedureCertificate_simultaneous
#print axioms procedureCertificate_execution
end SciCert.Scientific.Predicates
