import FluxMajorant
import StatisticalCertificates

namespace SciCert.Scientific.Flux
open SciCert.Scientific.General

/- A theorem for every execution is required. An observed flux certificate
   alone cannot be inserted as a deterministic numerical error for a random
   estimator. Same actual law, scope, target and ideal estimator are retained. -/
noncomputable def numericalApproximation {Θ Ω V H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (problem : Ω → VariationalProblem V) (constitutive : (ω : Ω) → Constitutive (problem ω) H)
    (candidate : Ω → V) (flux : (ω : Ω) → Certificate (constitutive ω) (candidate ω))
    (output : V →L[ℝ] ℝ) (computed evaluation : Ω → ℝ)
    (evaluationNonnegative : ∀ ω,0≤evaluation ω)
    (idealIdentity : ∀ ω,ideal.estimate ω=output (flux ω).wellPosed.solution)
    (evaluated : ∀ ω,|output (candidate ω)-computed ω|≤evaluation ω) :
    NumericalApproximation experiment scope ideal :=
  NumericalApproximation.deterministic computed (fun ω => ‖output‖*(flux ω).error+evaluation ω)
    (fun ω => add_nonneg (mul_nonneg (norm_nonneg _) (flux ω).error_nonnegative) (evaluationNonnegative ω))
    (by intro ω;rw [idealIdentity ω,abs_sub_comm];exact (flux ω).output_sound output _ _ (evaluated ω))

noncomputable def statisticalCertificate {Θ Ω V H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal)
    (problem : Ω → VariationalProblem V) (constitutive : (ω : Ω) → Constitutive (problem ω) H)
    (candidate : Ω → V) (flux : (ω : Ω) → Certificate (constitutive ω) (candidate ω))
    (output : V →L[ℝ] ℝ) (computed evaluation : Ω → ℝ)
    (evaluationNonnegative : ∀ ω,0≤evaluation ω)
    (idealIdentity : ∀ ω,ideal.estimate ω=output (flux ω).wellPosed.solution)
    (evaluated : ∀ ω,|output (candidate ω)-computed ω|≤evaluation ω) :
    StatisticalCertificate experiment scope
      (numericalApproximation (scope := scope) problem constitutive candidate flux output computed evaluation evaluationNonnegative idealIdentity evaluated).procedure :=
  statistical.transport (numericalApproximation (scope := scope) problem constitutive candidate flux output computed evaluation evaluationNonnegative idealIdentity evaluated)

theorem statistical_risk_preserved {Θ Ω V H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal)
    (problem : Ω → VariationalProblem V) (constitutive : (ω : Ω) → Constitutive (problem ω) H)
    (candidate : Ω → V) (flux : (ω : Ω) → Certificate (constitutive ω) (candidate ω))
    (output : V →L[ℝ] ℝ) (computed evaluation : Ω → ℝ)
    (evaluationNonnegative : ∀ ω,0≤evaluation ω)
    (idealIdentity : ∀ ω,ideal.estimate ω=output (flux ω).wellPosed.solution)
    (evaluated : ∀ ω,|output (candidate ω)-computed ω|≤evaluation ω) :
    (statisticalCertificate statistical problem constitutive candidate flux output computed evaluation
      evaluationNonnegative idealIdentity evaluated).risk=statistical.risk := by
  change min 1 (statistical.risk+0)=statistical.risk
  rw [add_zero,min_eq_right statistical.risk_at_most_one]

#print axioms numericalApproximation
#print axioms statisticalCertificate
#print axioms statistical_risk_preserved
end SciCert.Scientific.Flux
