import OutputProfile
import StatisticalCertificates

namespace SciCert.Scientific.IntervalOutput
open SciCert.Scientific.General SciCert.Scientific.IntervalEnergy

/- Each execution can carry its own checked mesh/material state space. The
   common interface is the REAL output with an explicit ideal identity and
   common law/scope. A single observed packet does not satisfy this premise. -/
noncomputable def numericalApproximation {Θ Ω : Type*} [MeasurableSpace Ω]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (data : Ω → Data) (certificate : (ω : Ω) → Certificate (data ω))
    (idealIdentity : ∀ ω,ideal.estimate ω=nodalOutput (certificate ω).sized.weights (certificate ω).primal.existence.field) :
    NumericalApproximation experiment scope ideal :=
  NumericalApproximation.deterministic (fun ω => ((data ω).reported.value : ℝ))
    (fun ω => ((data ω).outputUpper.value : ℝ)) (fun ω => by change (0 : ℝ)≤((data ω).outputUpper.value : ℝ);exact_mod_cast (certificate ω).nonnegative)
    (by intro ω;rw [idealIdentity ω,abs_sub_comm];exact (certificate ω).output_sound _ (certificate ω).primal.existence.weak_solution)

noncomputable def statisticalCertificate {Θ Ω : Type*} [MeasurableSpace Ω]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal)
    (data : Ω → Data) (certificate : (ω : Ω) → Certificate (data ω))
    (idealIdentity : ∀ ω,ideal.estimate ω=nodalOutput (certificate ω).sized.weights (certificate ω).primal.existence.field) :
    StatisticalCertificate experiment scope (numericalApproximation (scope := scope) data certificate idealIdentity).procedure :=
  statistical.transport (numericalApproximation data certificate idealIdentity)

theorem statistical_risk_preserved {Θ Ω : Type*} [MeasurableSpace Ω]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal)
    (data : Ω → Data) (certificate : (ω : Ω) → Certificate (data ω))
    (idealIdentity : ∀ ω,ideal.estimate ω=nodalOutput (certificate ω).sized.weights (certificate ω).primal.existence.field) :
    (statisticalCertificate statistical data certificate idealIdentity).risk=statistical.risk := by
  change min 1 (statistical.risk+0)=statistical.risk
  rw [add_zero,min_eq_right statistical.risk_at_most_one]

#print axioms numericalApproximation
#print axioms statisticalCertificate
#print axioms statistical_risk_preserved
end SciCert.Scientific.IntervalOutput
