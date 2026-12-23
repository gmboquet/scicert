import GeneralStatistical
import VariationalCertificates

namespace SciCert.Scientific.General
open MeasureTheory

/- Every certificate below is indexed by the SAME actual law-family value and
   nonempty scope. Equal array lengths, seed strings or study names cannot pool
   experiments. Filtration/adaptive sampling is not inferred from this type. -/
variable {Θ Ω : Type*} [MeasurableSpace Ω]

structure LawFamily (Θ Ω : Type*) [MeasurableSpace Ω] where
  admissible : Set Θ
  law : Θ → Measure Ω
  probability : ∀ θ ∈ admissible, IsProbabilityMeasure (law θ)

structure Scope (experiment : LawFamily Θ Ω) where
  selected : Set Θ
  admitted : selected ⊆ experiment.admissible
  nonempty : selected.Nonempty

structure Procedure (experiment : LawFamily Θ Ω) where
  estimate : Ω → ℝ
  target : Θ → ℝ
  radius : Ω → ℝ
  radius_nonnegative : ∀ ω,0 ≤ radius ω

structure StatisticalCertificate (experiment : LawFamily Θ Ω) (scope : Scope experiment) (procedure : Procedure experiment) where
  risk : ℝ
  risk_nonnegative : 0 ≤ risk
  risk_at_most_one : risk ≤ 1
  coverage : ∀ θ ∈ scope.selected,
    Statistical.Coverage (experiment.law θ) procedure.estimate (procedure.target θ) procedure.radius risk

/- Numerical radius and failures can depend on the entire observation. The
   certificate covers all executions in its stated event, not a single run.
   No independence between numerical and statistical failures is requested. -/
structure NumericalApproximation (experiment : LawFamily Θ Ω) (scope : Scope experiment) (ideal : Procedure experiment) where
  computed : Ω → ℝ
  radius : Ω → ℝ
  radius_nonnegative : ∀ ω,0 ≤ radius ω
  risk : ℝ
  risk_nonnegative : 0 ≤ risk
  risk_at_most_one : risk ≤ 1
  failure : ∀ θ ∈ scope.selected,
    (experiment.law θ).real {ω | radius ω < |computed ω-ideal.estimate ω|} ≤ risk

def NumericalApproximation.procedure {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (numerical : NumericalApproximation experiment scope ideal) : Procedure experiment :=
  ⟨numerical.computed,ideal.target,fun ω => ideal.radius ω+numerical.radius ω,
    fun ω => add_nonneg (ideal.radius_nonnegative ω) (numerical.radius_nonnegative ω)⟩

noncomputable def StatisticalCertificate.transport {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal) (numerical : NumericalApproximation experiment scope ideal) :
    StatisticalCertificate experiment scope numerical.procedure where
  risk := min 1 (statistical.risk+numerical.risk)
  risk_nonnegative := le_min (by norm_num) (add_nonneg statistical.risk_nonnegative numerical.risk_nonnegative)
  risk_at_most_one := min_le_left _ _
  coverage := by
    intro θ selected
    letI := experiment.probability θ (scope.admitted selected)
    exact Statistical.fallible_numerical_transport (experiment.law θ) _ _ _ _ _ _ _
      (statistical.coverage θ selected) (numerical.failure θ selected)

noncomputable def NumericalApproximation.deterministic {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (computed radius : Ω → ℝ) (nonnegative : ∀ ω,0 ≤ radius ω)
    (bound : ∀ ω,|computed ω-ideal.estimate ω| ≤ radius ω) : NumericalApproximation experiment scope ideal where
  computed := computed
  radius := radius
  radius_nonnegative := nonnegative
  risk := 0
  risk_nonnegative := le_rfl
  risk_at_most_one := by norm_num
  failure := by
    intro θ _
    have empty : {ω | radius ω < |computed ω-ideal.estimate ω|} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; exact not_lt_of_ge (bound ω)
    rw [empty]; simp

/- Source of a physical discrepancy must remain a named premise. This record
   states a mathematical obligation; no constructor fabricates its truth from
   simulations or a label saying 'validated'. -/
structure TargetDiscrepancy {experiment : LawFamily Θ Ω} (scope : Scope experiment) (source target : Θ → ℝ) where
  bound : ℝ
  nonnegative : 0 ≤ bound
  discrepancy : ∀ θ ∈ scope.selected, |source θ-target θ| ≤ bound

def Procedure.shiftTarget {experiment : LawFamily Θ Ω} (procedure : Procedure experiment)
    {scope : Scope experiment} {target : Θ → ℝ} (discrepancy : TargetDiscrepancy scope procedure.target target) : Procedure experiment :=
  ⟨procedure.estimate,target,fun ω => procedure.radius ω+discrepancy.bound,
    fun ω => add_nonneg (procedure.radius_nonnegative ω) discrepancy.nonnegative⟩

noncomputable def StatisticalCertificate.shiftTarget {experiment : LawFamily Θ Ω} {scope : Scope experiment} {procedure : Procedure experiment}
    (certificate : StatisticalCertificate experiment scope procedure) {target : Θ → ℝ}
    (discrepancy : TargetDiscrepancy scope procedure.target target) :
    StatisticalCertificate experiment scope (procedure.shiftTarget discrepancy) where
  risk := certificate.risk
  risk_nonnegative := certificate.risk_nonnegative
  risk_at_most_one := certificate.risk_at_most_one
  coverage := by
    intro θ selected
    letI := experiment.probability θ (scope.admitted selected)
    apply (measureReal_mono (show {ω | procedure.radius ω+discrepancy.bound < |procedure.estimate ω-target θ|} ⊆
      {ω | procedure.radius ω < |procedure.estimate ω-procedure.target θ|} from ?_)).trans (certificate.coverage θ selected)
    intro ω failure
    have triangle : |procedure.estimate ω-target θ| ≤ |procedure.estimate ω-procedure.target θ|+|procedure.target θ-target θ| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (procedure.estimate ω-procedure.target θ) (procedure.target θ-target θ)
    have h := discrepancy.discrepancy θ selected
    change procedure.radius ω < |procedure.estimate ω-procedure.target θ|
    change procedure.radius ω+discrepancy.bound < |procedure.estimate ω-target θ| at failure
    linarith

structure EventCertificate (experiment : LawFamily Θ Ω) (scope : Scope experiment) (good : Θ → Set Ω) where
  risk : ℝ
  nonnegative : 0 ≤ risk
  at_most_one : risk ≤ 1
  failure : ∀ θ ∈ scope.selected,(experiment.law θ).real (good θ)ᶜ ≤ risk

noncomputable def EventCertificate.joint {experiment : LawFamily Θ Ω} {scope : Scope experiment} {first second : Θ → Set Ω}
    (left : EventCertificate experiment scope first) (right : EventCertificate experiment scope second) :
    EventCertificate experiment scope (fun θ => first θ ∩ second θ) where
  risk := min 1 (left.risk+right.risk)
  nonnegative := le_min (by norm_num) (add_nonneg left.nonnegative right.nonnegative)
  at_most_one := min_le_left _ _
  failure := by
    intro θ selected
    letI := experiment.probability θ (scope.admitted selected)
    rw [Set.compl_inter]
    apply le_min
    · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
    · exact (measureReal_union_le _ _).trans (add_le_add (left.failure θ selected) (right.failure θ selected))

/- Composition with a GENERAL conforming variational certificate for every
   execution. The ideal estimator identity and output evaluation error are
   explicit. This cannot be justified by checking only the observed candidate. -/
noncomputable def NumericalApproximation.fromFEM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (problem : Ω → VariationalProblem V) (approximation : (ω : Ω) → ConformingApproximation (problem ω))
    (fem : (ω : Ω) → FEMCertificate (problem ω) (approximation ω)) (output : V →L[ℝ] ℝ)
    (computed evaluation : Ω → ℝ) (evaluationNonnegative : ∀ ω,0 ≤ evaluation ω)
    (idealIdentity : ∀ ω,ideal.estimate ω=output (fem ω).wellPosed.solution)
    (evaluated : ∀ ω,|output ((approximation ω).candidate : V)-computed ω| ≤ evaluation ω) :
    NumericalApproximation experiment scope ideal :=
  NumericalApproximation.deterministic computed (fun ω => ‖output‖*(fem ω).error+evaluation ω)
    (fun ω => add_nonneg (mul_nonneg (norm_nonneg _) (fem ω).error_nonnegative) (evaluationNonnegative ω))
    (by intro ω; rw [idealIdentity ω,abs_sub_comm]; exact (fem ω).output_sound output _ _ (evaluated ω))

theorem StatisticalCertificate.transport_risk_lower {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal) (numerical : NumericalApproximation experiment scope ideal) :
    statistical.risk ≤ (statistical.transport numerical).risk :=
  le_min statistical.risk_at_most_one (le_add_of_nonneg_right numerical.risk_nonnegative)

theorem StatisticalCertificate.deterministic_transport_risk {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal) (computed radius : Ω → ℝ)
    (nonnegative : ∀ ω,0 ≤ radius ω) (bound : ∀ ω,|computed ω-ideal.estimate ω| ≤ radius ω) :
    (statistical.transport (NumericalApproximation.deterministic computed radius nonnegative bound)).risk=statistical.risk := by
  change min 1 (statistical.risk+0)=statistical.risk
  rw [add_zero,min_eq_right statistical.risk_at_most_one]

/- This checked constructor is an end-to-end general certificate composition.
   All mathematical FEM obligations and the SAME-law statistical theorem must
   be supplied; a future wire profile must reconstruct these proof objects. -/
noncomputable def StatisticalCertificate.fromFEM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {experiment : LawFamily Θ Ω} {scope : Scope experiment} {ideal : Procedure experiment}
    (statistical : StatisticalCertificate experiment scope ideal)
    (problem : Ω → VariationalProblem V) (approximation : (ω : Ω) → ConformingApproximation (problem ω))
    (fem : (ω : Ω) → FEMCertificate (problem ω) (approximation ω)) (output : V →L[ℝ] ℝ)
    (computed evaluation : Ω → ℝ) (evaluationNonnegative : ∀ ω,0 ≤ evaluation ω)
    (idealIdentity : ∀ ω,ideal.estimate ω=output (fem ω).wellPosed.solution)
    (evaluated : ∀ ω,|output ((approximation ω).candidate : V)-computed ω| ≤ evaluation ω) :
    StatisticalCertificate experiment scope
      (NumericalApproximation.fromFEM (scope := scope) problem approximation fem output computed evaluation evaluationNonnegative idealIdentity evaluated).procedure :=
  statistical.transport (NumericalApproximation.fromFEM (scope := scope) problem approximation fem output computed evaluation evaluationNonnegative idealIdentity evaluated)

#print axioms StatisticalCertificate.transport_risk_lower
#print axioms StatisticalCertificate.deterministic_transport_risk
#print axioms StatisticalCertificate.fromFEM
#print axioms StatisticalCertificate.transport
#print axioms NumericalApproximation.deterministic
#print axioms StatisticalCertificate.shiftTarget
#print axioms EventCertificate.joint
#print axioms NumericalApproximation.fromFEM
end SciCert.Scientific.General
