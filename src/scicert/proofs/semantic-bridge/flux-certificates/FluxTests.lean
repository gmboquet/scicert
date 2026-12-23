import FluxStatistics
import FluxProfile

namespace SciCert.Scientific.Flux
open SciCert.Scientific.General MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section

def scalarProblem (t : ℝ) : VariationalProblem ℝ where
  form := (4 : ℝ) • LinearMap.mul ℝ ℝ
  load := (4*t) • LinearMap.id

def scalarConstitutive (t : ℝ) : Constitutive (scalarProblem t) ℝ where
  gradient := (2 : ℝ) • LinearMap.id
  identity := by intro u v;change 4*(u*v)=(2*v)*(2*u);ring

def scalarWellPosed (t : ℝ) : WellPosed (scalarProblem t) where
  solution := t
  equation := by intro v;change 4*(t*v)=(4*t)*v;ring
  coercivity := 4
  positive := by norm_num
  coercive := by intro v;change 4*‖v‖^2≤4*(v*v);rw [Real.norm_eq_abs,sq_abs];ring_nf;exact le_rfl

def scalarEquilibrium (t : ℝ) : Equilibrated (scalarConstitutive t) where
  flux := 2*t
  equation := by intro v;change (2*v)*(2*t)=(4*t)*v;ring

noncomputable def scalarCertificate (t : ℝ) : Certificate (scalarConstitutive t) (t-1/4) where
  wellPosed := scalarWellPosed t
  equilibrated := scalarEquilibrium t
  radius := 1/2
  nonnegative := by norm_num
  majorant := by
    change ‖2*t-2*(t-1/4)‖≤(1/2 : ℝ)
    have h : 2*t-2*(t-1/4)=(1/2 : ℝ) := by ring
    rw [h,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]

theorem scalar_error (t : ℝ) : (scalarCertificate t).error=1/4 := by
  change (1/2 : ℝ)/Real.sqrt 4=1/4
  rw [(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num : (4:ℝ)=2^2)]
  norm_num

/- Incorrect reuse of the dual-residual denominator would certify 1/8 while
   the actual state error is 1/4. This regression distinguishes the rules. -/
theorem residual_denominator_unsound_for_flux (t : ℝ) :
    (scalarCertificate t).radius/(scalarCertificate t).wellPosed.coercivity <
      ‖(scalarCertificate t).wellPosed.solution-(t-1/4)‖ := by
  change (1/2 : ℝ)/4<‖t-(t-1/4)‖
  have h : t-(t-1/4)=(1/4 : ℝ) := by ring
  rw [h,Real.norm_eq_abs];norm_num

/- An actual two-point probability law, a nonempty scope, and a nonzero
   statistical failure probability. No independence or sampling claim is
   inferred: this is a small fully proved composition example. -/
instance : MeasurableSpace Bool := ⊤
def coinLaw : Measure Bool := (1/2 : ℝ≥0∞) • Measure.dirac false+(1/2 : ℝ≥0∞) • Measure.dirac true

instance coinProbability : IsProbabilityMeasure coinLaw where
  measure_univ := by simpa [coinLaw] using ENNReal.inv_two_add_inv_two

def coinExperiment : LawFamily Unit Bool where
  admissible := Set.univ
  law := fun _ => coinLaw
  probability := fun _ _ => coinProbability

def coinScope : Scope coinExperiment := ⟨Set.univ,Set.Subset.rfl,⟨(),Set.mem_univ _⟩⟩
def idealValue (ω : Bool) : ℝ := if ω then 1 else 0
def coinProcedure : Procedure coinExperiment := ⟨idealValue,fun _ => 0,fun _ => 0,fun _ => le_rfl⟩

noncomputable def coinStatistical : StatisticalCertificate coinExperiment coinScope coinProcedure where
  risk := 1/2
  risk_nonnegative := by norm_num
  risk_at_most_one := by norm_num
  coverage := by
    intro θ _
    change coinLaw.real {ω | (0 : ℝ) < |idealValue ω-0|} ≤ 1/2
    have event : {ω | (0 : ℝ) < |idealValue ω-0|}=({true} : Set Bool) := by
      ext ω;cases ω <;> norm_num [idealValue]
    rw [event]
    simp [coinLaw,Measure.real,Measure.add_apply,Measure.smul_apply]

noncomputable def coinComposed := statisticalCertificate coinStatistical
  (fun ω => scalarProblem (idealValue ω)) (fun ω => scalarConstitutive (idealValue ω))
  (fun ω => idealValue ω-1/4) (fun ω => scalarCertificate (idealValue ω))
  (ContinuousLinearMap.id ℝ ℝ) (fun ω => idealValue ω-1/4) (fun _ => 0)
  (fun _ => le_rfl) (fun _ => rfl) (by intro ω;simp)

theorem coin_composed_risk : coinComposed.risk=1/2 := by
  exact statistical_risk_preserved _ _ _ _ _ _ _ _ _ _ _

theorem coin_composed_coverage : ∀ θ ∈ coinScope.selected,
    SciCert.Scientific.Statistical.Coverage (coinExperiment.law θ)
      (fun ω => idealValue ω-1/4) 0 (fun _ => 1/4) (1/2) := by
  intro θ selected
  have h := coinComposed.coverage θ selected
  norm_num [coinComposed,statisticalCertificate,numericalApproximation,
    NumericalApproximation.procedure,NumericalApproximation.deterministic,StatisticalCertificate.transport,
    coinProcedure,coinStatistical,scalar_error] at h
  exact h

#print axioms scalar_error
#print axioms residual_denominator_unsound_for_flux
#print axioms coinStatistical
#print axioms coin_composed_risk
#print axioms coin_composed_coverage
end
end SciCert.Scientific.Flux
