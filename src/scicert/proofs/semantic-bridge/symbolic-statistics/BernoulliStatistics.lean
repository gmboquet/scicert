import StatisticalCertificates
import SciCert.BernoulliLaw

namespace SciCert.Scientific.SymbolicStatistics
open MeasureTheory SciCert.Scientific.General
open scoped BigOperators

/- The parameter is the ENTIRE real interval [0,1], and a path is a function
   Fin n -> Bool. No enumeration of parameters or 2^n paths enters the proof. -/
noncomputable def experiment (n : Nat) : LawFamily SciCert.Bernoulli.Parameter (Fin n → Bool) :=
  ⟨Set.univ,SciCert.Bernoulli.law n,fun _ _ => inferInstance⟩
noncomputable def wholeScope (n : Nat) : Scope (experiment n) :=
  ⟨Set.univ,fun _ _ => Set.mem_univ _,⟨⟨0,by constructor <;> norm_num⟩,Set.mem_univ _⟩⟩

def bitValue (zero one : ℝ) (bit : Bool) : ℝ := if bit then one else zero
noncomputable def average (n : Nat) (zero one : ℝ) (path : Fin n → Bool) : ℝ :=
  (∑ i,bitValue zero one (path i))/(n : ℝ)
def target (zero one : ℝ) (θ : SciCert.Bernoulli.Parameter) : ℝ := zero+θ.val*(one-zero)

theorem bitValue_affine (zero one : ℝ) (bit : Bool) :
    bitValue zero one bit=zero+SciCert.Bernoulli.output (one-zero) bit := by
  cases bit <;> simp [bitValue,SciCert.Bernoulli.output]

theorem average_affine (n : Nat) (positive : 0<n) (zero one : ℝ) (path : Fin n → Bool) :
    average n zero one path=zero+(∑ i,SciCert.Bernoulli.sample n (one-zero) i path)/(n : ℝ) := by
  simp only [average,bitValue_affine,SciCert.Bernoulli.sample,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_div]
  have hn : (n : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
  field_simp


theorem average_expectation (n : Nat) (positive : 0<n) (zero one : ℝ) (θ : SciCert.Bernoulli.Parameter) :
    (∫ path,average n zero one path ∂SciCert.Bernoulli.law n θ)=target zero one θ := by
  letI := SciCert.Bernoulli.law_probability n θ
  simp_rw [average_affine n positive]
  rw [integral_add (integrable_const _) (Integrable.of_finite),integral_div,integral_finset_sum Finset.univ (fun _ _ => Integrable.of_finite)]
  simp only [integral_const,SciCert.Bernoulli.sample_expectation,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (n : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt positive
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  unfold target
  field_simp

noncomputable def idealProcedure (n : Nat) (zero one radius : ℝ) (nonnegative : 0≤radius) : Procedure (experiment n) :=
  ⟨average n zero one,target zero one,fun _ => radius,fun _ => nonnegative⟩

/- The range and exponential witness are mathematical obligations. A source
   generator must prove them from owned exact witnesses, never packet code. -/
noncomputable def idealCertificate (n : Nat) (positive : 0<n) (zero one lower upper radius risk : ℝ)
    (width : lower<upper) (zeroRange : zero∈Set.Icc lower upper) (oneRange : one∈Set.Icc lower upper)
    (nonnegative : 0≤radius) (riskPositive : 0<risk) (riskBound : risk≤1)
    (exponential : 2/risk≤Real.exp (2*n*radius^2/(upper-lower)^2)) :
    StatisticalCertificate (experiment n) (wholeScope n) (idealProcedure n zero one radius nonnegative) where
  risk := risk
  risk_nonnegative := riskPositive.le
  risk_at_most_one := riskBound
  coverage := by
    intro θ _
    letI := SciCert.Bernoulli.law_probability n θ
    have width' : lower-zero<upper-zero := by linarith
    have concentration := SciCert.Analysis.bounded_mean_tail (SciCert.Bernoulli.law n θ) n positive
      (SciCert.Bernoulli.sample n (one-zero)) (lower-zero) (upper-zero) (θ.val*(one-zero)) radius width' nonnegative
      (SciCert.Bernoulli.sample_independent n θ (one-zero))
      (fun i => (SciCert.Bernoulli.sample_measurable n (one-zero) i).aemeasurable)
      (fun i => Filter.Eventually.of_forall (SciCert.Bernoulli.sample_bounded n (one-zero) (lower-zero) (upper-zero)
        (by linarith [zeroRange.1]) (by linarith [zeroRange.2]) (by linarith [oneRange.1]) (by linarith [oneRange.2]) i))
      (SciCert.Bernoulli.sample_expectation n θ (one-zero))
    have widthEq : (upper-zero)-(lower-zero)=upper-lower := by ring
    rw [widthEq] at concentration
    have tail := SciCert.Analysis.exponential_tail_from_lower (2*n*radius^2/(upper-lower)^2) risk riskPositive exponential
    have bound : (SciCert.Bernoulli.law n θ).real
        {path | radius< |(∑ i,SciCert.Bernoulli.sample n (one-zero) i path)/(n : ℝ)-θ.val*(one-zero)|}≤risk := by
      exact concentration.trans (by simpa only [neg_mul,neg_div] using tail)
    change (SciCert.Bernoulli.law n θ).real {path | radius< |average n zero one path-target zero one θ|}≤risk
    have event : {path | radius< |average n zero one path-target zero one θ|}=
        {path | radius< |(∑ i,SciCert.Bernoulli.sample n (one-zero) i path)/(n : ℝ)-θ.val*(one-zero)|} := by
      ext path
      have shift : average n zero one path-target zero one θ=
          (∑ i,SciCert.Bernoulli.sample n (one-zero) i path)/(n : ℝ)-θ.val*(one-zero) := by
        rw [average_affine n positive]
        unfold target
        ring
      simp only [Set.mem_setOf_eq,shift]
    rw [event]
    exact bound

#print axioms bitValue_affine
#print axioms average_affine
#print axioms average_expectation
#print axioms idealCertificate
end SciCert.Scientific.SymbolicStatistics
