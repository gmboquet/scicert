import SciCert.Statistics.BoundedIID
import SciCert.Scientific.Measures
import Mathlib.Analysis.SpecificLimits.Normed

namespace SciCert.Statistics.Sequential
open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory SciCert.Scientific.Measures

structure Claim where
  outputType : Ty
  variance : ℚ
  intercept : ℚ
  slope : ℚ
  numericalError : ℚ
  risk : ℚ
  deriving DecidableEq

structure Witness where
  prefactor : ℚ
  decay : ℚ
  prefactorDegree : Nat
  decayDegree : Nat
  deriving DecidableEq

def Valid (c : Claim) (w : Witness) : Prop :=
  c.outputType.Valid ∧ 0 < c.variance ∧ 0 ≤ c.intercept ∧ 0 < c.slope ∧
  0 ≤ c.numericalError ∧ 0 < c.risk ∧ c.risk ≤ 1 ∧
  0 < w.prefactor ∧ w.prefactor ≤ 1 ∧ 0 < w.decay ∧ w.decay < 1 ∧
  w.prefactorDegree ≤ 32 ∧ w.decayDegree ≤ 32 ∧
  1/w.prefactor ≤ BoundedIID.taylor w.prefactorDegree (c.intercept*c.slope/c.variance) ∧
  1/w.decay ≤ BoundedIID.taylor w.decayDegree (c.slope^2/(2*c.variance)) ∧
  2*w.prefactor*w.decay/(1-w.decay) ≤ c.risk
instance (c : Claim) (w : Witness) : Decidable (Valid c w) := by unfold Valid; infer_instance

def Claim.radius (c : Claim) (n : Nat) : ℚ :=
  c.numericalError + c.slope + c.intercept/(n+1)

noncomputable def Claim.estimate (c : Claim) {Ω : Type}
    (Y : ℕ → Ω → Value c.outputType ℝ) (n : Nat) (ω : Ω) : Value c.outputType ℝ :=
  ⟨(∑ i ∈ Finset.range (n+1), (Y i ω).value)/((n+1 : Nat) : ℝ)⟩

def Claim.Coverage (c : Claim) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → Value c.outputType ℝ) (mean : Value c.outputType ℝ)
    (v : ℝ≥0), (v : ℝ) = (c.variance : ℝ) →
    Adapted ℱ (fun i ω => (X i ω).value-mean.value) →
    HasSubgaussianMGF (fun ω => (X 0 ω).value-mean.value) v μ →
    (∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω => (X (i+1) ω).value-mean.value) v μ) →
    (∀ i ω, |(Y i ω).value-(X i ω).value| ≤ (c.numericalError : ℝ)) →
    μ.real {ω | ∃ n, ¬ ((c.estimate Y n ω).value-(c.radius n : ℝ) ≤ mean.value ∧
      mean.value ≤ (c.estimate Y n ω).value+(c.radius n : ℝ))} ≤ (c.risk : ℝ)

theorem exp_neg_bound (z p : ℝ) (hz : 0 ≤ z) (hp : 0 < p) (d : Nat)
    (h : 1/p ≤ ∑ k ∈ Finset.range (d+1), z^k/(k.factorial : ℝ)) :
    Real.exp (-z) ≤ p := by
  have bound := SciCert.Analysis.taylor_exp_lower z (1/p) d hz h
  have product : 1 ≤ p*Real.exp z := by
    simpa [mul_comm] using (div_le_iff₀ hp).mp bound
  have divided : 1/Real.exp z ≤ p := (div_le_iff₀ (Real.exp_pos z)).mpr product
  simpa [Real.exp_neg,one_div] using divided

theorem linear_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (v : ℝ≥0) (a b p q : ℝ) (n : Nat)
    (hn : 0 < n) (hv : 0 < (v : ℝ)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (_hq : 0 ≤ q)
    (prefactor : Real.exp (-(a*b/(v : ℝ))) ≤ p)
    (decay : Real.exp (-(b^2/(2*(v : ℝ)))) ≤ q)
    (subG : HasSubgaussianMGF Z (n*v) μ) :
    μ.real {ω | a+b*n ≤ |Z ω|} ≤ 2*p*q^n := by
  have nr : (0 : ℝ) < n := by exact_mod_cast hn
  have raw := SciCert.Analysis.absolute_tail μ Z (n*v) subG (a+b*n) (by positivity)
  have exponent : -(a+b*(n : ℝ))^2/(2*((n*v : ℝ≥0) : ℝ)) ≤
      -(a*b/(v : ℝ)) + (n : ℝ)*(-(b^2/(2*(v : ℝ)))) := by
    simp only [NNReal.coe_mul,NNReal.coe_natCast]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*((n : ℝ)*(v : ℝ)))).mpr
    field_simp
    nlinarith [sq_nonneg a]
  have eb := Real.exp_le_exp.mpr exponent
  rw [Real.exp_add,Real.exp_nat_mul] at eb
  have product : Real.exp (-(a*b/(v : ℝ))) * Real.exp (-(b^2/(2*(v : ℝ))))^n ≤ p*q^n :=
    mul_le_mul prefactor (pow_le_pow_left₀ (Real.exp_nonneg _) decay n) (by positivity) hp
  exact raw.trans (by nlinarith [eb.trans product])

theorem countable_risk_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : ℕ → Set Ω) (weights : ℕ → ℝ)
    (nonnegative : ∀ n, 0 ≤ weights n) (summable : Summable weights)
    (bounds : ∀ n, μ.real (E n) ≤ weights n) :
    μ.real (⋃ n, E n) ≤ ∑' n, weights n := by
  have bound : μ (⋃ n, E n) ≤ ENNReal.ofReal (∑' n, weights n) := by
    apply (measure_iUnion_le E).trans
    rw [ENNReal.ofReal_tsum_of_nonneg nonnegative summable]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (bounds n)
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg nonnegative) bound

theorem geometric_risk (p q : ℝ) (_hp : 0 ≤ p) (hq : 0 ≤ q) (small : q < 1) :
    Summable (fun n : Nat => 2*p*q^(n+1)) ∧
      (∑' n : Nat, 2*p*q^(n+1)) = 2*p*q/(1-q) := by
  have sum := summable_geometric_of_lt_one hq small
  constructor
  · simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using sum.mul_left (2*p*q)
  · simp_rw [pow_succ,mul_comm (_^_) q,← mul_assoc]
    rw [tsum_mul_left,tsum_geometric_of_lt_one hq small]
    ring

theorem kernel_variance_mono {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {κ : Kernel Ω' Ω} {ν : Measure Ω'} {X : Ω → ℝ} {v w : ℝ≥0}
    (h : Kernel.HasSubgaussianMGF X v κ ν) (le : v ≤ w) :
    Kernel.HasSubgaussianMGF X w κ ν := by
  refine ⟨h.integrable_exp_mul,?_⟩
  filter_upwards [h.mgf_le] with ω hω t
  apply (hω t).trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast le) (sq_nonneg t)) (by norm_num)

theorem zero_subgaussian {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (v : ℝ≥0) : HasSubgaussianMGF (fun _ : Ω => (0 : ℝ)) v μ := by
  apply HasSubgaussianMGF_iff_kernel.mpr
  exact kernel_variance_mono (HasSubgaussianMGF_iff_kernel.mp HasSubgaussianMGF.fun_zero) (zero_le v)

theorem zero_conditional {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (i : Nat) (v : ℝ≥0) : HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun _ : Ω => (0 : ℝ)) v μ := by
  have h := HasCondSubgaussianMGF.fun_zero (m := ℱ i) (hm := ℱ.le i) (μ := μ)
  unfold HasCondSubgaussianMGF at h ⊢
  refine ⟨h.integrable_exp_mul,?_⟩
  filter_upwards [h.mgf_le] with ω hω t
  apply (hω t).trans
  apply Real.exp_le_exp.mpr
  simp only [NNReal.coe_zero,zero_mul,zero_div]
  positivity

/-- The probabilistic premise class admits constant processes for every proxy
and filtration. This establishes mathematical nonvacuity, not actual sampling. -/
theorem constant_process_admissible {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    {ty : Ty} (mean : Value ty ℝ) (v : ℝ≥0) :
    Adapted ℱ (fun (_ : Nat) (_ : Ω) => mean.value-mean.value) ∧
    HasSubgaussianMGF (fun _ : Ω => mean.value-mean.value) v μ ∧
    ∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun _ : Ω => mean.value-mean.value) v μ := by
  simp only [sub_self]
  refine ⟨?_,zero_subgaussian μ v,fun i => zero_conditional μ ℱ i v⟩
  intro i
  exact stronglyMeasurable_const

theorem coverage (c : Claim) (w : Witness) (valid : Valid c w) : c.Coverage := by
  rcases valid with ⟨typeValid,variance,intercept,slope,error,risk,riskOne,
    prefixPos,prefixOne,decayPos,decayOne,prefactorDegree,decayDegree,prefactor,decay,budget⟩
  intro Ω _ _ μ _ ℱ X Y mean v variance_eq adapted initial conditional numerical
  have vr : (0 : ℝ) < v := by rw [variance_eq]; exact_mod_cast variance
  have ar : (0 : ℝ) ≤ c.intercept := by exact_mod_cast intercept
  have br : (0 : ℝ) ≤ c.slope := by exact_mod_cast slope.le
  have pr : (0 : ℝ) < w.prefactor := by exact_mod_cast prefixPos
  have qr : (0 : ℝ) < w.decay := by exact_mod_cast decayPos
  have qOne : (w.decay : ℝ) < 1 := by exact_mod_cast decayOne
  have prefixReal : 1/(w.prefactor : ℝ) ≤ ∑ k ∈ Finset.range (w.prefactorDegree+1),
      ((c.intercept : ℝ)*c.slope/c.variance)^k/(k.factorial : ℝ) := by
    have h : (1 : ℝ)/(w.prefactor : ℝ) ≤
        (BoundedIID.taylor w.prefactorDegree (c.intercept*c.slope/c.variance) : ℝ) := by exact_mod_cast prefactor
    simpa [BoundedIID.taylor] using h
  have decayReal : 1/(w.decay : ℝ) ≤ ∑ k ∈ Finset.range (w.decayDegree+1),
      ((c.slope : ℝ)^2/(2*c.variance))^k/(k.factorial : ℝ) := by
    have h : (1 : ℝ)/(w.decay : ℝ) ≤
        (BoundedIID.taylor w.decayDegree (c.slope^2/(2*c.variance)) : ℝ) := by exact_mod_cast decay
    simpa [BoundedIID.taylor] using h
  have ep := exp_neg_bound ((c.intercept : ℝ)*c.slope/c.variance) w.prefactor
    (by positivity) pr w.prefactorDegree prefixReal
  have eq := exp_neg_bound ((c.slope : ℝ)^2/(2*c.variance)) w.decay
    (by positivity) qr w.decayDegree decayReal
  let E := fun n => {ω | (c.intercept : ℝ)+c.slope*(n+1 : Nat) ≤
    |∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value)|}
  have tail (n : Nat) : μ.real (E n) ≤ 2*(w.prefactor : ℝ)*(w.decay : ℝ)^(n+1) := by
    have subG := HasSubgaussianMGF_sum_of_HasCondSubgaussianMGF (μ := μ) (cY := fun _ => v) adapted initial (n+1)
      (fun i _ => conditional i)
    have normalized : (∑ _i ∈ Finset.range (n+1), v) = (n+1 : Nat)*v := by simp
    rw [normalized] at subG
    exact linear_tail μ _ v c.intercept c.slope w.prefactor w.decay (n+1)
      (Nat.succ_pos _) vr ar br pr.le qr.le (by simpa [variance_eq] using ep)
      (by simpa [variance_eq] using eq) subG
  have series := geometric_risk w.prefactor w.decay pr.le qr.le qOne
  have union := countable_risk_bound μ E (fun n => 2*(w.prefactor : ℝ)*(w.decay : ℝ)^(n+1))
    (fun _ => by positivity) series.1 tail
  rw [series.2] at union
  have budgetReal : 2*(w.prefactor : ℝ)*w.decay/(1-w.decay) ≤ (c.risk : ℝ) := by exact_mod_cast budget
  apply (measureReal_mono ?_).trans (union.trans budgetReal)
  rintro ω ⟨n,outside⟩
  apply Set.mem_iUnion.mpr
  refine ⟨n,?_⟩
  by_contra notTail
  have inside : |∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value)| <
      (c.intercept : ℝ)+c.slope*(n+1 : Nat) := lt_of_not_ge notTail
  have nr : (0 : ℝ) < (n+1 : Nat) := by positivity
  have approximation : |∑ i ∈ Finset.range (n+1), ((Y i ω).value-(X i ω).value)| ≤
      (n+1 : Nat)*(c.numericalError : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (n+1)) => numerical i ω)
  have split : (∑ i ∈ Finset.range (n+1), ((Y i ω).value-mean.value)) =
      (∑ i ∈ Finset.range (n+1), ((Y i ω).value-(X i ω).value)) +
      ∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  have total := (abs_add_le _ _).trans (add_le_add approximation inside.le)
  rw [← split] at total
  have average : (∑ i ∈ Finset.range (n+1), ((Y i ω).value-mean.value)) =
      (n+1 : Nat)*((c.estimate Y n ω).value-mean.value) := by
    simp only [Claim.estimate,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [average,abs_mul,abs_of_pos nr] at total
  apply outside
  have radius : (c.radius n : ℝ) = c.numericalError+c.slope+c.intercept/(n+1 : Nat) := by simp [Claim.radius]
  have bound : |(c.estimate Y n ω).value-mean.value| ≤ (c.radius n : ℝ) := by
    have scaled : (n+1 : Nat)*(c.radius n : ℝ) =
        (n+1 : Nat)*(c.numericalError : ℝ) + (c.intercept+c.slope*(n+1 : Nat)) := by
      rw [radius]
      field_simp; ring
    apply (mul_le_mul_iff_right₀ nr).mp
    rw [scaled]
    exact total
  obtain ⟨lower,upper⟩ := abs_le.mp bound
  constructor <;> linarith

theorem stopped_coverage (c : Claim) (proof : c.Coverage) :
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → Value c.outputType ℝ) (mean : Value c.outputType ℝ) (v : ℝ≥0)
    (τ : Ω → Nat), (v : ℝ) = (c.variance : ℝ) →
    Adapted ℱ (fun i ω => (X i ω).value-mean.value) →
    HasSubgaussianMGF (fun ω => (X 0 ω).value-mean.value) v μ →
    (∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω => (X (i+1) ω).value-mean.value) v μ) →
    (∀ i ω, |(Y i ω).value-(X i ω).value| ≤ (c.numericalError : ℝ)) →
    μ.real {ω | ¬ ((c.estimate Y (τ ω) ω).value-(c.radius (τ ω) : ℝ) ≤ mean.value ∧
      mean.value ≤ (c.estimate Y (τ ω) ω).value+(c.radius (τ ω) : ℝ))} ≤ (c.risk : ℝ) := by
  intro Ω _ _ μ _ ℱ X Y mean v τ variance adapted initial conditional numerical
  have base := proof μ ℱ X Y mean v variance adapted initial conditional numerical
  apply (measureReal_mono ?_).trans base
  intro ω outside
  exact ⟨τ ω,outside⟩

#print axioms exp_neg_bound
#print axioms linear_tail
#print axioms countable_risk_bound
#print axioms geometric_risk
#print axioms coverage
#print axioms stopped_coverage
#print axioms kernel_variance_mono
#print axioms zero_subgaussian
#print axioms zero_conditional
#print axioms constant_process_admissible
end SciCert.Statistics.Sequential
