import SciCert.Statistics.Sequential

/-! A bounded predictable-variance confidence sequence.  The geometric proxy
schedule and the multiplier are fixed by the claim before any observation.
No current or future outcome can change either one. -/

namespace SciCert.Statistics.SequentialPredictable
open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory SciCert.Scientific.Measures

structure Claim where
  outputType : Ty
  initialVariance : ℚ
  varianceDecay : ℚ
  multiplier : ℚ
  numericalError : ℚ
  risk : ℚ
  deriving DecidableEq

def Valid (c : Claim) : Prop :=
  c.outputType.Valid ∧ 0 < c.initialVariance ∧ 0 < c.varianceDecay ∧ c.varianceDecay < 1 ∧
  0 < c.multiplier ∧ 0 ≤ c.numericalError ∧ 0 < c.risk ∧ c.risk ≤ 1
instance (c : Claim) : Decidable (Valid c) := by unfold Valid; infer_instance

/-- The time-i proxy is a declared function of i, hence is prior-filtration
measurable for every filtration. -/
def Claim.proxy (c : Claim) (i : Nat) : ℚ := c.initialVariance*c.varianceDecay^i

/-- Cumulative proxy through zero-based time n (count n+1). -/
def Claim.cumulative (c : Claim) (n : Nat) : ℚ :=
  c.initialVariance*(1-c.varianceDecay^(n+1))/(1-c.varianceDecay)

/-- Twice the reciprocal of the time-n two-sided risk allocation. -/
def Claim.reciprocalRisk (c : Claim) (n : Nat) : ℚ :=
  2*(n+1)*(n+2)/c.risk

/-- Exact integer upper bound for the logarithmic term. -/
def Claim.logBound (c : Claim) (n : Nat) : ℚ :=
  ((Nat.log 2 (c.reciprocalRisk n).num.natAbs + 1 : Nat) : ℚ)

def Claim.radius (c : Claim) (n : Nat) : ℚ :=
  c.numericalError +
    (c.multiplier*(c.cumulative n)/2+(c.logBound n)/c.multiplier)/(n+1)

noncomputable def Claim.estimate (c : Claim) {Ω : Type}
    (Y : ℕ → Ω → Value c.outputType ℝ) (n : Nat) (ω : Ω) : Value c.outputType ℝ :=
  ⟨(∑ i ∈ Finset.range (n+1), (Y i ω).value)/((n+1 : Nat) : ℝ)⟩

def Claim.Coverage (c : Claim) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → Value c.outputType ℝ) (mean : Value c.outputType ℝ)
    (v : ℕ → ℝ≥0), (∀ i, (v i : ℝ) = (c.proxy i : ℝ)) →
    Adapted ℱ (fun i ω => (X i ω).value-mean.value) →
    HasSubgaussianMGF (fun ω => (X 0 ω).value-mean.value) (v 0) μ →
    (∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω => (X (i+1) ω).value-mean.value) (v (i+1)) μ) →
    (∀ i ω, |(Y i ω).value-(X i ω).value| ≤ (c.numericalError : ℝ)) →
    μ.real {ω | ∃ n, ¬ ((c.estimate Y n ω).value-(c.radius n : ℝ) ≤ mean.value ∧
      mean.value ≤ (c.estimate Y n ω).value+(c.radius n : ℝ))} ≤ (c.risk : ℝ)

/-- If x>0 and k=1+floor(log2(numerator x)), then exp(-k)<=1/x.
The denominator only makes x smaller; no real logarithm is evaluated. -/
def bitBound (x : ℚ) : Nat := Nat.log 2 x.num.natAbs + 1

theorem bit_exp_bound (x : ℚ) (hx : 0 < x) :
    Real.exp (-(bitBound x : ℝ)) ≤ 1/(x : ℝ) := by
  have numPos : 0 < x.num := Rat.num_pos.mpr hx
  have numLt : x.num.natAbs < 2 ^ bitBound x := by
    exact Nat.lt_pow_succ_log_self (by decide) x.num.natAbs
  have numReal : (x.num.natAbs : ℝ) < (2 ^ bitBound x : Nat) := by exact_mod_cast numLt
  have numCast : (x.num.natAbs : ℝ) = (x.num : ℝ) := by
    rw [Int.cast_natAbs, abs_of_pos (by exact_mod_cast numPos)]
  have denOne : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  have powNonneg : (0 : ℝ) ≤ (2 ^ bitBound x : Nat) := by positivity
  have xLe : (x : ℝ) ≤ (2 ^ bitBound x : Nat) := by
    rw [Rat.cast_def]
    apply (div_le_iff₀ (by exact_mod_cast x.den_pos : (0 : ℝ) < x.den)).mpr
    rw [← numCast]
    calc
      (x.num.natAbs : ℝ) ≤ (2 ^ bitBound x : Nat) := numReal.le
      _ ≤ (2 ^ bitBound x : Nat) * x.den := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left denOne powNonneg
  have expTwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have powExp : (2 ^ bitBound x : ℝ) ≤ Real.exp (bitBound x : ℝ) := by
    calc
      (2 ^ bitBound x : ℝ) ≤ (Real.exp 1) ^ bitBound x :=
        pow_le_pow_left₀ (by norm_num) expTwo _
      _ = Real.exp (bitBound x : ℝ) := by
        rw [← Real.exp_nat_mul]
        simp
  have positive : (0 : ℝ) < x := by exact_mod_cast hx
  rw [Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le positive (xLe.trans (by exact_mod_cast powExp))

/-- The polynomial time weights telescope, so their total is exactly risk. -/
theorem telescoping_risk (risk : ℝ) (hr : 0 ≤ risk) :
    Summable (fun n : Nat => risk/(((n : ℝ)+1)*((n : ℝ)+2))) ∧
      tsum (fun n : Nat => risk/(((n : ℝ)+1)*((n : ℝ)+2))) = risk := by
  have nonneg : ∀ n : Nat, 0 ≤ risk/(((n : ℝ)+1)*((n : ℝ)+2)) := by
    intro n; positivity
  have difference (n : Nat) : risk/(((n : ℝ)+1)*((n : ℝ)+2)) =
      risk * (1/((n : ℝ)+1) - 1/((n : ℝ)+2)) := by
    field_simp
    ring
  have partialSum (n : Nat) : (∑ i ∈ Finset.range n, risk/(((i : ℝ)+1)*((i : ℝ)+2))) =
      risk * (1 - 1/((n : ℝ)+1)) := by
    let g := fun i : Nat => 1/((i : ℝ)+1)
    calc
      (∑ i ∈ Finset.range n, risk/(((i : ℝ)+1)*((i : ℝ)+2))) =
          ∑ i ∈ Finset.range n, risk * (g i - g (i+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [difference]
        dsimp [g]
        push_cast
        ring
      _ = risk * (∑ i ∈ Finset.range n, (g i - g (i+1))) := by rw [Finset.mul_sum]
      _ = risk * (g 0 - g n) := by rw [Finset.sum_range_sub']
      _ = risk * (1 - 1/((n : ℝ)+1)) := by dsimp [g]; ring
  have limit : Filter.Tendsto
      (fun n => ∑ i ∈ Finset.range n, risk/(((i : ℝ)+1)*((i : ℝ)+2)))
      Filter.atTop (nhds risk) := by
    simp only [partialSum]
    have h : Filter.Tendsto (fun n : Nat => risk * (1 - 1/((n : ℝ)+1)))
        Filter.atTop (nhds (risk * (1 - 0))) := Filter.Tendsto.const_mul risk
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa using h
  have sum : HasSum (fun n : Nat => risk/(((n : ℝ)+1)*((n : ℝ)+2))) risk :=
    (hasSum_iff_tendsto_nat_of_nonneg nonneg risk).mpr limit
  exact ⟨sum.summable, sum.tsum_eq⟩

theorem sum_proxy (c : Claim) (decay : c.varianceDecay < 1) (n : Nat) :
    (∑ i ∈ Finset.range (n+1), (c.proxy i : ℝ)) = (c.cumulative n : ℝ) := by
  have decayReal : (c.varianceDecay : ℝ) < 1 := by exact_mod_cast decay
  have notOne : (c.varianceDecay : ℝ) ≠ 1 := ne_of_lt decayReal
  have lowerDenominator : (c.varianceDecay : ℝ)-1 ≠ 0 := sub_ne_zero.mpr notOne
  have upperDenominator : 1-(c.varianceDecay : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm notOne)
  simp only [Claim.proxy, Rat.cast_mul, Rat.cast_pow]
  rw [← Finset.mul_sum, geom_sum_eq notOne]
  simp only [Claim.cumulative, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow]
  field_simp [lowerDenominator, upperDenominator]
  ring

theorem cumulative_positive (c : Claim) (initial : 0 < c.initialVariance)
    (decayNonneg : 0 < c.varianceDecay) (decay : c.varianceDecay < 1) (n : Nat) :
    0 < (c.cumulative n : ℝ) := by
  have initialReal : (0 : ℝ) < c.initialVariance := by exact_mod_cast initial
  have decayReal : (c.varianceDecay : ℝ) < 1 := by exact_mod_cast decay
  have decayNonnegReal : (0 : ℝ) ≤ c.varianceDecay := by exact_mod_cast decayNonneg.le
  have power : (c.varianceDecay : ℝ)^(n+1) < 1 :=
    pow_lt_one₀ decayNonnegReal decayReal (Nat.succ_ne_zero n)
  simp only [Claim.cumulative, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_pow]
  exact div_pos (mul_pos initialReal (sub_pos.mpr power)) (sub_pos.mpr decayReal)

theorem predictable_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (v : ℝ≥0) (V multiplier logBound x : ℝ)
    (hv : 0 < (v : ℝ)) (hV : (v : ℝ) = V) (hm : 0 < multiplier) (hl : 0 ≤ logBound)
    (hx : 0 < x) (hexp : Real.exp (-logBound) ≤ 1/x)
    (subG : HasSubgaussianMGF Z v μ) :
    μ.real {ω | multiplier*V/2+logBound/multiplier ≤ |Z ω|} ≤ 2/x := by
  have vPos : (0 : ℝ) < V := by rw [← hV]; exact hv
  have thresholdNonneg : 0 ≤ multiplier*V/2+logBound/multiplier := by positivity
  have cross : (multiplier*V/2)*(logBound/multiplier) = V*logBound/2 := by
    field_simp
  have square : 2*V*logBound ≤ (multiplier*V/2+logBound/multiplier)^2 := by
    nlinarith [sq_nonneg (multiplier*V/2-logBound/multiplier)]
  have exponent : -(multiplier*V/2+logBound/multiplier)^2/(2*(v : ℝ)) ≤ -logBound := by
    rw [hV]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*V)).mpr
    nlinarith
  have raw := SciCert.Analysis.absolute_tail μ Z v subG _ thresholdNonneg
  calc
    μ.real {ω | multiplier*V/2+logBound/multiplier ≤ |Z ω|} ≤
        2*Real.exp (-(multiplier*V/2+logBound/multiplier)^2/(2*(v : ℝ))) := raw
    _ ≤ 2*Real.exp (-logBound) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) (by norm_num)
    _ ≤ 2/x := by
      have h := mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [mul_one_div] using h

/-- Constant centered processes show that the schedule premises are nonvacuous;
this is not an empirical coverage or actual-sampling assertion. -/
theorem constant_process_admissible {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    {ty : Ty} (mean : Value ty ℝ) (v : ℕ → ℝ≥0) :
    Adapted ℱ (fun (_ : Nat) (_ : Ω) => mean.value-mean.value) ∧
    HasSubgaussianMGF (fun _ : Ω => mean.value-mean.value) (v 0) μ ∧
    ∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun _ : Ω => mean.value-mean.value) (v (i+1)) μ := by
  simp only [sub_self]
  refine ⟨?_, Sequential.zero_subgaussian μ (v 0), fun i => Sequential.zero_conditional μ ℱ i (v (i+1))⟩
  intro i
  exact stronglyMeasurable_const

theorem coverage (c : Claim) (valid : Valid c) : c.Coverage := by
  rcases valid with ⟨typeValid,initial,decayPos,decayOne,multiplier,error,risk,riskOne⟩
  intro Ω _ _ μ _ ℱ X Y mean v schedule adapted initialMGF conditional numerical
  have initialReal : (0 : ℝ) < c.initialVariance := by exact_mod_cast initial
  have multiplierReal : (0 : ℝ) < c.multiplier := by exact_mod_cast multiplier
  have riskReal : (0 : ℝ) < c.risk := by exact_mod_cast risk
  let E := fun n => {ω | (c.multiplier : ℝ)*(c.cumulative n)/2+(c.logBound n)/c.multiplier ≤
    |∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value)|}
  have tail (n : Nat) : μ.real (E n) ≤
      (c.risk : ℝ)/(((n : ℝ)+1)*((n : ℝ)+2)) := by
    have subG := HasSubgaussianMGF_sum_of_HasCondSubgaussianMGF
      (μ := μ) (cY := v) adapted initialMGF (n+1) (fun i _ => conditional i)
    have normalized : ((∑ i ∈ Finset.range (n+1), v i : ℝ≥0) : ℝ) = (c.cumulative n : ℝ) := by
      rw [NNReal.coe_sum]
      simp_rw [schedule]
      exact sum_proxy c decayOne n
    have reciprocalPosQ : 0 < c.reciprocalRisk n := by
      unfold Claim.reciprocalRisk
      positivity
    have reciprocalPos : (0 : ℝ) < c.reciprocalRisk n := by exact_mod_cast reciprocalPosQ
    have logNonneg : (0 : ℝ) ≤ c.logBound n := by
      unfold Claim.logBound
      positivity
    have exponential : Real.exp (-(c.logBound n : ℝ)) ≤ 1/(c.reciprocalRisk n : ℝ) := by
      exact bit_exp_bound (c.reciprocalRisk n) reciprocalPosQ
    have raw := predictable_tail μ _ (∑ i ∈ Finset.range (n+1), v i)
      (c.cumulative n) c.multiplier (c.logBound n : ℝ) (c.reciprocalRisk n : ℝ)
      (by rw [normalized]; exact cumulative_positive c initial decayPos decayOne n)
      normalized multiplierReal logNonneg reciprocalPos exponential subG
    have identity : 2/(c.reciprocalRisk n : ℝ) =
        (c.risk : ℝ)/(((n : ℝ)+1)*((n : ℝ)+2)) := by
      simp only [Claim.reciprocalRisk, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
      push_cast
      field_simp
    exact raw.trans_eq identity
  have series := telescoping_risk (c.risk : ℝ) riskReal.le
  have union := Sequential.countable_risk_bound μ E
    (fun n => (c.risk : ℝ)/(((n : ℝ)+1)*((n : ℝ)+2)))
    (fun _ => by positivity) series.1 tail
  rw [series.2] at union
  apply (measureReal_mono ?_).trans union
  rintro ω ⟨n,outside⟩
  apply Set.mem_iUnion.mpr
  refine ⟨n,?_⟩
  by_contra notTail
  have inside : |∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value)| <
      (c.multiplier : ℝ)*(c.cumulative n)/2+(c.logBound n)/c.multiplier := lt_of_not_ge notTail
  have nr : (0 : ℝ) < (n+1 : Nat) := by positivity
  have approximation : |∑ i ∈ Finset.range (n+1), ((Y i ω).value-(X i ω).value)| ≤
      (n+1 : Nat)*(c.numericalError : ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.range (n+1)) => numerical i ω)
  have split : (∑ i ∈ Finset.range (n+1), ((Y i ω).value-mean.value)) =
      (∑ i ∈ Finset.range (n+1), ((Y i ω).value-(X i ω).value)) +
      ∑ i ∈ Finset.range (n+1), ((X i ω).value-mean.value) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have total := (abs_add_le _ _).trans (add_le_add approximation inside.le)
  rw [← split] at total
  have average : (∑ i ∈ Finset.range (n+1), ((Y i ω).value-mean.value)) =
      (n+1 : Nat)*((c.estimate Y n ω).value-mean.value) := by
    simp only [Claim.estimate,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [average,abs_mul,abs_of_pos nr] at total
  apply outside
  have radius : (c.radius n : ℝ) = c.numericalError+
      (c.multiplier*(c.cumulative n)/2+c.logBound n/c.multiplier)/(n+1 : Nat) := by
    simp [Claim.radius]
  have scaled : (n+1 : Nat)*(c.radius n : ℝ) =
      (n+1 : Nat)*(c.numericalError : ℝ) +
        ((c.multiplier : ℝ)*(c.cumulative n)/2+(c.logBound n)/c.multiplier) := by
    rw [radius]
    field_simp
  have bound : |(c.estimate Y n ω).value-mean.value| ≤ (c.radius n : ℝ) := by
    apply (mul_le_mul_iff_right₀ nr).mp
    rw [scaled]
    exact total
  obtain ⟨lower,upper⟩ := abs_le.mp bound
  constructor <;> linarith

theorem stopped_coverage (c : Claim) (proof : c.Coverage) :
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → Value c.outputType ℝ) (mean : Value c.outputType ℝ)
    (v : ℕ → ℝ≥0) (τ : Ω → Nat), (∀ i, (v i : ℝ) = (c.proxy i : ℝ)) →
    Adapted ℱ (fun i ω => (X i ω).value-mean.value) →
    HasSubgaussianMGF (fun ω => (X 0 ω).value-mean.value) (v 0) μ →
    (∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω => (X (i+1) ω).value-mean.value) (v (i+1)) μ) →
    (∀ i ω, |(Y i ω).value-(X i ω).value| ≤ (c.numericalError : ℝ)) →
    μ.real {ω | ¬ ((c.estimate Y (τ ω) ω).value-(c.radius (τ ω) : ℝ) ≤ mean.value ∧
      mean.value ≤ (c.estimate Y (τ ω) ω).value+(c.radius (τ ω) : ℝ))} ≤ (c.risk : ℝ) := by
  intro Ω _ _ μ _ ℱ X Y mean v τ schedule adapted initial conditional numerical
  have base := proof μ ℱ X Y mean v schedule adapted initial conditional numerical
  apply (measureReal_mono ?_).trans base
  intro ω outside
  exact ⟨τ ω,outside⟩

#print axioms bit_exp_bound
#print axioms telescoping_risk
#print axioms sum_proxy
#print axioms cumulative_positive
#print axioms predictable_tail
#print axioms coverage
#print axioms stopped_coverage
#print axioms constant_process_admissible
end SciCert.Statistics.SequentialPredictable
