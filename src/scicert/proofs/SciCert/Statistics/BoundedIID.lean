import SciCert.BoundedMean

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SciCert.Statistics.BoundedIID

structure Parameters where
  count : Nat
  lower : ℚ
  upper : ℚ
  numericalError : ℚ
  samplingRadius : ℚ
  totalRadius : ℚ
  risk : ℚ
  degree : Nat
  deriving DecidableEq

def exponent (p : Parameters) : ℚ :=
  2 * p.count * p.samplingRadius ^ 2 / (p.upper - p.lower) ^ 2

def taylor (degree : Nat) (z : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (degree + 1), z ^ k / (k.factorial : ℚ)

def Valid (p : Parameters) : Prop :=
  0 < p.count ∧ p.lower < p.upper ∧ 0 ≤ p.numericalError ∧
  0 ≤ p.samplingRadius ∧ 0 < p.risk ∧ p.risk ≤ 1 ∧
  p.samplingRadius + p.numericalError ≤ p.totalRadius ∧
  p.degree ≤ 32 ∧ 2 / p.risk ≤ taylor p.degree (exponent p)

instance (p : Parameters) : Decidable (Valid p) := by
  unfold Valid
  infer_instance

theorem taylor_cast (degree : Nat) (z : ℚ) :
    ((taylor degree z : ℚ) : ℝ) =
      ∑ k ∈ Finset.range (degree + 1), (z : ℝ) ^ k / (k.factorial : ℝ) := by
  simp [taylor]

theorem exponential_witness_sound (p : Parameters) (valid : Valid p) :
    (2 : ℝ) / (p.risk : ℝ) ≤
      Real.exp (2 * p.count * (p.samplingRadius : ℝ) ^ 2 /
        ((p.upper : ℝ) - (p.lower : ℝ)) ^ 2) := by
  rcases valid with ⟨_, _, _, _, _, _, _, _, witness⟩
  have nonnegative : (0 : ℚ) ≤ (exponent p) := by
    unfold exponent
    positivity
  have cast_exponent : (((exponent p) : ℚ) : ℝ) =
      2 * p.count * (p.samplingRadius : ℝ) ^ 2 /
        ((p.upper : ℝ) - (p.lower : ℝ)) ^ 2 := by
    simp [exponent]
  have cast_witness : (2 : ℝ) / (p.risk : ℝ) ≤ ((taylor p.degree (exponent p) : ℚ) : ℝ) := by
    exact_mod_cast witness
  have positive_real : (0 : ℝ) ≤ (((exponent p) : ℚ) : ℝ) := by
    exact_mod_cast nonnegative
  have bound := SciCert.Analysis.taylor_exp_lower ((exponent p) : ℝ)
    (2 / (p.risk : ℝ)) p.degree positive_real (by
      rw [← taylor_cast]
      exact cast_witness)
  simpa only [cast_exponent] using bound

/-- Conditional procedure coverage for every probability space, bounded real
family and uniformly enclosed numerical execution. This does not assert that
any recorded study actually satisfies the sampling or numerical premises. -/
def Coverage (p : Parameters) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Fin p.count → Ω → ℝ) (mean : ℝ),
    iIndepFun X μ →
    (∀ i, AEMeasurable (X i) μ) →
    (∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (p.lower : ℝ) (p.upper : ℝ)) →
    (∀ i, ∫ ω, X i ω ∂μ = mean) →
    (∀ i ω, |Y i ω - X i ω| ≤ (p.numericalError : ℝ)) →
    μ.real {ω | ¬ ((∑ i, Y i ω) / (p.count : ℝ) - (p.totalRadius : ℝ) ≤ mean ∧
      mean ≤ (∑ i, Y i ω) / (p.count : ℝ) + (p.totalRadius : ℝ))} ≤ (p.risk : ℝ)

theorem coverage (p : Parameters) (valid : Valid p) : Coverage p := by
  intro Ω _ μ _ X Y mean independent measurable bounded expectation numerical
  have exponential := exponential_witness_sound p valid
  rcases valid with ⟨count_pos, width, error_nonneg, radius_nonneg, risk_pos,
    _, total_bound, _, _⟩
  have width_real : (p.lower : ℝ) < (p.upper : ℝ) := by exact_mod_cast width
  have radius_real : (0 : ℝ) ≤ (p.samplingRadius : ℝ) := by exact_mod_cast radius_nonneg
  have risk_real : (0 : ℝ) < (p.risk : ℝ) := by exact_mod_cast risk_pos
  have total_real : (p.samplingRadius : ℝ) + (p.numericalError : ℝ) ≤ (p.totalRadius : ℝ) := by
    exact_mod_cast total_bound
  have enclosed : ∀ i ω,
      Y i ω - (p.numericalError : ℝ) ≤ X i ω ∧
      X i ω ≤ Y i ω + (p.numericalError : ℝ) := by
    intro i ω
    have h := abs_le.mp (numerical i ω)
    constructor <;> linarith [h.1, h.2]
  have base := SciCert.Analysis.certified_enclosed_mean μ p.count count_pos X
    (fun i ω => Y i ω - (p.numericalError : ℝ))
    (fun i ω => Y i ω + (p.numericalError : ℝ))
    (p.lower : ℝ) (p.upper : ℝ) mean (p.samplingRadius : ℝ) (p.risk : ℝ)
    width_real radius_real risk_real independent measurable bounded expectation enclosed exponential
  have count_ne : (p.count : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt count_pos
  have lower_shift (ω : Ω) :
      (∑ i : Fin p.count, (Y i ω - (p.numericalError : ℝ))) / (p.count : ℝ) =
      (∑ i, Y i ω) / (p.count : ℝ) - (p.numericalError : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [count_ne]
  have upper_shift (ω : Ω) :
      (∑ i : Fin p.count, (Y i ω + (p.numericalError : ℝ))) / (p.count : ℝ) =
      (∑ i, Y i ω) / (p.count : ℝ) + (p.numericalError : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [count_ne]
  apply le_trans (measureReal_mono ?_) base
  intro ω outside inside
  apply outside
  change (∑ i : Fin p.count, (Y i ω - (p.numericalError : ℝ))) / (p.count : ℝ) -
    (p.samplingRadius : ℝ) ≤ mean ∧ mean ≤
    (∑ i : Fin p.count, (Y i ω + (p.numericalError : ℝ))) / (p.count : ℝ) + (p.samplingRadius : ℝ) at inside
  rw [lower_shift, upper_shift] at inside
  constructor <;> linarith [inside.1, inside.2]

#print axioms exponential_witness_sound
#print axioms coverage

end SciCert.Statistics.BoundedIID
