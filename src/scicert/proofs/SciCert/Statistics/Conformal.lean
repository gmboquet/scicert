import SciCert.Analysis
import SciCert.Scientific.Measures
import Mathlib.Data.Finset.Max

namespace SciCert.Statistics.Conformal
open scoped BigOperators
open MeasureTheory ProbabilityTheory SciCert.Scientific.Measures

noncomputable def lessCount {N : Nat} (s : Fin N → ℝ) (i : Fin N) : Nat :=
  (Finset.univ.filter (fun j => s j < s i)).card

theorem lessCount_cast {N : Nat} (s : Fin N → ℝ) (i : Fin N) :
    (lessCount s i : ℝ) = ∑ j, if s j < s i then (1 : ℝ) else 0 := by
  classical
  unfold lessCount
  rw [Finset.card_filter]
  push_cast
  rfl

theorem lessCount_permutation {N : Nat} (s : Fin N → ℝ) (π : Equiv.Perm (Fin N)) (i : Fin N) :
    lessCount (fun j => s (π j)) i = lessCount s (π i) := by
  classical
  unfold lessCount
  refine Finset.card_bij (fun j _ => π j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro a _ b _ same
    exact π.injective same
  · intro j hj
    refine ⟨π.symm j,?_,by simp⟩
    simpa using hj

theorem bad_count_bound {N : Nat} (s : Fin N → ℝ) (k : Nat) :
    (Finset.univ.filter (fun i => k ≤ lessCount s i)).card ≤ N-k := by
  classical
  let bad := Finset.univ.filter (fun i => k ≤ lessCount s i)
  by_cases nonempty : bad.Nonempty
  · obtain ⟨i,hi,minimal⟩ := bad.exists_min_image s nonempty
    let below := Finset.univ.filter (fun j => s j < s i)
    have lower : k ≤ below.card := (Finset.mem_filter.mp hi).2
    have disjoint : Disjoint bad below := by
      apply Finset.disjoint_left.mpr
      intro j hj hb
      exact (not_lt_of_ge (minimal j hj)) (Finset.mem_filter.mp hb).2
    have total := (bad ∪ below).card_le_univ
    rw [Finset.card_union_of_disjoint disjoint,Fintype.card_fin] at total
    change bad.card ≤ N-k
    omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    change bad.card ≤ N-k
    simp [empty]

theorem measurable_lessCount {N : Nat} (i : Fin N) :
    Measurable (fun s : Fin N → ℝ => (lessCount s i : ℝ)) := by
  classical
  simp_rw [lessCount_cast]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    measurable_const measurable_const

def badEvent {N : Nat} (k : Nat) (i : Fin N) : Set (Fin N → ℝ) := {s | k ≤ lessCount s i}

theorem measurable_badEvent {N : Nat} (k : Nat) (i : Fin N) : MeasurableSet (badEvent k i) := by
  have same : badEvent k i = {s : Fin N → ℝ | (k : ℝ) ≤ (lessCount s i : ℝ)} := by
    ext s
    simp [badEvent]
  rw [same]
  exact measurableSet_le measurable_const (measurable_lessCount i)

def Exchangeable {N : Nat} (ν : Measure (Fin N → ℝ)) : Prop :=
  ∀ π : Equiv.Perm (Fin N), ν.map (fun s i => s (π i)) = ν

theorem equal_rank_risk {N : Nat} (ν : Measure (Fin N → ℝ))
    (exchangeable : Exchangeable ν) (k : Nat) (i j : Fin N) :
    ν.real (badEvent k i) = ν.real (badEvent k j) := by
  let π := Equiv.swap j i
  have measurable : Measurable (fun s : Fin N → ℝ => fun l => s (π l)) := by fun_prop
  have preimage : (fun s : Fin N → ℝ => fun l => s (π l)) ⁻¹' badEvent k j = badEvent k i := by
    ext s
    simp [badEvent,lessCount_permutation,π]
  have mapped := exchangeable π
  have identity := congrArg (fun μ : Measure (Fin N → ℝ) => μ.real (badEvent k j)) mapped
  change ((ν.map (fun s : Fin N → ℝ => fun l => s (π l))) (badEvent k j)).toReal = _ at identity
  rw [Measure.map_apply measurable (measurable_badEvent k j),preimage] at identity
  exact identity

theorem rank_coverage {N : Nat} (ν : Measure (Fin N → ℝ)) [IsProbabilityMeasure ν]
    (exchangeable : Exchangeable ν) (k : Nat) (test : Fin N) :
    ν.real (badEvent k test) ≤ ((N-k : Nat) : ℝ)/(N : ℝ) := by
  classical
  let f : Fin N → (Fin N → ℝ) → ℝ := fun i => (badEvent k i).indicator (fun _ => (1 : ℝ))
  have integrable (i : Fin N) : Integrable (f i) ν :=
    (integrable_const 1).indicator (measurable_badEvent k i)
  have integral (i : Fin N) : (∫ s, f i s ∂ν) = ν.real (badEvent k i) :=
    integral_indicator_one (measurable_badEvent k i)
  have count (s : Fin N → ℝ) : (∑ i, f i s) =
      ((Finset.univ.filter (fun i => k ≤ lessCount s i)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,Set.indicator_apply,badEvent,Set.mem_setOf_eq]
  have bound : (N : ℝ)*ν.real (badEvent k test) ≤ ((N-k : Nat) : ℝ) := by
    calc
      _ = ∑ i : Fin N, ν.real (badEvent k i) := by
        simp only [equal_rank_risk ν exchangeable k _ test,Finset.sum_const,Finset.card_univ,
          Fintype.card_fin,nsmul_eq_mul]
      _ = ∫ s, ∑ i, f i s ∂ν := by rw [integral_finset_sum _ (fun i _ => integrable i)]; simp_rw [integral]
      _ ≤ ∫ _s : Fin N → ℝ, (((N-k : Nat) : ℝ)) ∂ν := by
        apply integral_mono (integrable_finset_sum _ (fun i _ => integrable i)) (integrable_const _)
        intro s
        change (∑ i, f i s) ≤ ((N-k : Nat) : ℝ)
        rw [count]
        exact_mod_cast bad_count_bound s k
      _ = _ := by simp
  have positive : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt test.isLt
  apply (le_div_iff₀ positive).mpr
  simpa [mul_comm] using bound

noncomputable def numericalCount {N : Nat} (t : Fin N → ℝ) (test : Fin N) (calError testError : ℝ) : Nat :=
  ((Finset.univ.erase test).filter (fun j => t j+calError+testError < t test)).card

theorem numerical_rank_bound {N : Nat} (s t : Fin N → ℝ) (test : Fin N)
    (calError testError : ℝ) (calibration : ∀ j, j ≠ test → |t j-s j| ≤ calError)
    (testing : |t test-s test| ≤ testError) :
    numericalCount t test calError testError ≤ lessCount s test := by
  classical
  apply Finset.card_le_card
  intro j hj
  have known := Finset.mem_filter.mp hj
  have index := (Finset.mem_erase.mp known.1).1
  have a := abs_le.mp (calibration j index)
  have b := abs_le.mp testing
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _,by linarith [known.2,a.1,b.2]⟩

theorem constant_exchangeable (N : Nat) (value : ℝ) :
    Exchangeable (Measure.dirac (fun _ : Fin N => value)) := by
  intro π
  rw [Measure.map_dirac (by fun_prop)]

theorem full_set_count {N : Nat} (t : Fin N → ℝ) (test : Fin N) (a b : ℝ) :
    numericalCount t test a b < N := by
  classical
  have bound := Finset.card_filter_le (Finset.univ.erase test) (fun j => t j+a+b < t test)
  have erased : (Finset.univ.erase test).card = N-1 := by simp
  rw [erased] at bound
  have positive : 0 < N := Nat.zero_lt_of_lt test.isLt
  unfold numericalCount
  omega

structure Claim where
  outputType : Ty
  calibration : Nat
  rank : Nat
  calibrationError : ℚ
  testError : ℚ
  risk : ℚ
  deriving DecidableEq

def Valid (c : Claim) : Prop := c.outputType.Valid ∧ 0 < c.calibration ∧
  0 < c.rank ∧ c.rank ≤ c.calibration+1 ∧ 0 ≤ c.calibrationError ∧ 0 ≤ c.testError ∧
  0 < c.risk ∧ c.risk ≤ 1 ∧
  (((c.calibration+1-c.rank : Nat) : ℚ)/(c.calibration+1 : ℚ)) ≤ c.risk
instance (c : Claim) : Decidable (Valid c) := by unfold Valid; infer_instance

abbrev Index (c : Claim) := Fin (c.calibration+1)
def Claim.test (c : Claim) : Index c := Fin.last c.calibration

def Claim.ScoreCoverage (c : Claim) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S T : Index c → Ω → ℝ), AEMeasurable (fun ω i => S i ω) μ →
    Exchangeable (μ.map (fun ω i => S i ω)) →
    (∀ j ω, j ≠ c.test → |T j ω-S j ω| ≤ (c.calibrationError : ℝ)) →
    (∀ ω, |T c.test ω-S c.test ω| ≤ (c.testError : ℝ)) →
    μ.real {ω | c.rank ≤ numericalCount (fun j => T j ω) c.test c.calibrationError c.testError} ≤ (c.risk : ℝ)

theorem score_coverage (c : Claim) (valid : Valid c) : c.ScoreCoverage := by
  intro Ω _ μ _ S T measurable exchangeable calibration testing
  let ν := μ.map (fun ω i => S i ω)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable
  have exact := rank_coverage ν exchangeable c.rank c.test
  have realMap : ν.real (badEvent c.rank c.test) =
      μ.real {ω | c.rank ≤ lessCount (fun j => S j ω) c.test} := by
    unfold ν
    change ((μ.map (fun ω i => S i ω)) (badEvent c.rank c.test)).toReal = _
    rw [Measure.map_apply_of_aemeasurable measurable (measurable_badEvent c.rank c.test)]
    rfl
  rw [realMap] at exact
  have budget : (((c.calibration+1-c.rank : Nat) : ℝ)/((c.calibration+1 : Nat) : ℝ)) ≤ (c.risk : ℝ) := by
    have h := valid.2.2.2.2.2.2.2.2
    have realBound : (((((c.calibration+1-c.rank : Nat) : ℚ)/(c.calibration+1 : ℚ)) : ℚ) : ℝ) ≤ (c.risk : ℝ) := by
      exact_mod_cast h
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Nat.cast_add,Nat.cast_one] using realBound
  apply (measureReal_mono ?_).trans (exact.trans budget)
  intro ω outside
  exact outside.trans (numerical_rank_bound (fun j => S j ω) (fun j => T j ω) c.test
    c.calibrationError c.testError (fun j different => calibration j ω different) (testing ω))

def Claim.Coverage (c : Claim) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (response predictor numerical : Index c → Ω → Value c.outputType ℝ),
    AEMeasurable (fun ω i => |(response i ω).value-(predictor i ω).value|) μ →
    Exchangeable (μ.map (fun ω i => |(response i ω).value-(predictor i ω).value|)) →
    (∀ j ω, j ≠ c.test → |(numerical j ω).value-(predictor j ω).value| ≤ (c.calibrationError : ℝ)) →
    (∀ ω, |(numerical c.test ω).value-(predictor c.test ω).value| ≤ (c.testError : ℝ)) →
    μ.real {ω | c.rank ≤ numericalCount
      (fun j => |(response j ω).value-(numerical j ω).value|) c.test c.calibrationError c.testError} ≤ (c.risk : ℝ)

theorem residual_error (y exact numerical : ℝ) : abs (abs (y-numerical)-abs (y-exact)) ≤ |numerical-exact| := by
  have bound := abs_abs_sub_abs_le_abs_sub (y-numerical) (y-exact)
  have same : (y-numerical)-(y-exact) = -(numerical-exact) := by ring
  simpa only [same,abs_neg] using bound

theorem coverage (c : Claim) (valid : Valid c) : c.Coverage := by
  intro Ω _ μ _ response predictor numerical measurable exchangeable calibration testing
  apply score_coverage c valid μ
    (fun i ω => |(response i ω).value-(predictor i ω).value|)
    (fun i ω => |(response i ω).value-(numerical i ω).value|) measurable exchangeable
  · intro j ω different
    exact (residual_error _ _ _).trans (calibration j ω different)
  · intro ω
    exact (residual_error _ _ _).trans (testing ω)

#print axioms lessCount_cast
#print axioms lessCount_permutation
#print axioms bad_count_bound
#print axioms measurable_lessCount
#print axioms measurable_badEvent
#print axioms equal_rank_risk
#print axioms rank_coverage
#print axioms numerical_rank_bound
#print axioms constant_exchangeable
#print axioms full_set_count
#print axioms score_coverage
#print axioms residual_error
#print axioms coverage
end SciCert.Statistics.Conformal
