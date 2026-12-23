import SciCert.Statistics.BoundedIID
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Change of measure over a finite measurable partition of an arbitrary
probability space. The space itself need not be finite or discrete. Proposal
support is required for the certified integrand, not asserted from a label. -/
namespace SciCert.Statistics.StratifiedProposal
open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω}

structure Partition (μ : Measure Ω) where
  cell : ι → Set Ω
  measurable : ∀ i, MeasurableSet (cell i)
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  covers : (⋃ i, cell i) = Set.univ
  mass : ι → ℝ
  positive : ∀ i, 0 < mass i
  mass_eq : ∀ i, μ.real (cell i) = mass i

theorem Partition.mass_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Partition (ι := ι) μ) :
    ∑ i, p.mass i = 1 := by
  rw [← funext p.mass_eq, ← measureReal_iUnion_fintype p.disjoint p.measurable, p.covers]
  simp

noncomputable def proposal (μ : Measure Ω) (p : Partition (ι := ι) μ) (q : ι → ℝ) : Measure Ω :=
  ∑ i, (Real.toNNReal (q i / p.mass i)) • μ.restrict (p.cell i)

instance (μ : Measure Ω) [IsFiniteMeasure μ] (p : Partition (ι := ι) μ) (q : ι → ℝ) :
    IsFiniteMeasure (proposal μ p q) := by unfold proposal; infer_instance

theorem proposal_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Partition (ι := ι) μ) (q : ι → ℝ) (nonnegative : ∀ i, 0 ≤ q i)
    (normalized : ∑ i, q i = 1) : IsProbabilityMeasure (proposal μ p q) := by
  have total : (proposal μ p q).real Set.univ = 1 := by
    simp only [proposal, measureReal_def, Measure.finset_sum_apply, Measure.smul_apply,
      Measure.restrict_apply_univ]
    change (∑ i, (↑(Real.toNNReal (q i / p.mass i)) : ℝ≥0∞) * μ (p.cell i)).toReal = 1
    rw [ENNReal.toReal_sum (fun i _ => by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]
    change (∑ i, ((Real.toNNReal (q i / p.mass i) : ℝ) * μ.real (p.cell i))) = 1
    simp_rw [Real.coe_toNNReal _ (div_nonneg (nonnegative _) (p.positive _).le), p.mass_eq]
    convert normalized using 1
    apply Finset.sum_congr rfl
    intro i _
    exact div_mul_cancel₀ _ (p.positive i).ne'
  apply isProbabilityMeasure_iff.mpr
  rw [← ofReal_measureReal, total]
  simp

noncomputable def weighted (p : Partition (ι := ι) μ) (q : ι → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, (p.cell i).indicator (fun x => p.mass i / q i * f x) x

theorem weighted_on (p : Partition (ι := ι) μ) (q : ι → ℝ) (f : Ω → ℝ)
    (i : ι) (x : Ω) (member : x ∈ p.cell i) :
    weighted p q f x = p.mass i / q i * f x := by
  classical
  unfold weighted
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem member _
  · intro j _ different
    exact Set.indicator_of_notMem (fun other => (Set.disjoint_left.mp (p.disjoint different)) other member) _
  · simp

theorem weighted_integrable (μ : Measure Ω) (p : Partition (ι := ι) μ)
    (q : ι → ℝ) (f : Ω → ℝ) (integrable : Integrable f μ) :
    Integrable (weighted p q f) μ := by
  apply integrable_finset_sum
  intro i _
  exact (integrable.const_mul _).indicator (p.measurable i)

theorem weighted_measurable (p : Partition (ι := ι) μ) (q : ι → ℝ)
    (f : Ω → ℝ) (measurable : Measurable f) : Measurable (weighted p q f) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable.const_mul _).indicator (p.measurable i)

theorem weighted_mono (p : Partition (ι := ι) μ) (q : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ q i) (f g : Ω → ℝ) (bound : ∀ x, f x ≤ g x) (x : Ω) :
    weighted p q f x ≤ weighted p q g x := by
  classical
  apply Finset.sum_le_sum
  intro i _
  by_cases member : x ∈ p.cell i
  · simp only [Set.indicator_of_mem member]
    exact mul_le_mul_of_nonneg_left (bound x) (div_nonneg (p.positive i).le (nonnegative i))
  · simp [Set.indicator_of_notMem member]

theorem weighted_range (p : Partition (ι := ι) μ) (q : ι → ℝ) (f : Ω → ℝ) (upper : ℝ)
    (bound : ∀ i x, x ∈ p.cell i → p.mass i / q i * f x ∈ Set.Icc (0 : ℝ) upper) (x : Ω) :
    weighted p q f x ∈ Set.Icc (0 : ℝ) upper := by
  have covered : x ∈ ⋃ i, p.cell i := by rw [p.covers]; trivial
  obtain ⟨i,member⟩ := Set.mem_iUnion.mp covered
  rw [weighted_on p q f i x member]
  exact bound i x member

/-- A zero proposal mass is permitted only when this entire stratum contributes
zero to the target integrand. Division-by-zero defaults never supply support. -/
theorem integral_weighted (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Partition (ι := ι) μ) (q : ι → ℝ) (nonnegative : ∀ i, 0 ≤ q i)
    (f : Ω → ℝ) (integrable : Integrable f μ)
    (support : ∀ i, q i = 0 → ∀ x ∈ p.cell i, f x = 0) :
    (∫ x, weighted p q f x ∂proposal μ p q) = ∫ x, f x ∂μ := by
  have weightedInt := weighted_integrable μ p q f integrable
  have perCell (i : ι) : (∫ x in p.cell i, weighted p q f x ∂μ) =
      p.mass i / q i * ∫ x in p.cell i, f x ∂μ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (p.measurable i)
    intro x hx
    exact weighted_on p q f i x hx
  unfold proposal
  rw [integral_finset_sum_measure (fun i _ => (weightedInt.restrict).smul_measure_nnreal)]
  simp only [integral_smul_nnreal_measure, perCell]
  change (∑ i, (Real.toNNReal (q i / p.mass i) : ℝ) *
    (p.mass i / q i * ∫ x in p.cell i, f x ∂μ)) = ∫ x, f x ∂μ
  have each (i : ι) : (Real.toNNReal (q i / p.mass i) : ℝ) *
      (p.mass i / q i * ∫ x in p.cell i, f x ∂μ) = ∫ x in p.cell i, f x ∂μ := by
    rw [Real.coe_toNNReal _ (div_nonneg (nonnegative i) (p.positive i).le)]
    by_cases zero : q i = 0
    · have vanishes : (∫ x in p.cell i, f x ∂μ) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero (fun x hx => support i zero x hx)
      simp [zero, vanishes]
    · field_simp [(p.positive i).ne', zero]
  simp_rw [each]
  rw [← integral_iUnion_fintype p.measurable p.disjoint (fun _ => integrable.restrict), p.covers]
  simp

#print axioms Partition.mass_sum
#print axioms proposal_probability
#print axioms weighted_on
#print axioms weighted_integrable
#print axioms weighted_measurable
#print axioms weighted_mono
#print axioms weighted_range
#print axioms integral_weighted
end SciCert.Statistics.StratifiedProposal
