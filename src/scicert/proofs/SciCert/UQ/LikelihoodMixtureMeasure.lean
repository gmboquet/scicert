import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Algebra.BigOperators.Fin

/-! A finite weighted likelihood mixture on a shared state space. Each
component retains its index and its original within-component measure. -/
namespace SciCert.UQ.LikelihoodMixtureMeasure

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

variable {X ι : Type*} [MeasurableSpace X] [MeasurableSpace ι] [Fintype ι]

structure Component (X : Type*) [MeasurableSpace X] where
  prior : Measure X
  likelihood : X → ℝ
  weight : ℝ

private def embedding (i : ι) (x : X) : ι × X := (i,x)

private theorem embedding_measurable (i : ι) : Measurable (embedding (X := X) i) :=
  measurable_const.prodMk measurable_id

private def density (c : Component X) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (c.likelihood x)

private def componentMeasure (i : ι) (c : Component X) : Measure (ι × X) :=
  ENNReal.ofReal c.weight • Measure.map (embedding i) (c.prior.withDensity (density c))

def joint (c : ι → Component X) : Measure (ι × X) :=
  ∑ i, componentMeasure i (c i)

def posterior (c : ι → Component X) : Measure (ι × X) :=
  ((joint c) univ)⁻¹ • joint c

private theorem component_integral (i : ι) (c : Component X) {g : ι × X → ℝ}
    (measured : Measurable g) (hw : 0 ≤ c.weight) (nonnegative : ∀ x, 0 ≤ c.likelihood x)
    (likelihood : Integrable c.likelihood c.prior)
    (product : Integrable (fun x => c.likelihood x * g (i,x)) c.prior) :
    Integrable g (componentMeasure i c) ∧
      (∫ z, g z ∂componentMeasure i c) =
        c.weight * ∫ x, c.likelihood x * g (i,x) ∂c.prior := by
  have hd : AEMeasurable (density c) c.prior := likelihood.aemeasurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂c.prior, density c x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have realDensity (x : X) : (density c x).toReal = c.likelihood x :=
    ENNReal.toReal_ofReal (nonnegative x)
  have component : Integrable (g ∘ embedding i) (c.prior.withDensity (density c)) := by
    apply (integrable_withDensity_iff_integrable_smul₀' hd hf).2
    simpa only [Function.comp_apply,embedding,realDensity,smul_eq_mul] using product
  refine ⟨?_,?_⟩
  · exact ((integrable_map_measure measured.aestronglyMeasurable
      (embedding_measurable i).aemeasurable).2 component).smul_measure ENNReal.ofReal_ne_top
  · rw [componentMeasure,integral_smul_measure,ENNReal.toReal_ofReal hw,smul_eq_mul,
      integral_map (embedding_measurable i).aemeasurable measured.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hd hf]
    simp only [realDensity,embedding,smul_eq_mul]

theorem joint_integral (c : ι → Component X) (g : ι × X → ℝ)
    (measured : Measurable g) (hw : ∀ i, 0 ≤ (c i).weight)
    (nonnegative : ∀ i x, 0 ≤ (c i).likelihood x)
    (likelihood : ∀ i, Integrable (c i).likelihood (c i).prior)
    (product : ∀ i, Integrable (fun x => (c i).likelihood x * g (i,x)) (c i).prior) :
    (∫ z, g z ∂joint c) = ∑ i, (c i).weight * ∫ x, (c i).likelihood x * g (i,x) ∂(c i).prior := by
  have row (i : ι) := component_integral i (c i) measured (hw i) (nonnegative i) (likelihood i) (product i)
  unfold joint
  rw [integral_finset_sum_measure (fun i _ => (row i).1)]
  exact Finset.sum_congr rfl (fun i _ => (row i).2)

theorem joint_mass (c : ι → Component X) (hw : ∀ i, 0 ≤ (c i).weight)
    (nonnegative : ∀ i x, 0 ≤ (c i).likelihood x)
    (likelihood : ∀ i, Integrable (c i).likelihood (c i).prior) :
    (joint c).real univ = ∑ i, (c i).weight * ∫ x, (c i).likelihood x ∂(c i).prior := by
  simpa only [integral_const,smul_eq_mul,mul_one] using
    joint_integral c (fun _ => 1) measurable_const hw nonnegative likelihood
      (fun i => by simpa only [mul_one] using likelihood i)

theorem joint_finite (c : ι → Component X) (hw : ∀ i, 0 ≤ (c i).weight)
    (nonnegative : ∀ i x, 0 ≤ (c i).likelihood x)
    (likelihood : ∀ i, Integrable (c i).likelihood (c i).prior) :
    joint c univ ≠ ∞ := by
  have each (i : ι) : Integrable (fun _ => (1 : ℝ)) (componentMeasure i (c i)) :=
    (component_integral i (c i) (g := fun _ => 1) measurable_const (hw i) (nonnegative i) (likelihood i)
      (by simpa only [mul_one] using likelihood i)).1
  have whole : Integrable (fun _ => (1 : ℝ)) (joint c) := by
    unfold joint
    exact integrable_finset_sum_measure.mpr (fun i _ => each i)
  letI : IsFiniteMeasure (joint c) := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp whole
  exact measure_ne_top (joint c) univ

theorem posterior_probability (c : ι → Component X) (positive : 0 < (joint c).real univ) :
    IsProbabilityMeasure (posterior c) := by
  obtain ⟨nonzero,finite⟩ := ENNReal.toReal_pos_iff.mp positive
  refine ⟨?_⟩
  rw [posterior,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ne_of_gt nonzero) (ne_of_lt finite)

theorem posterior_integral (c : ι → Component X) (g : ι × X → ℝ) :
    (∫ z, g z ∂posterior c) = (∫ z, g z ∂joint c) / (joint c).real univ := by
  rw [posterior,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,div_eq_mul_inv]
  exact mul_comm _ _

def restrictComponents (c : ι → Component X) (event : Set (ι × X)) (i : ι) : Component X :=
  { c i with prior := (c i).prior.restrict (embedding i ⁻¹' event) }

/-- Restriction preserves each component's fitted likelihood and weight. -/
theorem joint_restrict (c : ι → Component X) {event : Set (ι × X)} (measured : MeasurableSet event) :
    joint (restrictComponents c event) = (joint c).restrict event := by
  unfold joint
  rw [← Measure.restrictₗ_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrictₗ_apply, componentMeasure, componentMeasure, Measure.restrict_smul,
    Measure.restrict_map (embedding_measurable i) measured,
    restrict_withDensity (embedding_measurable i measured)] <;> rfl

variable {κ : Type*} [MeasurableSpace κ] [Fintype κ]

def reindex (e : ι ≃ κ) (z : ι × X) : κ × X := (e z.1,z.2)

theorem reindex_measurable (e : ι ≃ κ) (he : Measurable e) : Measurable (reindex (X := X) e) :=
  (he.comp measurable_fst).prodMk measurable_snd

private theorem joint_reindex (c : ι → Component X) (d : κ → Component X)
    (e : ι ≃ κ) (he : Measurable e) (same : ∀ i, d (e i) = c i) :
    (joint c).map (reindex e) = joint d := by
  have measured : Measurable (reindex (X := X) e) := reindex_measurable e he
  unfold joint
  rw [← Measure.mapₗ_apply_of_measurable measured, map_sum]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [Measure.mapₗ_apply_of_measurable measured, same i, componentMeasure, componentMeasure,
    Measure.map_smul, Measure.map_map measured (embedding_measurable i)] <;> rfl

theorem posterior_reindex (c : ι → Component X) (d : κ → Component X)
    (e : ι ≃ κ) (he : Measurable e) (same : ∀ i, d (e i) = c i) :
    (posterior c).map (reindex e) = posterior d := by
  have push := joint_reindex c d e he same
  have total : joint d univ = joint c univ := by
    rw [← push, Measure.map_apply (reindex_measurable e he) MeasurableSet.univ, preimage_univ]
  simp only [posterior, Measure.map_smul, push, total]

/-- Normalizing a restricted fitted posterior cancels its fitted normalizer. -/
theorem posterior_restrict (c : ι → Component X) {event : Set (ι × X)} (measured : MeasurableSet event)
    (nonzero : joint c univ ≠ 0) (finite : joint c univ ≠ ∞) :
    (((posterior c).restrict event) univ)⁻¹ • (posterior c).restrict event =
      posterior (restrictComponents c event) := by
  simp only [posterior, joint_restrict c measured, Measure.restrict_smul,
    Measure.smul_apply, smul_eq_mul, smul_smul]
  rw [ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr finite)) (Or.inl (ENNReal.inv_ne_top.mpr nonzero)),
    inv_inv]
  congr 1
  rw [mul_comm (joint c univ), mul_assoc, ENNReal.mul_inv_cancel nonzero finite, mul_one]

#print axioms joint_mass
#print axioms joint_finite
#print axioms posterior_probability
#print axioms posterior_integral
#print axioms posterior_restrict
#print axioms posterior_reindex
end
end SciCert.UQ.LikelihoodMixtureMeasure
