import SciCert.Statistics.StratifiedProposal
import Mathlib.Probability.Independence.Basic

namespace SciCert.Statistics.Importance
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open StratifiedProposal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

noncomputable def samples (ν : Measure Ω) (n : Nat) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ => ν)

instance (ν : Measure Ω) [IsProbabilityMeasure ν] (n : Nat) :
    IsProbabilityMeasure (samples ν n) := by unfold samples; infer_instance

/-- A general non-enumerative importance-sampling theorem. Numerical event
classification is enclosed per draw, rather than assigned a false Lipschitz
probability error. Independence is required only for the proposal draws. -/
theorem enclosed_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (partition : Partition (ι := ι) μ) (q : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ q i) (normalized : ∑ i, q i = 1)
    (f lower upper : Ω → ℝ) (measurable : Measurable f) (integrable : Integrable f μ)
    (support : ∀ i, q i = 0 → ∀ x ∈ partition.cell i, f x = 0)
    (p : BoundedIID.Parameters) (valid : BoundedIID.Valid p)
    (range : ∀ x, weighted partition q f x ∈ Set.Icc (p.lower : ℝ) (p.upper : ℝ))
    (enclosure : ∀ x, lower x ≤ weighted partition q f x ∧ weighted partition q f x ≤ upper x) :
    (samples (proposal μ partition q) p.count).real
      {z | ¬ ((∑ i, lower (z i))/(p.count : ℝ)-(p.totalRadius : ℝ) ≤ (∫ x, f x ∂μ) ∧
        (∫ x, f x ∂μ) ≤ (∑ i, upper (z i))/(p.count : ℝ)+(p.totalRadius : ℝ))} ≤ (p.risk : ℝ) := by
  let ν := proposal μ partition q
  letI : IsProbabilityMeasure ν := proposal_probability μ partition q nonnegative normalized
  let X := weighted partition q f
  have measured : Measurable X := weighted_measurable partition q f measurable
  have independent : iIndepFun (fun i (z : Fin p.count → Ω) => X (z i)) (samples ν p.count) :=
    iIndepFun_pi (μ := fun _ : Fin p.count => ν) (X := fun _ => X) (fun _ => measured.aemeasurable)
  have expectation (i : Fin p.count) : (∫ z, X (z i) ∂samples ν p.count) = ∫ x, f x ∂μ := by
    have mapped := integral_map (μ := Measure.pi (fun _ : Fin p.count => ν))
      (φ := fun z : Fin p.count → Ω => z i) (f := X)
      (measurable_pi_apply i).aemeasurable measured.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin p.count => ν) i).map_eq] at mapped
    exact mapped.symm.trans (integral_weighted μ partition q nonnegative f integrable support)
  have base := SciCert.Analysis.certified_enclosed_mean (samples ν p.count) p.count valid.1
    (fun i z => X (z i)) (fun i z => lower (z i)) (fun i z => upper (z i))
    (p.lower : ℝ) (p.upper : ℝ) (∫ x, f x ∂μ) (p.samplingRadius : ℝ) (p.risk : ℝ)
    (by exact_mod_cast valid.2.1) (by exact_mod_cast valid.2.2.2.1)
    (by exact_mod_cast valid.2.2.2.2.1) independent
    (fun i => (measured.comp (measurable_pi_apply i)).aemeasurable)
    (fun i => Filter.Eventually.of_forall (fun z => range (z i))) expectation
    (fun i z => enclosure (z i)) (BoundedIID.exponential_witness_sound p valid)
  have radius : (p.samplingRadius : ℝ) ≤ (p.totalRadius : ℝ) := by
    have e : (0 : ℝ) ≤ (p.numericalError : ℝ) := by exact_mod_cast valid.2.2.1
    have budget : (p.samplingRadius : ℝ)+(p.numericalError : ℝ) ≤ (p.totalRadius : ℝ) := by
      exact_mod_cast valid.2.2.2.2.2.2.1
    linarith
  apply (measureReal_mono ?_).trans base
  intro z failed covered
  apply failed
  constructor <;> linarith [covered.1,covered.2]

theorem clip_probability {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (lower upper : Ξ → ℝ) (target risk : ℝ)
    (nonnegative : 0 ≤ target) (atMostOne : target ≤ 1)
    (coverage : ν.real {z | ¬ (lower z ≤ target ∧ target ≤ upper z)} ≤ risk) :
    ν.real {z | ¬ (max 0 (lower z) ≤ target ∧ target ≤ min 1 (upper z))} ≤ risk := by
  apply (measureReal_mono ?_).trans coverage
  intro z failed covered
  exact failed ⟨max_le nonnegative covered.1, le_min atMostOne covered.2⟩

#print axioms enclosed_mean
#print axioms clip_probability
end SciCert.Statistics.Importance
