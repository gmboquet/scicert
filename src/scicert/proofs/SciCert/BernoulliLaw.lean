import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import SciCert.BoundedMean

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SciCert.Bernoulli

/-- The exact parameter class declared by the fixed-N Bernoulli profile. -/
abbrev Parameter := Set.Icc (0 : ℝ) 1

noncomputable def marginal (θ : Parameter) : Measure Bool :=
  (PMF.bernoulli ⟨θ.val, θ.property.1⟩ (by exact_mod_cast θ.property.2)).toMeasure

instance marginal_probability (θ : Parameter) : IsProbabilityMeasure (marginal θ) := by
  unfold marginal
  infer_instance

lemma marginal_true (θ : Parameter) : marginal θ {true} = ENNReal.ofReal θ.val := by
  simp [marginal,ENNReal.ofReal_eq_coe_nnreal θ.property.1]

/-- Product law on every retained draw, without enumerating the 2^N traces. -/
noncomputable def law (n : ℕ) (θ : Parameter) : Measure (Fin n → Bool) :=
  Measure.pi (fun _ : Fin n ↦ marginal θ)

instance law_probability (n : ℕ) (θ : Parameter) : IsProbabilityMeasure (law n θ) := by
  unfold law
  infer_instance

def output (q : ℝ) (bit : Bool) : ℝ := cond bit q 0

def sample (n : ℕ) (q : ℝ) (i : Fin n) (ω : Fin n → Bool) : ℝ := output q (ω i)

lemma output_measurable (q : ℝ) : Measurable (output q) := measurable_of_finite _

lemma output_expectation (θ : Parameter) (q : ℝ) :
    ∫ bit, output q bit ∂marginal θ = θ.val * q := by
  simp [marginal, PMF.integral_eq_sum, output]

lemma sample_independent (n : ℕ) (θ : Parameter) (q : ℝ) :
    iIndepFun (sample n q) (law n θ) := by
  exact iIndepFun_pi (fun _ ↦ (output_measurable q).aemeasurable)

lemma sample_measurable (n : ℕ) (q : ℝ) (i : Fin n) : Measurable (sample n q i) := by
  exact (output_measurable q).comp (measurable_pi_apply i)

lemma sample_expectation (n : ℕ) (θ : Parameter) (q : ℝ) (i : Fin n) :
    ∫ ω, sample n q i ω ∂law n θ = θ.val * q := by
  rw [← output_expectation θ q]
  have h := integral_map (μ := law n θ) (measurable_pi_apply i).aemeasurable
    (output_measurable q).aestronglyMeasurable
  have preserving := measurePreserving_eval (fun _ : Fin n ↦ marginal θ) i
  have mapped : (law n θ).map (fun ω ↦ ω i) = marginal θ := preserving.map_eq
  rw [mapped] at h
  exact h.symm

lemma sample_bounded (n : ℕ) (q a b : ℝ) (ha0 : a ≤ 0) (h0b : 0 ≤ b)
    (haq : a ≤ q) (hqb : q ≤ b) (i : Fin n) (ω : Fin n → Bool) :
    sample n q i ω ∈ Set.Icc a b := by
  cases h : ω i <;> simp [sample,output,h,ha0,h0b,haq,hqb]

/-- The declared law and mean, with all possible enclosing execution traces.
    This result does not assert that a recorded process sampled the product law. -/
theorem enclosed_mean (n : ℕ) (hn : 0 < n) (θ : Parameter)
    (q a b radius δ : ℝ) (lower upper : Fin n → (Fin n → Bool) → ℝ)
    (hab : a < b) (ha0 : a ≤ 0) (h0b : 0 ≤ b) (haq : a ≤ q) (hqb : q ≤ b)
    (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (enclosure : ∀ i ω, lower i ω ≤ sample n q i ω ∧ sample n q i ω ≤ upper i ω)
    (witness : 2 / δ ≤ Real.exp (2 * n * radius ^ 2 / (b-a)^2)) :
    (law n θ).real {ω | ¬ ((∑ i, lower i ω) / (n : ℝ) - radius ≤ θ.val*q ∧
      θ.val*q ≤ (∑ i, upper i ω) / (n : ℝ) + radius)} ≤ δ := by
  exact SciCert.Analysis.certified_enclosed_mean (law n θ) n hn (sample n q) lower upper
    a b (θ.val*q) radius δ hab hradius hδ (sample_independent n θ q)
    (fun i ↦ (sample_measurable n q i).aemeasurable)
    (fun i ↦ Filter.Eventually.of_forall (sample_bounded n q a b ha0 h0b haq hqb i))
    (sample_expectation n θ q) enclosure witness

end SciCert.Bernoulli
