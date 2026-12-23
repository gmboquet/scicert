import SciCert.Statistics.UniformUnit
import Mathlib.Probability.Independence.Basic

/-! Shared bounded parameter types and their concrete product-uniform law.
This component owns the law independently of any solver, FEM candidate, error
radius or statistical procedure. Zero-dimensional and fixed-coordinate boxes
are admitted without dividing by a box volume. -/
namespace SciCert.Statistics.ParameterBox
open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval
noncomputable section

structure Box (n : Nat) where
  lower : Fin n → ℚ
  upper : Fin n → ℚ

def Box.Ordered {n : Nat} (b : Box n) : Prop := ∀ i,b.lower i≤b.upper i
def Box.Contains {n : Nat} (b : Box n) (parameter : Fin n → ℝ) : Prop :=
  ∀ i,(b.lower i : ℝ)≤parameter i ∧ parameter i≤(b.upper i : ℝ)
abbrev Box.Input {n : Nat} (b : Box n) := {parameter : Fin n → ℝ // b.Contains parameter}
abbrev Noise (n : Nat) := Fin n → I

def noiseLaw (n : Nat) : Measure (Noise n) := Measure.pi (fun _ => UniformUnit.law)
instance (n : Nat) : IsProbabilityMeasure (noiseLaw n) := by unfold noiseLaw;infer_instance

def Box.input {n : Nat} (b : Box n) (ordered : b.Ordered) (u : Noise n) : b.Input :=
  ⟨fun i => (b.lower i : ℝ)+((b.upper i : ℝ)-(b.lower i : ℝ))*(u i : ℝ),by
    intro i
    have bounds : (b.lower i : ℝ)≤(b.upper i : ℝ) := by exact_mod_cast ordered i
    have lo := (u i).property.1
    have hi := (u i).property.2
    constructor <;> nlinarith⟩

@[simp] theorem Box.input_val {n : Nat} (b : Box n) (ordered : b.Ordered) (u : Noise n) (i : Fin n) :
    (b.input ordered u).val i=(b.lower i : ℝ)+((b.upper i : ℝ)-(b.lower i : ℝ))*(u i : ℝ) := rfl

theorem Box.input_nonempty {n : Nat} (b : Box n) (ordered : b.Ordered) : Nonempty b.Input := by
  refine ⟨⟨fun i => (b.lower i : ℝ),?_⟩⟩
  intro i
  refine ⟨le_rfl,?_⟩
  change (b.lower i : ℝ)≤(b.upper i : ℝ)
  exact_mod_cast ordered i

theorem Box.measurable_input {n : Nat} (b : Box n) (ordered : b.Ordered) : Measurable (b.input ordered) := by
  apply Measurable.subtype_mk
  exact measurable_pi_lambda _ (fun i => measurable_const.add
    (measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply i))))

def Box.law {n : Nat} (b : Box n) (ordered : b.Ordered) : Measure b.Input :=
  (noiseLaw n).map (b.input ordered)
instance Box.law_probability {n : Nat} (b : Box n) (ordered : b.Ordered) : IsProbabilityMeasure (b.law ordered) :=
  Measure.isProbabilityMeasure_map (b.measurable_input ordered).aemeasurable

theorem Box.law_nonzero {n : Nat} (b : Box n) (ordered : b.Ordered) : b.law ordered≠0 :=
  IsProbabilityMeasure.ne_zero _

theorem Box.law_independent {n : Nat} (b : Box n) (first second : b.Ordered) : b.law first=b.law second := rfl

theorem Box.input_fixed_coordinate {n : Nat} (b : Box n) (ordered : b.Ordered)
    (i : Fin n) (fixed : b.lower i=b.upper i) (u : Noise n) : (b.input ordered u).val i=(b.lower i : ℝ) := by
  simp [fixed]

theorem Box.coordinate_bounded {n : Nat} (b : Box n) (parameter : b.Input) (i : Fin n) :
    |parameter.val i|≤max |(b.lower i : ℝ)| |(b.upper i : ℝ)| := by
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (parameter.property i).1),
    (parameter.property i).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

theorem Box.coordinate_integrable {n : Nat} (b : Box n) (μ : Measure b.Input) [IsFiniteMeasure μ] (i : Fin n) :
    Integrable (fun parameter : b.Input => parameter.val i) μ := by
  apply (integrable_const (max |(b.lower i : ℝ)| |(b.upper i : ℝ)|)).mono'
  · exact ((measurable_pi_apply i).comp measurable_subtype_coe).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun parameter => by simpa only [Real.norm_eq_abs] using b.coordinate_bounded parameter i)

def Box.samples {n : Nat} (b : Box n) (ordered : b.Ordered) (count : Nat) :
    Measure (Fin count → b.Input) := Measure.pi (fun _ => b.law ordered)
instance Box.samples_probability {n : Nat} (b : Box n) (ordered : b.Ordered) (count : Nat) : IsProbabilityMeasure (b.samples ordered count) := by
  unfold Box.samples;infer_instance

theorem Box.independent_outputs {n : Nat} (b : Box n) (ordered : b.Ordered) (count : Nat)
    (f : b.Input → ℝ) (measurable : Measurable f) :
    iIndepFun (fun i (observations : Fin count → b.Input) => f (observations i)) (b.samples ordered count) :=
  iIndepFun_pi (μ := fun _ : Fin count => b.law ordered) (X := fun _ => f) (fun _ => measurable.aemeasurable)

theorem Box.sample_expectation {n : Nat} (b : Box n) (ordered : b.Ordered) (count : Nat)
    (f : b.Input → ℝ) (measurable : Measurable f) (i : Fin count) :
    (∫ observations,f (observations i) ∂b.samples ordered count)=∫ parameter,f parameter ∂b.law ordered := by
  have h := integral_map (μ := Measure.pi (fun _ : Fin count => b.law ordered))
    (φ := fun observations : Fin count → b.Input => observations i) (f := f)
    (measurable_pi_apply i).aemeasurable measurable.aestronglyMeasurable
  rw [(measurePreserving_eval (fun _ : Fin count => b.law ordered) i).map_eq] at h
  exact h.symm

#print axioms Box.input_val
#print axioms Box.input_nonempty
#print axioms Box.measurable_input
#print axioms Box.law_nonzero
#print axioms Box.law_independent
#print axioms Box.input_fixed_coordinate
#print axioms Box.coordinate_bounded
#print axioms Box.coordinate_integrable
#print axioms Box.independent_outputs
#print axioms Box.sample_expectation
end
end SciCert.Statistics.ParameterBox
