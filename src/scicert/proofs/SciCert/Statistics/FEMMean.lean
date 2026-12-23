import SciCert.FEM.SourceIntegral
import SciCert.Statistics.BoundedIIDSource
import SciCert.Statistics.ParameterBox
import Mathlib.Probability.Independence.Basic

/-! Actual FEM integral-output/statistical composition. Numerical/support
hypotheses are derived from the proved source family; canonical sampling uses
the same parameter-box law component as the existing affine-system profiles. -/
namespace SciCert.Statistics.FEMMean
open MeasureTheory ProbabilityTheory SciCert.FEM
open scoped BigOperators unitInterval
noncomputable section

structure Claim where
  output : Source.Integral.Claim
  statistics : BoundedIIDSource.Claim
  deriving DecidableEq

namespace Claim

abbrev Input (c : Claim) :=
  {parameter : Fin c.output.family.model.parameterCount → ℝ // c.output.family.model.InBox parameter}

instance (c : Claim) : MeasurableSpace c.Input :=
  inferInstanceAs (MeasurableSpace {parameter : Fin c.output.family.model.parameterCount → ℝ //
    c.output.family.model.InBox parameter})

def lower (c : Claim) (d : Nat) : ℚ :=
  c.output.coefficient d 0 + ∑ j : Fin c.output.family.model.parameterCount,
    min ((c.output.family.model.interval j).lower*c.output.coefficient d j.succ)
      ((c.output.family.model.interval j).upper*c.output.coefficient d j.succ)

def upper (c : Claim) (d : Nat) : ℚ :=
  c.output.coefficient d 0 + ∑ j : Fin c.output.family.model.parameterCount,
    max ((c.output.family.model.interval j).lower*c.output.coefficient d j.succ)
      ((c.output.family.model.interval j).upper*c.output.coefficient d j.succ)

def Compatible (c : Claim) (d : Nat) : Prop :=
  c.output.radius≤c.statistics.numericalError ∧
  c.statistics.lower≤c.lower d-c.output.radius ∧ c.upper d+c.output.radius≤c.statistics.upper
instance (c : Claim) (d : Nat) : Decidable (c.Compatible d) := by unfold Compatible;infer_instance

theorem product_interval {lo hi value coefficient : ℝ} (inside : lo≤value ∧ value≤hi) :
    min (lo*coefficient) (hi*coefficient)≤value*coefficient ∧
    value*coefficient≤max (lo*coefficient) (hi*coefficient) := by
  by_cases positive : 0≤coefficient
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right inside.1 positive),
      (mul_le_mul_of_nonneg_right inside.2 positive).trans (le_max_right _ _)⟩
  · have nonpositive : coefficient≤0 := (lt_of_not_ge positive).le
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right inside.2 nonpositive),
      (mul_le_mul_of_nonpos_right inside.1 nonpositive).trans (le_max_left _ _)⟩

theorem predictor_interval (c : Claim) (d : Nat) (parameter : c.Input) :
    (c.lower d : ℝ)≤c.output.predictor d parameter.val ∧
    c.output.predictor d parameter.val≤(c.upper d : ℝ) := by
  have split : c.output.predictor d parameter.val=(c.output.coefficient d 0 : ℝ)+
      ∑ j : Fin c.output.family.model.parameterCount,parameter.val j*(c.output.coefficient d j.succ : ℝ) := by
    simp [Source.Integral.Claim.predictor,Source.Family.Model.weights,Fin.sum_univ_succ]
  rw [split]
  simp only [lower,upper,Rat.cast_add,Rat.cast_sum,Rat.cast_min,Rat.cast_max,Rat.cast_mul]
  constructor
  · exact add_le_add_left (Finset.sum_le_sum (fun j _ => (product_interval (parameter.property j)).1)) _
  · exact add_le_add_left (Finset.sum_le_sum (fun j _ => (product_interval (parameter.property j)).2)) _

def Conditional (c : Claim) (d : Nat) : Prop :=
  ∃ (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)),
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Fin c.statistics.count → Ω → c.Input) (mean : ℝ),
      iIndepFun (fun i ω => c.output.target good slab (Z i ω).val) μ →
      (∀ i,AEMeasurable (fun ω => c.output.target good slab (Z i ω).val) μ) →
      (∀ i,∫ ω,c.output.target good slab (Z i ω).val ∂μ=mean) →
      μ.real {ω | ¬ ((∑ i,c.output.predictor d (Z i ω).val)/(c.statistics.count : ℝ)-
        (c.statistics.totalRadius : ℝ)≤mean ∧ mean≤
        (∑ i,c.output.predictor d (Z i ω).val)/(c.statistics.count : ℝ)+(c.statistics.totalRadius : ℝ))}≤
        (c.statistics.risk : ℝ)

theorem conditional (c : Claim) {d : Nat} (compatible : c.Compatible d)
    (output : c.output.Holds d) (statistics : c.statistics.coverage) : c.Conditional d := by
  rcases output with ⟨good,shape,nonnegative,⟨slab⟩,bounds⟩
  refine ⟨good,slab,?_⟩
  intro Ω _ μ _ Z mean independent measurable expectation
  apply statistics μ (fun i ω => c.output.target good slab (Z i ω).val)
    (fun i ω => c.output.predictor d (Z i ω).val) mean independent measurable ?_ expectation ?_
  · intro i
    apply Filter.Eventually.of_forall
    intro ω
    change (c.statistics.lower : ℝ)≤c.output.target good slab (Z i ω).val ∧
      c.output.target good slab (Z i ω).val≤(c.statistics.upper : ℝ)
    have error := abs_le.mp (bounds slab (Z i ω).val (Z i ω).property)
    have range := c.predictor_interval d (Z i ω)
    have lo : (c.statistics.lower : ℝ)≤(c.lower d : ℝ)-(c.output.radius : ℝ) := by
      exact_mod_cast compatible.2.1
    have hi : (c.upper d : ℝ)+(c.output.radius : ℝ)≤(c.statistics.upper : ℝ) := by
      exact_mod_cast compatible.2.2
    constructor <;> linarith [error.1,error.2,range.1,range.2]
  · intro i ω
    have error := bounds slab (Z i ω).val (Z i ω).property
    have budget : (c.output.radius : ℝ)≤(c.statistics.numericalError : ℝ) := by exact_mod_cast compatible.1
    have symmetric : |c.output.predictor d (Z i ω).val-c.output.target good slab (Z i ω).val|≤
        (c.output.radius : ℝ) := by simpa only [abs_sub_comm] using error
    exact symmetric.trans budget

def box (c : Claim) : ParameterBox.Box c.output.family.model.parameterCount :=
  ⟨fun i => (c.output.family.model.interval i).lower,fun i => (c.output.family.model.interval i).upper⟩
def ordered (c : Claim) {d : Nat} (good : c.output.family.model.Good d) : c.box.Ordered := good.2.1
abbrev Noise (c : Claim) := ParameterBox.Noise c.output.family.model.parameterCount
def noiseLaw (c : Claim) : Measure c.Noise := ParameterBox.noiseLaw c.output.family.model.parameterCount
instance (c : Claim) : IsProbabilityMeasure c.noiseLaw := by unfold noiseLaw;infer_instance

def input (c : Claim) {d : Nat} (good : c.output.family.model.Good d) (u : c.Noise) : c.Input :=
  c.box.input (c.ordered good) u

theorem measurable_input (c : Claim) {d : Nat} (good : c.output.family.model.Good d) :
    Measurable (c.input good) := c.box.measurable_input (c.ordered good)

def law (c : Claim) {d : Nat} (good : c.output.family.model.Good d) : Measure c.Input :=
  c.box.law (c.ordered good)
instance (c : Claim) {d : Nat} (good : c.output.family.model.Good d) : IsProbabilityMeasure (c.law good) := c.box.law_probability (c.ordered good)

theorem law_nonzero (c : Claim) {d : Nat} (good : c.output.family.model.Good d) : c.law good≠0 :=
  IsProbabilityMeasure.ne_zero _

theorem law_independent (c : Claim) {d : Nat} (first second : c.output.family.model.Good d) :
    c.law first=c.law second := rfl

theorem input_fixed_coordinate (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (i : Fin c.output.family.model.parameterCount)
    (fixed : (c.output.family.model.interval i).lower=(c.output.family.model.interval i).upper) (u : c.Noise) :
    (c.input good u).val i=((c.output.family.model.interval i).lower : ℝ) :=
  c.box.input_fixed_coordinate (c.ordered good) i fixed u

theorem target_affine (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) (parameter : c.Input) :
    c.output.target good slab parameter.val=
      ∑ i,c.output.family.model.weights parameter.val i*c.output.output good
        ((c.output.family.model.problem good).coefficient (c.output.family.model.baseStable good slab) i) :=
  (c.output.family.model.problem good).output_eq_sum _ _ _

theorem measurable_target (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) :
    Measurable (fun parameter : c.Input => c.output.target good slab parameter.val) := by
  simp_rw [c.target_affine good slab]
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul_const
  refine Fin.cases measurable_const (fun j => ?_) i
  exact (measurable_pi_apply j).comp measurable_subtype_coe

theorem target_integrable (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good))
    (μ : Measure c.Input) [IsFiniteMeasure μ] :
    Integrable (fun parameter => c.output.target good slab parameter.val) μ := by
  have weights : ∀ i,Integrable (fun parameter : c.Input => c.output.family.model.weights parameter.val i) μ := by
    intro i
    exact Fin.cases (integrable_const 1) (fun j => c.box.coordinate_integrable μ j) i
  simp_rw [c.target_affine good slab]
  exact integrable_finset_sum _ (fun i _ => (weights i).mul_const _)

noncomputable def mean (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) : ℝ :=
  ∫ parameter,c.output.target good slab parameter.val ∂c.law good

theorem mean_independent (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (first second : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) :
    c.mean good first=c.mean good second := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun parameter => c.output.target_independent good first second parameter.val)

noncomputable def samples (c : Claim) {d : Nat} (good : c.output.family.model.Good d) (n : Nat) :
    Measure (Fin n → c.Input) := c.box.samples (c.ordered good) n
instance (c : Claim) {d : Nat} (good : c.output.family.model.Good d) (n : Nat) :
    IsProbabilityMeasure (c.samples good n) := c.box.samples_probability (c.ordered good) n

theorem independent_outputs (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) (n : Nat) :
    iIndepFun (fun i (ω : Fin n → c.Input) => c.output.target good slab (ω i).val) (c.samples good n) :=
  c.box.independent_outputs (c.ordered good) n _ (c.measurable_target good slab)

theorem sample_expectation (c : Claim) {d : Nat} (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)) (n : Nat) (i : Fin n) :
    (∫ ω,c.output.target good slab (ω i).val ∂c.samples good n)=c.mean good slab := by
  exact c.box.sample_expectation (c.ordered good) n _ (c.measurable_target good slab) i

def Canonical (c : Claim) (d : Nat) : Prop :=
  ∃ (good : c.output.family.model.Good d)
    (slab : MeshVariationalBridge.Slab (c.output.family.model.mesh good)),
    (c.samples good c.statistics.count).real {ω | ¬
      ((∑ i,c.output.predictor d (ω i).val)/(c.statistics.count : ℝ)-(c.statistics.totalRadius : ℝ)≤c.mean good slab ∧
        c.mean good slab≤(∑ i,c.output.predictor d (ω i).val)/(c.statistics.count : ℝ)+(c.statistics.totalRadius : ℝ))}≤
      (c.statistics.risk : ℝ)

theorem canonical (c : Claim) {d : Nat} (conditional : c.Conditional d) : c.Canonical d := by
  rcases conditional with ⟨good,slab,coverage⟩
  refine ⟨good,slab,?_⟩
  apply coverage (c.samples good c.statistics.count) (fun i ω => ω i) (c.mean good slab)
  · exact c.independent_outputs good slab _
  · intro i
    exact ((c.measurable_target good slab).comp (measurable_pi_apply i)).aemeasurable
  · exact c.sample_expectation good slab _

#print axioms product_interval
#print axioms predictor_interval
#print axioms conditional
#print axioms measurable_input
#print axioms law_nonzero
#print axioms law_independent
#print axioms input_fixed_coordinate
#print axioms target_affine
#print axioms measurable_target
#print axioms target_integrable
#print axioms mean_independent
#print axioms independent_outputs
#print axioms sample_expectation
#print axioms canonical
end Claim

structure BoxClaim where
  base : Claim
  deriving DecidableEq

def BoxClaim.denotation (c : BoxClaim) (d : Nat) : Prop := c.base.Conditional d ∧ c.base.Canonical d

theorem BoxClaim.compose (c : BoxClaim) {d : Nat} (conditional : c.base.Conditional d) : c.denotation d :=
  ⟨conditional,c.base.canonical conditional⟩

#print axioms BoxClaim.compose
end
end SciCert.Statistics.FEMMean
