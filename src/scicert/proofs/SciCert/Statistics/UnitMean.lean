import SciCert.Statistics.AffineMean
import SciCert.Scientific.Measures

namespace SciCert.Statistics.UnitMean
open scoped BigOperators
open MeasureTheory ProbabilityTheory SciCert.Scientific.Measures

structure Claim where
  base : AffineMean.Claim
  unit : SciCert.Scientific.Measures.Unit
  radius : ℚ
  risk : ℚ
  deriving DecidableEq

def Claim.qoiRadius (c : Claim) : ℚ := c.base.family.qoiRadius/c.unit.scale
def Claim.reportLower (c : Claim) : ℚ := (c.base.family.reportLower-c.unit.offset)/c.unit.scale
def Claim.reportUpper (c : Claim) : ℚ := (c.base.family.reportUpper-c.unit.offset)/c.unit.scale
def Claim.outputLower (c : Claim) : ℚ := (c.base.family.reportLower-c.base.family.qoiRadius-c.unit.offset)/c.unit.scale
def Claim.outputUpper (c : Claim) : ℚ := (c.base.family.reportUpper+c.base.family.qoiRadius-c.unit.offset)/c.unit.scale
def Claim.requiredRadius (c : Claim) : ℚ := c.base.statistics.totalRadius/c.unit.scale

def Compatible (c : Claim) : Prop :=
  c.unit.Valid ∧ c.unit.type = c.base.family.model.outputType ∧
  0 < c.base.statistics.count ∧ 0 ≤ c.base.statistics.totalRadius ∧
  c.base.statistics.totalRadius/c.unit.scale ≤ c.radius ∧
  0 ≤ c.radius ∧ c.base.statistics.risk ≤ c.risk ∧ 0 < c.risk ∧ c.risk ≤ 1
instance (c : Claim) : Decidable (Compatible c) := by unfold Compatible; infer_instance

noncomputable def Claim.report (c : Claim) (θ : c.base.family.model.Input) : Reading c.unit ℝ :=
  fromReference c.unit ⟨(c.base.family.report θ).value⟩

def Claim.denotation (c : Claim) : Prop := Compatible c ∧
  ∃ defined : c.base.family.model.Defined,
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin c.base.statistics.count → Ω → c.base.family.model.Input) (mean : Reading c.unit ℝ),
    iIndepFun (fun i ω => (c.base.family.model.output defined (Z i ω)).value) μ →
    (∀ i, AEMeasurable (fun ω => (c.base.family.model.output defined (Z i ω)).value) μ) →
    (∀ i, ∫ ω, (c.base.family.model.output defined (Z i ω)).value ∂μ = (toReference c.unit mean).value) →
    μ.real {ω | ¬ ((∑ i, (c.report (Z i ω)).value)/(c.base.statistics.count : ℝ) - (c.radius : ℝ) ≤ mean.value ∧
      mean.value ≤ (∑ i, (c.report (Z i ω)).value)/(c.base.statistics.count : ℝ) + (c.radius : ℝ))} ≤ (c.risk : ℝ)

theorem average_from_reference (n : Nat) (positive : 0 < n) (scale offset : ℝ) (nonzero : scale ≠ 0)
    (values : Fin n → ℝ) :
    (∑ i, (values i-offset)/scale)/(n : ℝ) = ((∑ i, values i)/(n : ℝ)-offset)/scale := by
  have n_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  simp only [sub_div,Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [nonzero,n_ne]

theorem compose (c : Claim) (compatible : Compatible c) (proof : c.base.denotation) : c.denotation := by
  obtain ⟨defined,coverage⟩ := proof
  refine ⟨compatible,defined,?_⟩
  intro Ω _ μ _ Z mean independent measurable expectation
  have scale_positive : (0 : ℝ) < (c.unit.scale : ℝ) := by exact_mod_cast compatible.1.2.1
  have widen : (c.base.statistics.totalRadius : ℝ)/(c.unit.scale : ℝ) ≤ (c.radius : ℝ) := by
    exact_mod_cast compatible.2.2.2.2.1
  have risk : (c.base.statistics.risk : ℝ) ≤ (c.risk : ℝ) := by
    exact_mod_cast compatible.2.2.2.2.2.2.1
  have base := coverage μ Z ⟨(toReference c.unit mean).value⟩ independent measurable expectation
  apply le_trans (le_trans (measureReal_mono ?_) base) risk
  intro ω outside inside
  apply outside
  have average := average_from_reference c.base.statistics.count compatible.2.2.1
    (c.unit.scale : ℝ) (c.unit.offset : ℝ) (ne_of_gt scale_positive)
    (fun i => (c.base.family.report (Z i ω)).value)
  change (∑ i, (c.base.family.report (Z i ω)).value)/(c.base.statistics.count : ℝ) -
      (c.base.statistics.totalRadius : ℝ) ≤ (toReference c.unit mean).value ∧
    (toReference c.unit mean).value ≤
      (∑ i, (c.base.family.report (Z i ω)).value)/(c.base.statistics.count : ℝ) +
      (c.base.statistics.totalRadius : ℝ) at inside
  change (∑ i, ((c.base.family.report (Z i ω)).value-(c.unit.offset : ℝ))/(c.unit.scale : ℝ))/(c.base.statistics.count : ℝ) -
      (c.radius : ℝ) ≤ mean.value ∧
    mean.value ≤ (∑ i, ((c.base.family.report (Z i ω)).value-(c.unit.offset : ℝ))/(c.unit.scale : ℝ))/(c.base.statistics.count : ℝ) +
      (c.radius : ℝ)
  rw [average]
  dsimp [toReference] at inside
  have scaled_radius := (div_le_iff₀ scale_positive).mp widen
  constructor
  · have lower : ((∑ i, (c.base.family.report (Z i ω)).value)/(c.base.statistics.count : ℝ) -
        (c.unit.offset : ℝ))/(c.unit.scale : ℝ) ≤ mean.value+(c.radius : ℝ) := by
      apply (div_le_iff₀ scale_positive).mpr
      nlinarith [inside.1]
    linarith
  · have upper : mean.value-(c.radius : ℝ) ≤
        ((∑ i, (c.base.family.report (Z i ω)).value)/(c.base.statistics.count : ℝ) -
          (c.unit.offset : ℝ))/(c.unit.scale : ℝ) := by
      apply (le_div_iff₀ scale_positive).mpr
      nlinarith [inside.2]
    linarith

#print axioms average_from_reference
#print axioms compose
end SciCert.Statistics.UnitMean
