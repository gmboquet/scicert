import SciCert.General.AffineFamily
import SciCert.Statistics.BoundedIIDSource

namespace SciCert.Statistics.AffineMean
open scoped BigOperators
open MeasureTheory ProbabilityTheory SciCert.General

structure Claim where
  family : AffineFamily.Claim
  statistics : BoundedIIDSource.Claim
  deriving DecidableEq

def Compatible (c : Claim) : Prop :=
  c.family.qoiRadius ≤ c.statistics.numericalError ∧
  c.statistics.lower ≤ c.family.reportLower-c.family.qoiRadius ∧
  c.family.reportUpper+c.family.qoiRadius ≤ c.statistics.upper
instance (c : Claim) : Decidable (Compatible c) := by unfold Compatible; infer_instance

/-- Sampling and common expectation remain explicit hypotheses. Uniform
numerical accuracy and support are derived from the model family, not supplied
as assumptions about an arbitrary execution. The target uses the model's
reference SI dimension and is independent of all numerical candidates. -/
def Coverage (c : Claim) (Mean : Type) (coordinate : Mean → ℝ) : Prop :=
  ∃ defined : c.family.model.Defined,
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin c.statistics.count → Ω → c.family.model.Input)
    (mean : Mean),
    iIndepFun (fun i ω => (c.family.model.output defined (Z i ω)).value) μ →
    (∀ i, AEMeasurable (fun ω => (c.family.model.output defined (Z i ω)).value) μ) →
    (∀ i, ∫ ω, (c.family.model.output defined (Z i ω)).value ∂μ = coordinate mean) →
    μ.real {ω | ¬ ((∑ i, (c.family.report (Z i ω)).value) / (c.statistics.count : ℝ) -
      (c.statistics.totalRadius : ℝ) ≤ coordinate mean ∧ coordinate mean ≤
      (∑ i, (c.family.report (Z i ω)).value) / (c.statistics.count : ℝ) +
      (c.statistics.totalRadius : ℝ))} ≤ (c.statistics.risk : ℝ)

def Claim.denotation (c : Claim) : Prop :=
  Coverage c (SciCert.Scientific.Measures.Value c.family.model.outputType ℝ) (fun mean => mean.value)
def Claim.legacyQuantityCoverage (c : Claim) : Prop :=
  Coverage c (SciCert.Quantity c.family.model.outputDimension ℝ) (fun mean => mean.value)

/-- Version 0.1 family claims denote differences. Replacing the scalar wrapper
preserves their entire quantified coverage statement; it is not an implicit
point/difference conversion in the source language. -/
theorem legacy_quantity_coverage (c : Claim)
    (_difference : c.family.model.outputType = .difference c.family.model.outputDimension) :
    c.legacyQuantityCoverage ↔ c.denotation := by
  constructor
  · rintro ⟨defined,coverage⟩
    refine ⟨defined,?_⟩
    intro Ω _ μ _ Z mean independent measurable expectation
    exact coverage μ Z ⟨mean.value⟩ independent measurable expectation
  · rintro ⟨defined,coverage⟩
    refine ⟨defined,?_⟩
    intro Ω _ μ _ Z mean independent measurable expectation
    exact coverage μ Z ⟨mean.value⟩ independent measurable expectation

theorem compose (c : Claim) (compatible : Compatible c)
    (family : c.family.denotation) (statistics : c.statistics.coverage) : c.denotation := by
  let defined := family.2.1
  refine ⟨defined,?_⟩
  intro Ω _ μ _ Z mean independent measurable expectation
  apply statistics μ
    (fun i ω => (c.family.model.output defined (Z i ω)).value)
    (fun i ω => (c.family.report (Z i ω)).value) mean.value independent measurable ?_ expectation ?_
  · intro i
    apply Filter.Eventually.of_forall
    intro ω
    change (c.statistics.lower : ℝ) ≤ (c.family.model.output defined (Z i ω)).value ∧
      (c.family.model.output defined (Z i ω)).value ≤ (c.statistics.upper : ℝ)
    have error := abs_le.mp (AffineFamily.qoi_error c.family family defined (Z i ω))
    have range := AffineFamily.report_interval c.family (Z i ω)
    have lower : (c.statistics.lower : ℝ) ≤
        (c.family.reportLower : ℝ)-(c.family.qoiRadius : ℝ) := by exact_mod_cast compatible.2.1
    have upper : (c.family.reportUpper : ℝ)+(c.family.qoiRadius : ℝ) ≤
        (c.statistics.upper : ℝ) := by exact_mod_cast compatible.2.2
    constructor <;> linarith [error.1,error.2,range.1,range.2]
  · intro i ω
    have error := AffineFamily.qoi_error c.family family defined (Z i ω)
    have budget : (c.family.qoiRadius : ℝ) ≤ (c.statistics.numericalError : ℝ) := by
      exact_mod_cast compatible.1
    have symmetric : |(c.family.report (Z i ω)).value - (c.family.model.output defined (Z i ω)).value| ≤
        (c.family.qoiRadius : ℝ) := by simpa only [abs_sub_comm] using error
    exact symmetric.trans budget

#print axioms compose
#print axioms legacy_quantity_coverage
end SciCert.Statistics.AffineMean
