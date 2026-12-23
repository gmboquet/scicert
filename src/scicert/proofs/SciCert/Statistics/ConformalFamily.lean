import SciCert.Statistics.Conformal
import SciCert.General.AffineFamily

namespace SciCert.Statistics.ConformalFamily
open MeasureTheory SciCert.General SciCert.Scientific.Measures

structure Claim where
  family : AffineFamily.Claim
  procedure : Conformal.Claim
  deriving DecidableEq

def Compatible (c : Claim) : Prop :=
  c.procedure.outputType = c.family.model.outputType ∧
  c.family.qoiRadius ≤ c.procedure.calibrationError ∧ c.family.qoiRadius ≤ c.procedure.testError
instance (c : Claim) : Decidable (Compatible c) := by unfold Compatible; infer_instance

def Claim.denotation (c : Claim) : Prop := Compatible c ∧
  ∃ defined : c.family.model.Defined,
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Conformal.Index c.procedure → Ω → c.family.model.Input)
    (response : Conformal.Index c.procedure → Ω → Value c.family.model.outputType ℝ),
    AEMeasurable (fun ω i => |(response i ω).value-(c.family.model.output defined (Z i ω)).value|) μ →
    Conformal.Exchangeable (μ.map (fun ω i => |(response i ω).value-(c.family.model.output defined (Z i ω)).value|)) →
    μ.real {ω | c.procedure.rank ≤ Conformal.numericalCount
      (fun j => |(response j ω).value-(c.family.report (Z j ω)).value|)
      c.procedure.test c.procedure.calibrationError c.procedure.testError} ≤ (c.procedure.risk : ℝ)

theorem compose (c : Claim) (compatible : Compatible c)
    (family : c.family.denotation) (procedure : c.procedure.Coverage) : c.denotation := by
  let defined := family.2.1
  refine ⟨compatible,defined,?_⟩
  intro Ω _ μ _ Z response measurable exchangeable
  apply procedure μ (fun i ω => ⟨(response i ω).value⟩)
    (fun i ω => ⟨(c.family.model.output defined (Z i ω)).value⟩)
    (fun i ω => ⟨(c.family.report (Z i ω)).value⟩) measurable exchangeable
  · intro j ω _
    have error := AffineFamily.qoi_error c.family family defined (Z j ω)
    have budget : (c.family.qoiRadius : ℝ) ≤ (c.procedure.calibrationError : ℝ) := by exact_mod_cast compatible.2.1
    exact (by simpa only [abs_sub_comm] using error :
      |(c.family.report (Z j ω)).value-(c.family.model.output defined (Z j ω)).value| ≤ (c.family.qoiRadius : ℝ)).trans budget
  · intro ω
    have error := AffineFamily.qoi_error c.family family defined (Z c.procedure.test ω)
    have budget : (c.family.qoiRadius : ℝ) ≤ (c.procedure.testError : ℝ) := by exact_mod_cast compatible.2.2
    exact (by simpa only [abs_sub_comm] using error :
      |(c.family.report (Z c.procedure.test ω)).value-(c.family.model.output defined (Z c.procedure.test ω)).value| ≤
        (c.family.qoiRadius : ℝ)).trans budget

#print axioms compose
end SciCert.Statistics.ConformalFamily
