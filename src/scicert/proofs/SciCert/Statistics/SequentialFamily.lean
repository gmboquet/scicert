import SciCert.Statistics.Sequential
import SciCert.General.AffineFamily

namespace SciCert.Statistics.SequentialFamily
open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory SciCert.General SciCert.Scientific.Measures

structure Claim where
  family : AffineFamily.Claim
  procedure : Sequential.Claim
  deriving DecidableEq

def Compatible (c : Claim) : Prop :=
  c.procedure.outputType = c.family.model.outputType ∧
  c.family.qoiRadius ≤ c.procedure.numericalError
instance (c : Claim) : Decidable (Compatible c) := by unfold Compatible; infer_instance

def Claim.denotation (c : Claim) : Prop := Compatible c ∧
  ∃ defined : c.family.model.Defined,
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (Z : ℕ → Ω → c.family.model.Input) (mean : Value c.family.model.outputType ℝ)
    (v : ℝ≥0), (v : ℝ) = (c.procedure.variance : ℝ) →
    Adapted ℱ (fun i ω => (c.family.model.output defined (Z i ω)).value-mean.value) →
    HasSubgaussianMGF (fun ω => (c.family.model.output defined (Z 0 ω)).value-mean.value) v μ →
    (∀ i : Nat, HasCondSubgaussianMGF (ℱ i) (ℱ.le i)
      (fun ω => (c.family.model.output defined (Z (i+1) ω)).value-mean.value) v μ) →
    μ.real {ω | ∃ n, ¬ ((∑ i ∈ Finset.range (n+1), (c.family.report (Z i ω)).value)/((n+1 : Nat) : ℝ) -
      (c.procedure.radius n : ℝ) ≤ mean.value ∧ mean.value ≤
      (∑ i ∈ Finset.range (n+1), (c.family.report (Z i ω)).value)/((n+1 : Nat) : ℝ) +
      (c.procedure.radius n : ℝ))} ≤ (c.procedure.risk : ℝ)

theorem compose (c : Claim) (compatible : Compatible c)
    (family : c.family.denotation) (procedure : c.procedure.Coverage) : c.denotation := by
  let defined := family.2.1
  refine ⟨compatible,defined,?_⟩
  intro Ω _ _ μ _ ℱ Z mean v variance adapted initial conditional
  apply procedure μ ℱ
    (fun i ω => ⟨(c.family.model.output defined (Z i ω)).value⟩)
    (fun i ω => ⟨(c.family.report (Z i ω)).value⟩) ⟨mean.value⟩ v variance adapted initial conditional
  intro i ω
  have error := AffineFamily.qoi_error c.family family defined (Z i ω)
  have budget : (c.family.qoiRadius : ℝ) ≤ (c.procedure.numericalError : ℝ) := by exact_mod_cast compatible.2
  have symmetric : |(c.family.report (Z i ω)).value -
      (c.family.model.output defined (Z i ω)).value| ≤ (c.family.qoiRadius : ℝ) := by
    simpa only [abs_sub_comm] using error
  exact symmetric.trans budget

#print axioms compose
end SciCert.Statistics.SequentialFamily
