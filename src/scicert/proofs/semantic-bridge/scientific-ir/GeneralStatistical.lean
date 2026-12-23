import GeneralNumerical
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace SciCert.Scientific.Statistical
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

def Coverage (μ : Measure Ω) (estimate : Ω → ℝ) (target : ℝ) (radius : Ω → ℝ) (δ : ℝ) : Prop :=
  μ.real {ω | radius ω < |estimate ω-target|} ≤ δ

/- Pointwise numerical enclosure can depend arbitrarily on the observations,
   control flow or solver trace. No numerical/statistical independence premise.
   The supplied coverage theorem must already concern this SAME law/estimator. -/
theorem numerical_transport (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ideal computed radius numerical : Ω → ℝ) (target δ : ℝ)
    (pointwise : ∀ ω, |computed ω-ideal ω| ≤ numerical ω)
    (statistical : Coverage μ ideal target radius δ) :
    Coverage μ computed target (fun ω => radius ω+numerical ω) δ := by
  apply (measureReal_mono (show {ω | radius ω+numerical ω < |computed ω-target|} ⊆
      {ω | radius ω < |ideal ω-target|} from ?_)).trans statistical
  intro ω failure
  change radius ω < |ideal ω-target|
  change radius ω+numerical ω < |computed ω-target| at failure
  have triangle : |computed ω-target| ≤ |computed ω-ideal ω|+|ideal ω-target| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (computed ω-ideal ω) (ideal ω-target)
  linarith [pointwise ω]

/- A numerical method which fails on some executions contributes an explicit
   failure event. The two failures may be dependent; only the union bound is used.
   Random radii also remain tied to the full procedure's coverage theorem. -/
theorem fallible_numerical_transport (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ideal computed radius numerical : Ω → ℝ) (target δstat δnum : ℝ)
    (statistical : Coverage μ ideal target radius δstat)
    (numericalFailure : μ.real {ω | numerical ω < |computed ω-ideal ω|} ≤ δnum) :
    Coverage μ computed target (fun ω => radius ω+numerical ω) (min 1 (δstat+δnum)) := by
  apply le_min
  · exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  · have inclusion : {ω | radius ω+numerical ω < |computed ω-target|} ⊆
        {ω | radius ω < |ideal ω-target|} ∪ {ω | numerical ω < |computed ω-ideal ω|} := by
      intro ω failure
      change radius ω+numerical ω < |computed ω-target| at failure
      change radius ω < |ideal ω-target| ∨ numerical ω < |computed ω-ideal ω|
      by_contra neither
      push_neg at neither
      have triangle : |computed ω-target| ≤ |computed ω-ideal ω|+|ideal ω-target| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (computed ω-ideal ω) (ideal ω-target)
      linarith [neither.1,neither.2]
    exact (measureReal_mono inclusion).trans
      ((measureReal_union_le _ _).trans (add_le_add statistical numericalFailure))

/- A general end-to-end certificate composition: inverse stability/residual
   certificates for EVERY execution yield the pointwise numerical premise above.
   Existence, stability, exact operator/data, estimator law and statistical tail
   theorem remain named arguments. There is no automatic proof of nature or iid. -/
theorem residual_to_coverage {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : V →ₗ[ℝ] W) (α : ℝ)
    (stable : Numerical.Stable A α) (solution candidate : Ω → V) (rhs : Ω → W)
    (solves : ∀ ω, A (solution ω) = rhs ω) (η : Ω → ℝ)
    (residual : ∀ ω, ‖rhs ω-A (candidate ω)‖ ≤ η ω)
    (output : V →L[ℝ] ℝ) (target : ℝ) (radius : Ω → ℝ) (δ : ℝ)
    (statistical : Coverage μ (fun ω => output (solution ω)) target radius δ) :
    Coverage μ (fun ω => output (candidate ω)) target
      (fun ω => radius ω+‖output‖*(η ω/α)) δ := by
  apply numerical_transport μ (fun ω => output (solution ω)) _ radius _ target δ _ statistical
  intro ω
  have bound := Numerical.residual_error A α (η ω) stable (solution ω) (candidate ω) (rhs ω) (solves ω) (residual ω)
  have outputBound := Numerical.output_error output (solution ω) (candidate ω) (output (candidate ω)) (η ω/α) 0 bound (by simp)
  simpa only [abs_sub_comm,add_zero] using outputBound

#print axioms numerical_transport
#print axioms fallible_numerical_transport
#print axioms residual_to_coverage
end SciCert.Scientific.Statistical
