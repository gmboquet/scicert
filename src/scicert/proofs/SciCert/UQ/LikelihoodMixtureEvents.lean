import SciCert.UQ.LikelihoodMixtureMeasure

/-! Event probabilities on a finite family of physical alternatives. An event
may select a different measurable set of nuisance assignments in each world. -/
namespace SciCert.UQ.LikelihoodMixtureEvents

open MeasureTheory Set
open scoped BigOperators
open LikelihoodMixtureMeasure (Component joint posterior)

variable {ι X : Type*} [MeasurableSpace ι] [MeasurableSpace X] [Fintype ι] [MeasurableSingletonClass ι]

def sectionEvent (s : ι → Set X) : Set (ι × X) := {z | z.2 ∈ s z.1}

theorem section_measurable (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i)) :
    MeasurableSet (sectionEvent s) := by
  apply measurableSet_setOf.mpr
  exact measurable_from_prod_countable_right (fun i => measurable_mem.mpr (hs i))

theorem joint_section (c : ι → Component X) (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hw : ∀ i, 0 ≤ (c i).weight) (nonnegative : ∀ i x, 0 ≤ (c i).likelihood x)
    (likelihood : ∀ i, Integrable (c i).likelihood (c i).prior) :
    (joint c).real (sectionEvent s) = ∑ i, (c i).weight * ∫ x in s i, (c i).likelihood x ∂(c i).prior := by
  classical
  let g : ι × X → ℝ := (sectionEvent s).indicator 1
  have measured : Measurable g := measurable_const.indicator (section_measurable s hs)
  have within (i : ι) : (fun x => (c i).likelihood x * g (i,x)) = (s i).indicator (c i).likelihood := by
    funext x
    by_cases hx : x ∈ s i <;> simp [g,sectionEvent,Set.indicator_apply,hx]
  have product (i : ι) : Integrable (fun x => (c i).likelihood x * g (i,x)) (c i).prior := by
    rw [within i]
    exact (likelihood i).indicator (hs i)
  have mass (i : ι) :
      (∫ x, (c i).likelihood x * g (i,x) ∂(c i).prior) = ∫ x in s i, (c i).likelihood x ∂(c i).prior := by
    calc
      _ = ∫ x, (s i).indicator (c i).likelihood x ∂(c i).prior :=
        congrArg (fun f : X → ℝ => ∫ x, f x ∂(c i).prior) (within i)
      _ = _ := integral_indicator (hs i)
  calc
    (joint c).real (sectionEvent s) = ∫ z, g z ∂joint c := (integral_indicator_one (section_measurable s hs)).symm
    _ = ∑ i, (c i).weight * ∫ x, (c i).likelihood x * g (i,x) ∂(c i).prior :=
      LikelihoodMixtureMeasure.joint_integral c g measured hw nonnegative likelihood product
    _ = _ := Finset.sum_congr rfl (fun i _ => congrArg (fun a : ℝ => (c i).weight * a) (mass i))

theorem posterior_section (c : ι → Component X) (s : ι → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hw : ∀ i, 0 ≤ (c i).weight) (nonnegative : ∀ i x, 0 ≤ (c i).likelihood x)
    (likelihood : ∀ i, Integrable (c i).likelihood (c i).prior) (positive : 0 < (joint c).real univ) :
    (posterior c).real (sectionEvent s) =
      (∑ i, (c i).weight * ∫ x in s i, (c i).likelihood x ∂(c i).prior) / (joint c).real univ := by
  letI := LikelihoodMixtureMeasure.posterior_probability c positive
  let g : ι × X → ℝ := (sectionEvent s).indicator 1
  calc
    (posterior c).real (sectionEvent s) = ∫ z, g z ∂posterior c :=
      (integral_indicator_one (section_measurable s hs)).symm
    _ = (∫ z, g z ∂joint c) / (joint c).real univ := LikelihoodMixtureMeasure.posterior_integral c g
    _ = (joint c).real (sectionEvent s) / (joint c).real univ := by
      rw [show (∫ z, g z ∂joint c) = (joint c).real (sectionEvent s) from
        integral_indicator_one (section_measurable s hs)]
    _ = _ := by rw [joint_section c s hs hw nonnegative likelihood]

#print axioms joint_section
#print axioms posterior_section
end SciCert.UQ.LikelihoodMixtureEvents
