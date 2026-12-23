import SciCert.UQ.CoupledPlannedExperiment
import SciCert.UQ.CoupledPlannedReports
import SciCert.UQ.CoupledCensoredPosteriorLaw

/-! The prior on world labels weights the complete fitted history and noise
measure in each world. Both hypothetical updates restrict this same measure. -/
namespace SciCert.UQ.CoupledPlannedLaw

open MeasureTheory Set
open scoped BigOperators ENNReal
open CalibratedPosteriorMixture (Prior)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction)
open CoupledPosteriorPredictive (Registration)
open CoupledCensoredReports (Rows)
open CoupledCensoredPosterior (targetSet targetSet_measurable)
open CoupledCensoredPosteriorLaw (Family Point label named weight sum_named)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionLaw (Sample)
open CoupledJointPredictionEvent (jointMeasure readingEvent)
open CoupledPlannedExperiment (outcomeTarget)
open CoupledPlannedReports (Question)
open LikelihoodMixtureEvents (sectionEvent section_measurable)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {inside outside : Rows}

abbrev State (n : Nat) (s : Reconstruction) := Fin s.worlds.length × (Point n × Sample)

private def component (f : Family s lookup qs widths) (p : Prior) (i : Fin s.worlds.length) :
    LikelihoodMixtureMeasure.Component (Point n × Sample) :=
  ⟨jointMeasure (f i).model (f i).coupling,fun _ => 1,weight p (s.worlds.get i)⟩

private def domain (f : Family s lookup qs widths) (q : Question) (i : Fin s.worlds.length) :
    Set (Point n × Sample) :=
  match q with
  | .forecast => univ
  | .targetInside => readingEvent (f i).model (instruments qs widths) true
  | .targetOutside => readingEvent (f i).model (instruments qs widths) false

private def query (f : Family s lookup qs widths) (q : Question) (i : Fin s.worlds.length) :
    Set (Point n × Sample) :=
  match q with
  | .forecast => readingEvent (f i).model (instruments qs widths) true
  | .targetInside | .targetOutside => Prod.fst ⁻¹' targetSet (f i).model s.eventBand

def raw (f : Family s lookup qs widths) (p : Prior) (q : Question) : Measure (State n s) :=
  (LikelihoodMixtureMeasure.joint (component f p)).restrict (sectionEvent (domain f q))

def event (f : Family s lookup qs widths) (q : Question) : Set (State n s) := sectionEvent (query f q)

def law (f : Family s lookup qs widths) (p : Prior) (q : Question) : Measure (State n s) :=
  (raw f p q univ)⁻¹ • raw f p q

def totals (f : Family s lookup qs widths) (q : Question) (i : Fin s.worlds.length) : ℝ × ℝ × ℝ :=
  let m := (f i).model
  let c := (f i).coupling
  let outcome (hit : Bool) := (jointMass m c hit,outcomeTarget m c s.eventBand hit true,
    outcomeTarget m c s.eventBand hit false)
  match q with
  | .forecast => (m.originalEvidence,jointMass m c true,jointMass m c false)
  | .targetInside => outcome true
  | .targetOutside => outcome false

private theorem bin_measurable (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (i : Fin s.worlds.length) :
    MeasurableSet (readingEvent (f i).model (instruments qs widths) true) :=
  CoupledJointPredictionWitness.jointSet_measurable _ _ (fun sensor member =>
    (f i).model.withheldMeasurable sensor.name (experiment.selectedWithheld sensor member))

theorem raw_partition (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (p : Prior) :
    raw f p .targetInside + raw f p .targetOutside = raw f p .forecast := by
  let μ := LikelihoodMixtureMeasure.joint (component f p)
  let hit := event f .forecast
  change μ.restrict hit + μ.restrict hitᶜ = μ.restrict univ
  rw [Measure.restrict_univ]
  exact Measure.restrict_add_restrict_compl (section_measurable _ (bin_measurable experiment f))

structure Masses (f : Family s lookup qs widths) (p : Prior) (q : Question) : Prop where
  total : (raw f p q).real univ = s.trueMass p (named s fun i => (totals f q i).1)
  selected : (raw f p q).real (event f q) = s.trueMass p (named s fun i => (totals f q i).2.1)
  other : (raw f p q).real (event f q)ᶜ = s.trueMass p (named s fun i => (totals f q i).2.2)
  finite : raw f p q univ ≠ ⊤

private theorem mass_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {t : Set X} {b : ℚ × ℚ} {x : ℝ}
    (bound : CalibratedPosteriorBounds.MassBound b x) (mass : μ t = ENNReal.ofReal x) : μ.real t = x := by
  have hx : 0 ≤ x := le_trans (by exact_mod_cast bound.nonnegative) bound.lower
  rw [Measure.real,mass,ENNReal.toReal_ofReal hx]

private theorem world_masses (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (q : Question) (i : Fin s.worlds.length) :
    let μ := jointMeasure (f i).model (f i).coupling
    μ.real (domain f q i) = (totals f q i).1 ∧
    μ.real (query f q i ∩ domain f q i) = (totals f q i).2.1 ∧
    μ.real ((query f q i)ᶜ ∩ domain f q i) = (totals f q i).2.2 := by
  have h := experiment.worldBounds (s.worlds.get i) (List.get_mem _ i) (f i).world (f i).recovered
    (f i).model (f i).coupling
  cases q with
  | forecast =>
    refine ⟨mass_real h.fitted h.totalMeasure,?_,?_⟩
    · simpa only [domain,inter_univ,query,totals] using mass_real (h.outcome true).1 (h.outcomeMeasure true)
    · simpa only [domain,inter_univ,query,totals] using mass_real (h.outcome false).1 (h.outcomeMeasure false)
  | targetInside =>
    exact ⟨mass_real (h.outcome true).1 (h.outcomeMeasure true),
      mass_real (h.outcome true).2.1 (h.targetMeasure true true),
      mass_real (h.outcome true).2.2.1 (h.targetMeasure true false)⟩
  | targetOutside =>
    exact ⟨mass_real (h.outcome false).1 (h.outcomeMeasure false),
      mass_real (h.outcome false).2.1 (h.targetMeasure false true),
      mass_real (h.outcome false).2.2.1 (h.targetMeasure false false)⟩

theorem reconstructed_masses (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) (f : Family s lookup qs widths) {name : String} {p : Prior}
    (hp : (name,p) ∈ s.priors) (q : Question) : Masses f p q := by
  classical
  let cs := component f p
  have hw (i) : 0 ≤ (cs i).weight := CoupledCensoredPosteriorLaw.weights_nonnegative f weights hp i
  have nn (i x) : 0 ≤ (cs i).likelihood x := zero_le_one
  have hi (i) : Integrable (cs i).likelihood (cs i).prior := by
    have h := experiment.worldBounds (s.worlds.get i) (List.get_mem _ i) (f i).world (f i).recovered
      (f i).model (f i).coupling
    letI : IsFiniteMeasure (cs i).prior := ⟨by
      change jointMeasure (f i).model (f i).coupling univ < ⊤
      rw [h.totalMeasure]
      exact ENNReal.ofReal_lt_top⟩
    exact integrable_const (1:ℝ)
  have hd (i) : MeasurableSet (domain f q i) := by
    cases q
    · exact MeasurableSet.univ
    · exact bin_measurable experiment f i
    · exact (bin_measurable experiment f i).compl
  have he (i) : MeasurableSet (query f q i) := by
    cases q
    · exact bin_measurable experiment f i
    · exact measurable_fst (targetSet_measurable (f i).model s.eventBand)
    · exact measurable_fst (targetSet_measurable (f i).model s.eventBand)
  have sectionMass (t : Fin s.worlds.length → Set (Point n × Sample)) (ht : ∀ i, MeasurableSet (t i))
      (g : Fin s.worlds.length → ℝ) (row : ∀ i, (cs i).prior.real (t i ∩ domain f q i) = g i) :
      (raw f p q).real (sectionEvent t) = s.trueMass p (named s g) := by
    rw [sum_named p (CoupledCensoredPosteriorLaw.label_injective experiment.worldNames),raw,
      measureReal_restrict_apply (section_measurable t ht)]
    change (LikelihoodMixtureMeasure.joint cs).real (sectionEvent (fun i => t i ∩ domain f q i)) = _
    rw [LikelihoodMixtureEvents.joint_section cs _ (fun i => (ht i).inter (hd i)) hw nn hi]
    apply Finset.sum_congr rfl
    intro i _
    change (cs i).weight * (∫ _ in t i ∩ domain f q i, (1:ℝ) ∂(cs i).prior) = (cs i).weight * g i
    rw [setIntegral_one_eq_measureReal,row i]
  have per := world_masses experiment f q
  refine ⟨sectionMass (fun _ => univ) (fun _ => MeasurableSet.univ) _ (fun i => ?_),
    sectionMass _ he _ (fun i => (per i).2.1),
    sectionMass (fun i => (query f q i)ᶜ) (fun i => (he i).compl) _ (fun i => (per i).2.2),?_⟩
  · simpa only [univ_inter] using (per i).1
  · exact ne_top_of_le_ne_top (LikelihoodMixtureMeasure.joint_finite cs hw nn hi)
      (Measure.restrict_le_self (μ := LikelihoodMixtureMeasure.joint cs) (s := sectionEvent (domain f q)) univ)

private theorem normalized_apply (f : Family s lookup qs widths) (p : Prior) (q : Question) (A : Set (State n s)) :
    (law f p q).real A = (raw f p q).real A / (raw f p q).real univ := by
  rw [law,measureReal_ennreal_smul_apply,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm _ _

theorem normalized_event (f : Family s lookup qs widths) (p : Prior) (q : Question)
    (positive : 0 < (raw f p q).real univ) :
    IsProbabilityMeasure (law f p q) ∧ (law f p q).real (event f q) =
      (raw f p q).real (event f q) / (raw f p q).real univ := by
  obtain ⟨nonzero,finite⟩ := ENNReal.toReal_pos_iff.mp positive
  constructor
  · refine ⟨?_⟩
    rw [law,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ne_of_gt nonzero) (ne_of_lt finite)
  · exact normalized_apply f p q _

theorem zero_law (f : Family s lookup qs widths) (p : Prior) (q : Question)
    (finite : raw f p q univ ≠ ⊤) (zero : (raw f p q).real univ = 0) :
    raw f p q = 0 ∧ law f p q = 0 := by
  have empty := Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff finite).mp zero)
  exact ⟨empty,by rw [law,empty,smul_zero]⟩

/-- The two hypothetical updates recover the fitted forecast on every tagged
event. An outcome of zero mass has zero contribution to this identity. -/
theorem total_probability (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (p : Prior) (positive : 0 < (raw f p .forecast).real univ)
    (A : Set (State n s)) :
    (law f p .forecast).real A =
      (law f p .forecast).real (event f .forecast) * (law f p .targetInside).real A +
      (law f p .forecast).real (event f .forecast)ᶜ * (law f p .targetOutside).real A := by
  let μ := raw f p .forecast
  let bin := event f .forecast
  have finite : μ univ ≠ ⊤ := (ne_of_lt (ENNReal.toReal_pos_iff.mp positive).2)
  have insideEq : raw f p .targetInside = μ.restrict bin := by
    let joint := LikelihoodMixtureMeasure.joint (component f p)
    change joint.restrict bin = (joint.restrict univ).restrict bin
    rw [Measure.restrict_univ]
  have outsideEq : raw f p .targetOutside = μ.restrict binᶜ := by
    let joint := LikelihoodMixtureMeasure.joint (component f p)
    change joint.restrict binᶜ = (joint.restrict univ).restrict binᶜ
    rw [Measure.restrict_univ]
  have finiteBranch (q : Question) (B : Set (State n s)) (branch : raw f p q = μ.restrict B) :
      raw f p q univ ≠ ⊤ := by
    rw [branch]
    exact ne_top_of_le_ne_top finite (Measure.restrict_le_self (μ := μ) (s := B) univ)
  have term (q : Question) (B : Set (State n s)) (branch : raw f p q = μ.restrict B) :
      (law f p .forecast).real B * (law f p q).real A = (raw f p q).real A / μ.real univ := by
    have mass : (raw f p q).real univ = μ.real B := by rw [branch,measureReal_restrict_apply_univ]
    by_cases zero : (raw f p q).real univ = 0
    · obtain ⟨noRaw,noLaw⟩ := zero_law f p q (finiteBranch q B branch) zero
      simp [noRaw,noLaw]
    · rw [normalized_apply,normalized_apply]
      change μ.real B / μ.real univ * ((raw f p q).real A / (raw f p q).real univ) = _
      rw [← mass]
      exact div_mul_div_cancel₀' zero _ _
  have add : μ.real A = (raw f p .targetInside).real A + (raw f p .targetOutside).real A := by
    change (raw f p .forecast A).toReal = _
    rw [← raw_partition experiment f p,Measure.add_apply,ENNReal.toReal_add
      (measure_ne_top_of_subset (subset_univ A) (finiteBranch _ _ insideEq))
      (measure_ne_top_of_subset (subset_univ A) (finiteBranch _ _ outsideEq))]
    rfl
  rw [term _ _ insideEq,term _ _ outsideEq,normalized_apply]
  change μ.real A / μ.real univ = _
  rw [add,add_div]

theorem target_probability (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (f : Family s lookup qs widths) (p : Prior) (positive : 0 < (raw f p .forecast).real univ) :
    (law f p .forecast).real (event f .targetInside) =
      (law f p .forecast).real (event f .forecast) * (law f p .targetInside).real (event f .targetInside) +
      (1 - (law f p .forecast).real (event f .forecast)) * (law f p .targetOutside).real (event f .targetOutside) := by
  letI : IsProbabilityMeasure (law f p .forecast) := (normalized_event f p .forecast positive).1
  have hit : MeasurableSet (event f .forecast) := section_measurable _ (bin_measurable experiment f)
  have total := total_probability experiment f p positive (event f .targetInside)
  rw [measureReal_compl hit,measureReal_univ_eq_one] at total
  exact total

#print axioms reconstructed_masses
#print axioms raw_partition
#print axioms normalized_event
#print axioms zero_law
#print axioms total_probability
#print axioms target_probability
end
end SciCert.UQ.CoupledPlannedLaw
