import SciCert.UQ.CoupledPlannedLaw

/-! Forecasting and conditioning on either possible result of a planned
experiment use restrictions of the same fitted, tagged physical law. -/
namespace SciCert.UQ.CoupledPlannedPosterior

open Set MeasureTheory
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedPosteriorMixture (Prior)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals)
open CoupledPosteriorPredictive (Registration)
open CoupledCensoredReports (Rows Reports rowMasses hull)
open CoupledCensoredPosteriorLaw (Family label named named_at)
open CoupledPlannedReports (Question masses scenario report)
open CoupledPlannedLaw (totals raw law event)

noncomputable section

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {inside outside : Rows}

/-- Numerical availability belongs to each question and named prior. -/
structure Scenario (f : Family s lookup qs widths) (inside outside : Rows) (q : Question)
    (rs : Reports) (name : String) (p : Prior) : Prop where
  registered : (name,scenario s inside outside q p) ∈ rs
  evidence : MassBound (scenario s inside outside q p).evidence ((raw f p q).real univ)
  split : (raw f p q).real univ = (raw f p q).real (event f q) + (raw f p q).real (event f q)ᶜ
  positive : 0 < (raw f p q).real univ → IsProbabilityMeasure (law f p q) ∧
    (law f p q).real (event f q) = (raw f p q).real (event f q) / (raw f p q).real univ
  conditional : match (scenario s inside outside q p).probability with
    | some b => (scenario s inside outside q p).status = "BOUNDED" ∧ 0 < (raw f p q).real univ ∧
        IsProbabilityMeasure (law f p q) ∧ Contains b ((law f p q).real (event f q))
    | none => ((scenario s inside outside q p).status = "ZERO_EVIDENCE" ∧ raw f p q = 0 ∧ law f p q = 0) ∨
        ((scenario s inside outside q p).status = "POSITIVE_NORMALIZER_UNRESOLVED" ∧
          (scenario s inside outside q p).evidence.1 = 0 ∧ 0 < (scenario s inside outside q p).evidence.2)
  allPriors : ∀ b, hull rs = some b → IsProbabilityMeasure (law f p q) ∧ Contains b ((law f p q).real (event f q))

structure Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (inside outside : Rows) : Prop where
  experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside
  partition : ∀ f : Family s lookup qs widths, ∀ p,
    raw f p .targetInside + raw f p .targetOutside = raw f p .forecast
  totalProbability : ∀ f : Family s lookup qs widths, ∀ p, 0 < (raw f p .forecast).real univ → ∀ A,
    (law f p .forecast).real A = (law f p .forecast).real (event f .forecast) * (law f p .targetInside).real A +
      (law f p .forecast).real (event f .forecast)ᶜ * (law f p .targetOutside).real A
  scenarios : ∀ f : Family s lookup qs widths, ∀ q name p, (name,p) ∈ s.priors →
    ∀ rs, report s inside outside q = some rs → Scenario f inside outside q rs name p

private theorem named_outcome (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) (f : Family s lookup qs widths) (q : Question) :
    CoupledCensoredReports.NamedBoundsFor s (masses inside outside q)
      (named s (fun i => (totals f q i).1)) (named s (fun i => (totals f q i).2.1))
      (named s (fun i => (totals f q i).2.2)) := by
  apply CoupledCensoredReports.named_bounds_for _ _ _ _ _ weights
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  have unique := CoupledCensoredPosteriorLaw.label_injective experiment.worldNames
  have atName (g : Fin s.worlds.length → ℝ) : named s g (s.worlds.get i).name = g i := named_at unique g i
  simp only [atName]
  have h := experiment.worldBounds (s.worlds.get i) (List.get_mem _ i) (f i).world (f i).recovered
    (f i).model (f i).coupling
  cases q with
  | forecast => exact ⟨h.fitted,(h.outcome true).1,(h.outcome false).1,h.partition⟩
  | targetInside => exact h.outcome true
  | targetOutside => exact h.outcome false

theorem reconstructed_reports (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside)
    (weights : s.registeredWeightsOK = true) : Sound s lookup qs widths inside outside := by
  refine ⟨experiment,CoupledPlannedLaw.raw_partition experiment,CoupledPlannedLaw.total_probability experiment,?_⟩
  intro f q name p hp rs published
  obtain ⟨registered,split,view,across⟩ := named_outcome experiment weights f q rs published name p hp
  have actual := CoupledPlannedLaw.reconstructed_masses experiment weights f hp q
  rw [← actual.total,← actual.selected,← actual.other] at split
  rw [← actual.total,← actual.selected] at view
  have bounded (b : Band) (hz : 0 < (raw f p q).real univ)
      (hb : Contains b ((raw f p q).real (event f q) / (raw f p q).real univ)) :
      IsProbabilityMeasure (law f p q) ∧ Contains b ((law f p q).real (event f q)) := by
    obtain ⟨probability,ratio⟩ := CoupledPlannedLaw.normalized_event f p q hz
    exact ⟨probability,ratio.symm ▸ hb⟩
  refine ⟨registered,view.1,split,CoupledPlannedLaw.normalized_event f p q,?_,?_⟩
  · have v := view.2
    cases h : (scenario s inside outside q p).probability with
    | some b =>
      rw [h] at v
      exact ⟨v.1,v.2.1,bounded b v.2.1 v.2.2⟩
    | none =>
      rw [h] at v
      rcases v with ⟨status,_,zero⟩ | unresolved
      · exact Or.inl ⟨status,CoupledPlannedLaw.zero_law f p q actual.finite zero⟩
      · exact Or.inr unresolved
  · intro b hh
    obtain ⟨hz,hb⟩ := across b hh
    rw [← actual.total] at hz hb
    rw [← actual.selected] at hb
    exact bounded b hz hb

#print axioms reconstructed_reports
end
end SciCert.UQ.CoupledPlannedPosterior
