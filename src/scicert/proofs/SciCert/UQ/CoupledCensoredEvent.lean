import SciCert.UQ.CoupledCensoredPosterior
import SciCert.UQ.CoupledJointPredictionEvent

/-! Marginalize the original fitted history and sensor-error law after observing
membership in the adopted rectangle. Its total is the coarsened evidence. -/
namespace SciCert.UQ.CoupledCensoredEvent

open Set MeasureTheory ProbabilityTheory
open AffinePolygonMoments (Band)
open CalibratedForecastInstruments (Instrument)
open CalibratedCensoredPosterior (outcomeChance outcomeChance_unit outcomeChance_measurable)
open CoupledCensoredPosterior (targetSet targetSet_measurable targetMass)
open CoupledHistoryOriginals (World)
open CoupledJointPredictionLaw (Coupling Sample)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionEvent (noiseKernel readingEvent jointMeasure)
open CoupledPosteriorMeasure (physicalLikelihood likelihood_measurable registeredSensors replay_inputs)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorOriginals (Reconstruction reconstruct)
open CoupledPosteriorPredictive (Registration)
open CoupledPosteriorPrior (originalPrior)

noncomputable section

variable {n : Nat} {w : World n} {held : List String} {qs : List Instrument}

def outcomeHistory (m : ForecastModel w held) (c : Coupling qs m.calibrated) (hit : Bool) : Measure (Fin n → ℝ) :=
  ((jointMeasure m c).restrict (readingEvent m qs hit)).fst

abbrev observedHistory (m : ForecastModel w held) (c : Coupling qs m.calibrated) := outcomeHistory m c true

/-- On each measurable set of histories, restriction by the observed rectangle
multiplies the original fitted likelihood by the conditional rectangle chance. -/
theorem outcomeHistory_eq (hit : Bool) (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) :
    outcomeHistory m c hit = (originalPrior w).withDensity
      (fun z => ENNReal.ofReal (outcomeChance hit c z * physicalLikelihood m.toWorldModel z)) := by
  classical
  letI := isFiniteMeasure_withDensity_ofReal integrable.2
  have measurableHit : MeasurableSet (readingEvent m qs hit) := by
    have rect := CoupledJointPredictionWitness.jointSet_measurable qs m.calibrated
      (fun i hi => m.withheldMeasurable i.name (selected i hi))
    cases hit
    · exact rect.compl
    · exact rect
  apply Measure.ext
  intro t ht
  have cut (z : Fin n → ℝ) :
      noiseKernel c z (Prod.mk z ⁻¹' (Prod.fst ⁻¹' t ∩ readingEvent m qs hit)) =
        t.indicator (fun x => ENNReal.ofReal (outcomeChance hit c x)) z := by
    by_cases hz : z ∈ t
    · have same : Prod.mk z ⁻¹' (Prod.fst ⁻¹' t ∩ readingEvent m qs hit) =
          Prod.mk z ⁻¹' readingEvent m qs hit := by
        ext u
        change (z ∈ t ∧ (z,u) ∈ readingEvent m qs hit) ↔ (z,u) ∈ readingEvent m qs hit
        simp [hz]
      rw [same,indicator_of_mem hz]
      exact CoupledJointPredictionEvent.section_measure m c z hit
    · have empty : Prod.mk z ⁻¹' (Prod.fst ⁻¹' t ∩ readingEvent m qs hit) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact hz hu.1
      rw [empty,measure_empty,indicator_of_notMem hz]
  rw [outcomeHistory,Measure.fst_apply ht,Measure.restrict_apply (measurable_fst ht),
    jointMeasure,Measure.compProd_apply ((measurable_fst ht).inter measurableHit),withDensity_apply _ ht]
  simp_rw [cut]
  rw [lintegral_indicator ht,setLIntegral_withDensity_eq_setLIntegral_mul (originalPrior w)
    (likelihood_measurable m.toWorldModel).ennreal_ofReal (outcomeChance_measurable hit c).ennreal_ofReal ht]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (physicalLikelihood m.toWorldModel z) * ENNReal.ofReal (outcomeChance hit c z) = _
  rw [ENNReal.ofReal_mul (outcomeChance_unit hit c z).1,mul_comm]

theorem observedHistory_eq (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) :
    observedHistory m c = (originalPrior w).withDensity
      (fun z => ENNReal.ofReal (c.chance z * physicalLikelihood m.toWorldModel z)) :=
  outcomeHistory_eq true m c integrable selected

theorem observed_total (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) :
    observedHistory m c univ = ENNReal.ofReal (jointMass m c true) := by
  rw [observedHistory,outcomeHistory,Measure.fst_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact CoupledJointPredictionEvent.event_measure m c integrable selected true

def outcomeTarget (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (event : Band) (inside target : Bool) : ℝ :=
  ∫ z, (if target then targetSet m event else (targetSet m event)ᶜ).indicator
    (fun x => outcomeChance inside c x * physicalLikelihood m.toWorldModel x) z ∂(originalPrior w)

theorem outcome_target (inside : Bool) (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) (event : Band) (hit : Bool) :
    outcomeHistory m c inside (if hit then targetSet m event else (targetSet m event)ᶜ) =
      ENNReal.ofReal (outcomeTarget m c event inside hit) := by
  let t := if hit then targetSet m event else (targetSet m event)ᶜ
  let f := fun z => outcomeChance inside c z * physicalLikelihood m.toWorldModel z
  have ht : MeasurableSet t := by
    cases hit
    · exact (targetSet_measurable m event).compl
    · exact targetSet_measurable m event
  have weighted : Integrable f (originalPrior w) := by
    apply integrable.mono ((outcomeChance_measurable inside c).aestronglyMeasurable.mul integrable.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖outcomeChance inside c z * physicalLikelihood m.toWorldModel z‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (outcomeChance inside c z),abs_of_nonneg (outcomeChance_unit inside c z).1]
    exact (mul_le_mul_of_nonneg_right (outcomeChance_unit inside c z).2 (norm_nonneg _)).trans (one_mul _).le
  have nonnegative (z) : 0 ≤ f z := mul_nonneg (outcomeChance_unit inside c z).1
    (CalibratedPosteriorMeasure.registeredLikelihood_nonnegative (registeredSensors w held) m.calibrated z)
  change outcomeHistory m c inside t = ENNReal.ofReal (∫ z, t.indicator f z ∂originalPrior w)
  rw [outcomeHistory_eq inside m c integrable selected,withDensity_apply _ ht,integral_indicator ht]
  exact (ofReal_integral_eq_lintegral_ofReal weighted.integrableOn (Filter.Eventually.of_forall nonnegative)).symm

theorem observed_target (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) (event : Band) (hit : Bool) :
    observedHistory m c (if hit then targetSet m event else (targetSet m event)ᶜ) =
      ENNReal.ofReal (targetMass m c event hit) :=
  outcome_target true m c integrable selected event hit

def EventMeasures (s : Reconstruction) (lookup : String → String → Option (World n))
    (regs : List Registration) (widths : List ℚ) : Prop :=
  ∀ row ∈ s.worlds, ∀ w, lookup row.name row.lawPin = some w →
    ∀ (m : ForecastModel w s.withheld) (c : Coupling (instruments regs widths) m.calibrated),
      observedHistory m c = (originalPrior w).withDensity
        (fun z => ENNReal.ofReal (c.chance z * physicalLikelihood m.toWorldModel z)) ∧
      observedHistory m c univ = ENNReal.ofReal (jointMass m c true) ∧
      ∀ hit : Bool, observedHistory m c (if hit then targetSet m s.eventBand else (targetSet m s.eventBand)ᶜ) =
        ENNReal.ofReal (targetMass m c s.eventBand hit)

theorem reconstructed_events {s : Reconstruction} {request physicalModel wrapperPin targetId}
    {recover : SciCert.Wire.Value → String → String → Option (World n)}
    {regs : List Registration} {widths : List ℚ} {rows : CoupledCensoredReports.Rows}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true)
    (posterior : CoupledCensoredPosterior.Sound s (requestWorld request recover) regs widths rows) :
    EventMeasures s (requestWorld request recover) regs widths := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  obtain ⟨_,_,_,_,valid⟩ := posterior.selected
  have selected := fun i hi => (valid i hi).2.2
  intro row member w found m c
  obtain ⟨source,original,run⟩ := original_roster_of_reconstruct parsed row member
  have same : w = source := Option.some.inj (found.symm.trans original)
  subst source
  obtain ⟨built,_,integrated⟩ := replay_inputs row.name row.lawPin s.eventBand s.order run
  have verified := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).1
  have integrable := CoupledPosteriorReadingLaw.physical_likelihood_integrable m.toWorldModel dim built verified
    (CalibratedPolygonPosterior.integrate_valid integrated).1
  exact ⟨observedHistory_eq m c integrable selected,observed_total m c integrable selected,
    observed_target m c integrable selected s.eventBand⟩

#print axioms outcomeHistory_eq
#print axioms outcome_target
#print axioms observedHistory_eq
#print axioms reconstructed_events
end
end SciCert.UQ.CoupledCensoredEvent
