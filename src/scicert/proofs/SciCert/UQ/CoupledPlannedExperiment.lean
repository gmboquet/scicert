import SciCert.UQ.CoupledCensoredEvent
import SciCert.UQ.CoupledPlannedOriginals

/-! A planned rectangle and its complement restrict the same fitted history
and joint noise measure. Each outcome has its own target and complement. -/
namespace SciCert.UQ.CoupledPlannedExperiment

open MeasureTheory Set SciCert.Wire
open AffinePolygonMoments (Band)
open CalibratedPredictiveMeasure (Masses)
open CalibratedPosteriorBounds (MassBound)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals integrateWorld reconstruct)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorMeasure (registeredSensors physicalLikelihood likelihood_measurable replay_inputs)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorOriginals (clocks)
open CoupledPosteriorPrior (originalPrior)
open CoupledPosteriorPredictive (Registration)
open CalibratedForecastInstruments (Instrument)
open CoupledJointPredictionLaw (Coupling)
open CoupledJointPrediction (instruments originalsOK jointMass)
open CoupledJointPredictionEvent (jointMeasure readingEvent)
open CoupledCensoredPosterior (targetSet targetSet_measurable selectionOK)
open CoupledCensoredReports (Rows rowMasses)
open CalibratedCensoredPosterior (outcomeChance outcomeChance_unit outcomeChance_measurable)

private def accepts (hit : Bool) {n} (s : Reconstruction) (w : World n)
    (qs : List Instrument) (r : WorldIntegrals) (t : Masses) : Prop :=
  0 ≤ t.evidence.1 ∧ 0 ≤ t.event.1 ∧ 0 ≤ t.complement.1 ∧
    CalibratedCensoredPosterior.replayFor hit r.base (registeredSensors w s.withheld)
      (CalibratedPosteriorSensors.response w.target) s.eventBand qs = some t

private instance {n} (hit : Bool) (s : Reconstruction) (w : World n) (qs : List Instrument)
    (r : WorldIntegrals) (t : Masses) : Decidable (accepts hit s w qs r t) := by
  unfold accepts
  infer_instance

def rowsOK {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (yes no : Rows) : Bool :=
  decide (selectionOK s qs widths ∧ yes.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
    no.map Prod.fst = s.worlds.map WorldIntegrals.name ∧ (s.worlds.map WorldIntegrals.name).Nodup) &&
  s.worlds.all fun r =>
    match lookup r.name r.lawPin with
    | none => false
    | some w => decide (originalsOK w s.withheld (instruments qs widths) = true ∧
        CoupledPlannedOriginals.plannedRolesOK w qs = true ∧ 0 ≤ r.integral.masses.evidence.1 ∧
        accepts true s w (instruments qs widths) r (rowMasses yes r) ∧
        accepts false s w (instruments qs widths) r (rowMasses no r))

noncomputable section

abbrev outcomeTarget {n} {w : World n} {held is} (m : ForecastModel w held) (c : Coupling is m.calibrated)
    (event : Band) (hit target : Bool) : ℝ := CoupledCensoredEvent.outcomeTarget m c event hit target

def fittedTarget {n} {w : World n} {held} (m : ForecastModel w held) (event : Band) (target : Bool) : ℝ :=
  ∫ z, (if target then targetSet m event else (targetSet m event)ᶜ).indicator
    (physicalLikelihood m.toWorldModel) z ∂originalPrior w

structure WorldBounds {n} {w : World n} {held is} (m : ForecastModel w held)
    (c : Coupling is m.calibrated) (event : Band) (fit : Band) (yes no : Masses) : Prop where
  fitted : MassBound fit m.originalEvidence
  outcome : ∀ hit : Bool,
    let t := if hit then yes else no
    MassBound t.evidence (jointMass m c hit) ∧ MassBound t.event (outcomeTarget m c event hit true) ∧
    MassBound t.complement (outcomeTarget m c event hit false) ∧
    jointMass m c hit = outcomeTarget m c event hit true + outcomeTarget m c event hit false
  partition : m.originalEvidence = jointMass m c true + jointMass m c false
  targetPartition : ∀ target, fittedTarget m event target =
    outcomeTarget m c event true target + outcomeTarget m c event false target
  totalMeasure : jointMeasure m c univ = ENNReal.ofReal m.originalEvidence
  outcomeMeasure : ∀ hit, jointMeasure m c (readingEvent m is hit) = ENNReal.ofReal (jointMass m c hit)
  targetMeasure : ∀ hit target, jointMeasure m c
    ((Prod.fst ⁻¹' (if target then targetSet m event else (targetSet m event)ᶜ)) ∩ readingEvent m is hit) =
    ENNReal.ofReal (outcomeTarget m c event hit target)

private theorem outcome_bounds {n} {s : Reconstruction} {w : World n} {r : WorldIntegrals}
    {qs : List Registration} {widths : List ℚ}
    (dim : n = 1 ∨ n = 2)
    (run : integrateWorld r.name r.lawPin w s.eventBand s.withheld s.order = some r)
    (select : selectionOK s qs widths) (hit : Bool) {t : Masses}
    (checked : accepts hit s w (instruments qs widths) r t) (m : ForecastModel w s.withheld)
    (c : Coupling (instruments qs widths) m.calibrated) :
    MassBound t.evidence (jointMass m c hit) ∧ MassBound t.event (outcomeTarget m c s.eventBand hit true) ∧
    MassBound t.complement (outcomeTarget m c s.eventBand hit false) ∧
    jointMass m c hit = outcomeTarget m c s.eventBand hit true + outcomeTarget m c s.eventBand hit false := by
  obtain ⟨_,_,_,_,valid⟩ := select
  obtain ⟨el,al,bl,accepted⟩ := checked
  obtain ⟨base,_,integrated⟩ := replay_inputs r.name r.lawPin s.eventBand s.order run
  let k := c.pullback clocks (CoupledPosteriorDomain.clocks_continuous n).measurable
  have bounded := CalibratedCensoredPosterior.replay_outcome_sound hit r.base _ _ s.eventBand _ accepted
    m.toWorldModel.reading (fun ch x => m.calibrated ch (clocks x)) k m.toWorldModel.target
    (CalibratedPolygonPosterior.integrate_valid integrated).2.1 (m.toWorldModel.fittedReadings dim base)
    (fun sensor used fit => (m.toWorldModel.reading_measurable sensor used fit).aemeasurable)
    m.toWorldModel.target_measurable (m.toWorldModel.target_enclosed dim base)
    (fun i hi => ⟨(valid i hi).1,(valid i hi).2.1⟩)
    (fun i hi => (CoupledPosteriorPhysicalMoments.represents m dim base (some i.name) (by simp [(valid i hi).2.2])).ae)
  let f := fun z => outcomeChance hit c z * physicalLikelihood m.toWorldModel z
  have hf : Measurable f := (outcomeChance_measurable hit c).mul (likelihood_measurable m.toWorldModel)
  have evidence := CoupledPosteriorPrior.original_prior_integral w dim base f hf
  have a := CoupledCensoredPosterior.transport w dim base (targetSet m s.eventBand) (targetSet_measurable m _) f hf
  have b := CoupledCensoredPosterior.transport w dim base (targetSet m s.eventBand)ᶜ (targetSet_measurable m _).compl f hf
  change _ = jointMass m c hit at evidence
  change _ = outcomeTarget m c s.eventBand hit true at a
  change _ = outcomeTarget m c s.eventBand hit false at b
  obtain ⟨⟨eb,ab,bb⟩,split⟩ := bounded
  have he : ProxyCalibration.inside t.evidence (jointMass m c hit) := by rw [← evidence]; exact eb
  have ha : ProxyCalibration.inside t.event (outcomeTarget m c s.eventBand hit true) := by rw [← a]; exact ab
  have hb : ProxyCalibration.inside t.complement (outcomeTarget m c s.eventBand hit false) := by rw [← b]; exact bb
  refine ⟨⟨el,he.1,he.2⟩,⟨al,ha.1,ha.2⟩,⟨bl,hb.1,hb.2⟩,?_⟩
  rw [← evidence,← a,← b]
  exact split

private theorem split_target {n} {w : World n} {held is} (m : ForecastModel w held)
    (c : Coupling is m.calibrated) (int : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (t : Set (Fin n → ℝ)) (ht : MeasurableSet t) :
    let f := physicalLikelihood m.toWorldModel
    (∫ z, t.indicator f z ∂originalPrior w) =
      (∫ z, t.indicator (fun x => outcomeChance true c x * f x) z ∂originalPrior w) +
       ∫ z, t.indicator (fun x => outcomeChance false c x * f x) z ∂originalPrior w := by
  let f := physicalLikelihood m.toWorldModel
  have part (hit : Bool) : Integrable (fun x => outcomeChance hit c x * f x) (originalPrior w) := by
    apply int.mono ((outcomeChance_measurable hit c).aestronglyMeasurable.mul int.aestronglyMeasurable)
    filter_upwards [] with z
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (outcomeChance hit c z),abs_of_nonneg (outcomeChance_unit hit c z).1]
    exact (mul_le_mul_of_nonneg_right (outcomeChance_unit hit c z).2 (norm_nonneg _)).trans (one_mul _).le
  dsimp only
  rw [← integral_add ((part true).indicator ht) ((part false).indicator ht)]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ t
  · simp only [Pi.add_apply,indicator_of_mem hz,outcomeChance,if_true,if_false,Bool.false_eq_true]
    ring
  · simp [hz]

structure Sound {n} (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (yes no : Rows) : Prop where
  selected : selectionOK s qs widths
  worldNames : (s.worlds.map WorldIntegrals.name).Nodup
  originalWidths : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w → ∀ i ∈ instruments qs widths,
    ((w.channels.filter fun c => c.name == i.name).map fun c => c.calibration.instrumentWidth) = [i.width]
  originalDesigns : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w →
    CoupledPlannedOriginals.plannedRolesOK w qs = true
  canonical : ∀ r ∈ s.worlds, ∃ w, lookup r.name r.lawPin = some w ∧
    ∃ m : ForecastModel w s.withheld, CoupledPosteriorCanonical.IsCanonical w s.withheld m.toWorldModel ∧
      Nonempty (Coupling (instruments qs widths) m.calibrated)
  worldBounds : ∀ r ∈ s.worlds, ∀ w, lookup r.name r.lawPin = some w → ∀ (m : ForecastModel w s.withheld)
    (c : Coupling (instruments qs widths) m.calibrated),
    WorldBounds m c s.eventBand r.integral.masses.evidence (rowMasses yes r) (rowMasses no r)

variable {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {yes no : Rows}

theorem Sound.selectedWithheld (sound : Sound s lookup qs widths yes no) :
    ∀ i ∈ instruments qs widths, i.name ∈ s.withheld :=
  fun i hi => (sound.selected.2.2.2.2 i hi).2.2

private theorem row_checked (checked : rowsOK s lookup qs widths yes no = true)
    (r : WorldIntegrals) (hr : r ∈ s.worlds) (w : World n) (found : lookup r.name r.lawPin = some w) :
    originalsOK w s.withheld (instruments qs widths) = true ∧ CoupledPlannedOriginals.plannedRolesOK w qs = true ∧
    0 ≤ r.integral.masses.evidence.1 ∧ accepts true s w (instruments qs widths) r (rowMasses yes r) ∧
    accepts false s w (instruments qs widths) r (rowMasses no r) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 r hr
  simpa only [found,decide_eq_true_eq] using h

theorem reconstructed_experiment {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true)
    (checked : rowsOK s (requestWorld request recover) qs widths yes no = true) :
    Sound s (requestWorld request recover) qs widths yes no := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  have head : selectionOK s qs widths ∧ yes.map Prod.fst = s.worlds.map WorldIntegrals.name ∧
      no.map Prod.fst = s.worlds.map WorldIntegrals.name ∧ (s.worlds.map WorldIntegrals.name).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have valid := head.1.2.2.2.2
  refine ⟨head.1,head.2.2.2,?_,?_,?_,?_⟩
  · intro r hr w found i hi
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row_checked checked r hr w found).1).2 i hi)
  · intro r hr w found
    exact (row_checked checked r hr w found).2.1
  · intro r hr
    obtain ⟨w,found,_⟩ := roster r hr
    have source := (row_checked checked r hr w found).1
    have pass := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp source).1
    have ready := pass.1
    have held : ∀ k ∈ s.withheld, k ∈ w.channels.map (·.name) := of_decide_eq_true pass.2
    obtain ⟨m,canonical⟩ := CoupledPosteriorCanonical.exists_canonical w dim s.withheld ready
    let model : ForecastModel w s.withheld := {
        toWorldModel := m
        withheldMeasurable := by
          intro k mem
          obtain ⟨c,hc,eq⟩ := List.mem_map.mp (held k mem)
          rw [← eq,canonical.2 c hc]
          exact CoupledPosteriorCanonical.calibratedInput_measurable w c
        withheldPhysical := by
          intro c hc _ z fits
          rw [canonical.2 c hc]
          exact CoupledPosteriorCanonical.calibratedInput_physical w dim ready c hc z fits }
    exact ⟨w,found,model,canonical,⟨CoupledJointPredictionWitness.commonNoiseCoupling _ _
      (fun i hi => (valid i hi).1) head.1.2.2.2.1
      (fun i hi => model.withheldMeasurable i.name (valid i hi).2.2)⟩⟩
  · intro r hr w found m c
    obtain ⟨src,original,run⟩ := roster r hr
    have same : w = src := Option.some.inj (found.symm.trans original)
    subst src
    obtain ⟨_,_,elow,inOK,outOK⟩ := row_checked checked r hr w found
    obtain ⟨built,_,integrated⟩ := replay_inputs r.name r.lawPin s.eventBand s.order run
    obtain ⟨verified,geom⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry r hr)
    have fi := CoupledPosteriorReadingLaw.physical_likelihood_integrable m.toWorldModel dim built verified
      (CalibratedPolygonPosterior.integrate_valid integrated).1
    have orig := CoupledPosteriorMeasure.original_world_masses w dim r.name r.lawPin s.eventBand s.withheld
      s.order m.toWorldModel run geom
    have fitted : ProxyCalibration.inside r.integral.masses.evidence m.originalEvidence := by
      rw [← (CoupledPosteriorPhysicalMoments.original_integrals m dim built none (by simp)).1]
      exact orig.1
    have held : ∀ i ∈ instruments qs widths, i.name ∈ s.withheld := fun i hi => (valid i hi).2.2
    refine ⟨⟨elow,fitted.1,fitted.2⟩,?_,?_,?_,CoupledJointPredictionEvent.total_measure m c fi,
      CoupledJointPredictionEvent.event_measure m c fi held,?_⟩
    · intro hit
      cases hit
      · exact outcome_bounds dim run head.1 false outOK m c
      · exact outcome_bounds dim run head.1 true inOK m c
    · simpa only [Set.indicator_univ] using split_target m c fi univ MeasurableSet.univ
    · intro target
      have ht : MeasurableSet (if target then targetSet m s.eventBand else (targetSet m s.eventBand)ᶜ) := by
        cases target
        · exact (targetSet_measurable m _).compl
        · exact targetSet_measurable m _
      exact split_target m c fi _ ht
    · intro hit target
      let t := if target then targetSet m s.eventBand else (targetSet m s.eventBand)ᶜ
      have ht : MeasurableSet t := by
        cases target
        · exact (targetSet_measurable m _).compl
        · exact targetSet_measurable m _
      have eq := CoupledCensoredEvent.outcome_target hit m c fi held s.eventBand target
      change ((jointMeasure m c).restrict (readingEvent m (instruments qs widths) hit)).fst t = _ at eq
      rwa [Measure.fst_apply ht,Measure.restrict_apply (measurable_fst ht)] at eq

#print axioms reconstructed_experiment
end
end SciCert.UQ.CoupledPlannedExperiment
