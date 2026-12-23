import SciCert.UQ.CoupledJointPrediction
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The fitted likelihood weights the original history prior. The registered
conditional noise kernel then gives a measure on shared histories and complete
future error vectors, including when the fitted evidence vanishes. -/
namespace SciCert.UQ.CoupledJointPredictionEvent

open Set MeasureTheory ProbabilityTheory
open CalibratedForecastInstruments (Instrument)
open CalibratedPosteriorBounds (MassBound)
open CoupledHistoryOriginals (World)
open CoupledJointPredictionLaw (Sample Coupling rectangle rectangle_measurable)
open CoupledJointPrediction (instruments jointMass)
open CoupledPosteriorMeasure (physicalLikelihood registeredSensors replay_inputs)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorOriginals (Reconstruction reconstruct)
open CoupledPosteriorPredictive (Registration Rows bands)
open CoupledPosteriorPrior (originalPrior)

noncomputable section

def noiseKernel {Z : Type*} [MeasurableSpace Z] {qs centers} (c : Coupling (Z := Z) qs centers) :
    Kernel Z Sample := ⟨c.law,c.law_measurable⟩

instance {Z : Type*} [MeasurableSpace Z] {qs centers} (c : Coupling (Z := Z) qs centers) :
    IsMarkovKernel (noiseKernel c) := ⟨c.normalized⟩

variable {n : Nat} {w : World n} {held : List String} {qs : List Instrument}

def jointMeasure (m : ForecastModel w held) (c : Coupling qs m.calibrated) :
    Measure ((Fin n → ℝ) × Sample) :=
  ((originalPrior w).withDensity (fun z => ENNReal.ofReal (physicalLikelihood m.toWorldModel z))).compProd
    (noiseKernel c)

def readingEvent (m : ForecastModel w held) (is : List Instrument) (hit : Bool) :
    Set ((Fin n → ℝ) × Sample) :=
  let allHit := {p : (Fin n → ℝ) × Sample | p.2 ∈ rectangle (fun k => m.calibrated k p.1) is}
  if hit then allHit else allHitᶜ

theorem section_measure (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (z : Fin n → ℝ) (hit : Bool) :
    noiseKernel c z (Prod.mk z ⁻¹' readingEvent m qs hit) =
      ENNReal.ofReal (if hit then c.chance z else 1-c.chance z) := by
  let r := rectangle (fun k => m.calibrated k z) qs
  letI := c.normalized z
  cases hit with
  | false =>
    change c.law z rᶜ = ENNReal.ofReal (1-(c.law z).real r)
    rw [← ofReal_measureReal (μ := c.law z) (s := rᶜ),measureReal_compl (rectangle_measurable _ _),
      measureReal_univ_eq_one]
  | true =>
    change c.law z r = ENNReal.ofReal ((c.law z).real r)
    exact (ofReal_measureReal (μ := c.law z) (s := r)).symm

private theorem likelihood_nonnegative (m : ForecastModel w held) :
    0 ≤ᵐ[originalPrior w] physicalLikelihood m.toWorldModel :=
  Filter.Eventually.of_forall fun z =>
    CalibratedPosteriorMeasure.registeredLikelihood_nonnegative (registeredSensors w held) m.calibrated z

/-- The mass of a hit, or of its complement, under the complete joint law. -/
theorem event_measure (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w))
    (selected : ∀ i ∈ qs, i.name ∈ held) (hit : Bool) :
    jointMeasure m c (readingEvent m qs hit) = ENNReal.ofReal (jointMass m c hit) := by
  let p := fun z => if hit then c.chance z else 1-c.chance z
  let L := physicalLikelihood m.toWorldModel
  letI := isFiniteMeasure_withDensity_ofReal integrable.2
  have measurableEvent : MeasurableSet (readingEvent m qs hit) := by
    have rect := CoupledJointPredictionWitness.jointSet_measurable qs m.calibrated
      (fun i hi => m.withheldMeasurable i.name (selected i hi))
    cases hit
    · exact rect.compl
    · exact rect
  have measured : Measurable p := by
    cases hit
    · exact measurable_const.sub c.measured
    · exact c.measured
  have unit (z) : 0 ≤ p z ∧ p z ≤ 1 := by
    have bounds := c.unit z
    cases hit
    · change 0 ≤ 1-c.chance z ∧ 1-c.chance z ≤ 1
      exact ⟨sub_nonneg.mpr bounds.2,sub_le_self _ bounds.1⟩
    · exact bounds
  have weighted : Integrable (fun z => p z * L z) (originalPrior w) := by
    apply integrable.mono (measured.aestronglyMeasurable.mul integrable.aestronglyMeasurable)
    filter_upwards [] with z
    change ‖p z * L z‖ ≤ ‖L z‖
    rw [norm_mul,Real.norm_eq_abs (p z),abs_of_nonneg (unit z).1]
    exact (mul_le_mul_of_nonneg_right (unit z).2 (norm_nonneg (L z))).trans (one_mul _).le
  have positive : 0 ≤ᵐ[originalPrior w] (fun z => p z * L z) :=
    (likelihood_nonnegative m).mono fun z hz => mul_nonneg (unit z).1 hz
  rw [jointMeasure,Measure.compProd_apply measurableEvent]
  simp_rw [section_measure m c]
  change (∫⁻ z, ENNReal.ofReal (p z) ∂(originalPrior w).withDensity (fun z => ENNReal.ofReal (L z))) =
    ENNReal.ofReal (∫ z, p z * L z ∂(originalPrior w))
  rw [lintegral_withDensity_eq_lintegral_mul₀ integrable.aemeasurable.ennreal_ofReal
    measured.ennreal_ofReal.aemeasurable,ofReal_integral_eq_lintegral_ofReal weighted positive]
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (L z) * ENNReal.ofReal (p z) = ENNReal.ofReal (p z * L z)
  rw [ENNReal.ofReal_mul (unit z).1,mul_comm]

theorem total_measure (m : ForecastModel w held) (c : Coupling qs m.calibrated)
    (integrable : Integrable (physicalLikelihood m.toWorldModel) (originalPrior w)) :
    jointMeasure m c univ = ENNReal.ofReal m.originalEvidence := by
  letI := isFiniteMeasure_withDensity_ofReal integrable.2
  rw [jointMeasure,Measure.compProd_apply_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ofReal_integral_eq_lintegral_ofReal integrable (likelihood_nonnegative m)).symm

def EventMeasures (s : Reconstruction) (lookup : String → String → Option (World n))
    (regs : List Registration) (widths : List ℚ) (rows : Rows) : Prop :=
  ∀ row ∈ s.worlds, ∀ w, lookup row.name row.lawPin = some w →
    ∀ (m : ForecastModel w s.withheld) (c : Coupling (instruments regs widths) m.calibrated),
      jointMeasure m c univ = ENNReal.ofReal m.originalEvidence ∧
      ∀ hit : Bool,
        let event := readingEvent m (instruments regs widths) hit
        jointMeasure m c event = ENNReal.ofReal (jointMass m c hit) ∧
          MassBound (if hit then (bands rows row).1 else (bands rows row).2) ((jointMeasure m c).real event)

theorem reconstructed_events {s : Reconstruction} {request physicalModel wrapperPin targetId}
    {recover : SciCert.Wire.Value → String → String → Option (World n)}
    {regs : List Registration} {widths : List ℚ} {rows : Rows}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true)
    (forecast : CoupledJointPrediction.Sound s (requestWorld request recover) regs widths rows) :
    EventMeasures s (requestWorld request recover) regs widths rows := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  intro row member w found m c
  obtain ⟨source,original,run⟩ := original_roster_of_reconstruct parsed row member
  have same : w = source := Option.some.inj (found.symm.trans original)
  subst source
  obtain ⟨built,_,integrated⟩ := replay_inputs row.name row.lawPin s.eventBand s.order run
  have verified := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).1
  have integrable := CoupledPosteriorReadingLaw.physical_likelihood_integrable m.toWorldModel dim built verified
    (CalibratedPolygonPosterior.integrate_valid integrated).1
  obtain ⟨_,_,_,_,selected⟩ := forecast.selected
  obtain ⟨_,yes,no,_⟩ := forecast.worldBounds row member w found m c
  refine ⟨total_measure m c integrable,?_⟩
  intro hit
  have measured := event_measure m c integrable (fun i hi => (selected i hi).2.2) hit
  refine ⟨measured,?_⟩
  have bound : MassBound (if hit then (bands rows row).1 else (bands rows row).2) (jointMass m c hit) := by
    cases hit
    · exact no
    · exact yes
  have lower : 0 ≤ jointMass m c hit := le_trans (by exact_mod_cast bound.nonnegative) bound.lower
  change MassBound _ ((jointMeasure m c (readingEvent m (instruments regs widths) hit)).toReal)
  rw [measured,ENNReal.toReal_ofReal lower]
  exact bound

#print axioms event_measure
#print axioms total_measure
#print axioms reconstructed_events
end
end SciCert.UQ.CoupledJointPredictionEvent
