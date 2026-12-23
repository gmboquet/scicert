import SciCert.UQ.CoupledChronologyPredictiveMeasure
import SciCert.UQ.CalibratedJointPredictionMeasure

/-! Joint withheld rectangle events on the original conditional chronology windows. -/
namespace SciCert.UQ.CoupledChronologyJointPredictiveMeasure

open MeasureTheory Set
open scoped ENNReal
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open CoupledHistoryOriginals (World)
open CoupledChronologyPrior (Component conditionalPrior priorMeasure)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Entry components)
open CoupledChronologyComponentMeasure (Item componentWeight)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorMeasure (registeredSensors physicalLikelihood likelihood_measurable)
open CalibratedPredictiveMeasure (Masses)
open CalibratedPosteriorBounds (MassBound weightedBand weightedMass)
open CalibratedForecastInstruments (Instrument InstrumentValid)
open CoupledJointPredictionLaw (Coupling)
open CoupledChronologyPredictiveMeasure
  (clipped? clipped_inputs measure_transport transported_integral zero Slots reported roster_integral)

def InstrumentsOK {n : Nat} (w : World n) (held : List String) (qs : List Instrument) : Prop :=
  let sensors := registeredSensors w held
  2 ≤ qs.length ∧ qs.length ≤ 8 ∧ (qs.map Instrument.name).Nodup ∧
    (∀ q ∈ qs, q.name ∈ held ∧ InstrumentValid q ∧
      ((sensors.filter fun s => s.name == q.name).map fun s => (s.fitted, s.instrumentWidth)) =
        [(false, q.width)]) ∧
    (∀ s ∈ sensors, s.fitted = true → s.reading.1 < s.reading.2)

instance {n : Nat} (w : World n) (held : List String) (qs : List Instrument) :
    Decidable (InstrumentsOK w held qs) := by
  unfold InstrumentsOK InstrumentValid
  infer_instance

/-- A null chronology window may carry no prior weight and has no conditional
forecast. A positive-area window uses the common fitted likelihood and joint integrator. -/
def component? {n : Nat} (w : World n) (held : List String) (first second : String)
    (c : Component) (weight : ℚ) (qs : List Instrument) : Option (Option Masses) := do
  let (_, cut) ← clipped? w first second c
  if InstrumentsOK w held qs ∧ 0 ≤ weight then
    if cut.integral [] = 0 then
      if weight = 0 then return none else none
    else
      let raw ← CalibratedJointPredictionMeasure.replay cut (registeredSensors w held) qs
      if 0 ≤ raw.evidence.1 ∧ 0 ≤ raw.event.1 ∧ 0 ≤ raw.complement.1 then return some raw else none
  else none

def world? {n : Nat} (w : World n) (q : Registration) (r : Entry) (slots : Slots)
    (qs : List Instrument) : Option Masses :=
  if (slots.map Prod.fst = r.2.components.map Prod.fst ∧ (slots.map Prod.fst).Nodup ∧
      CoupledChronologyPrior.worldBands (components q r) = some r.2.bands ∧ r.2.components ≠ []) ∧
      (r.2.components.all fun v => match slots.lookup v.1 with
        | none => false
        | some output => decide (component? w q.withheld q.first q.second v.2
            (componentWeight q r v) qs = some output)) = true then
    let band := fun (get : Masses → Band) =>
      weightedBand r.2.components (componentWeight q r) (fun v => get (reported slots v.1))
    some ⟨band Masses.evidence, band Masses.event, band Masses.complement⟩
  else none

noncomputable section

variable {n : Nat} {w : World n} {held : List String} {qs : List Instrument}

def rectangleMass (m : ForecastModel w held) (joint : Coupling qs m.calibrated)
    (μ : Measure (Fin n → ℝ)) (hit : Bool) : ℝ :=
  ∫ z, (if hit then joint.chance z else 1 - joint.chance z) * physicalLikelihood m.toWorldModel z ∂μ

structure ComponentSound (m : ForecastModel w held) (joint : Coupling qs m.calibrated)
    (a b : Clock) (c : Component) (weight : ℚ) (out : Option Masses) : Prop where
  instruments : InstrumentsOK w held qs
  geometry : CoupledPosteriorPrior.originalPrior w (CoupledLagWindowMeasure.lagSet a b c.band) =
    ENNReal.ofReal (c.probability : ℝ)
  admitted : 0 ≤ weight ∧ (weight = 0 ∨ 0 < c.probability)
  null : out = none ↔ c.probability = 0
  finite : IsFiniteMeasure (conditionalPrior w a b c.band)
  evidence : MassBound (out.getD zero).evidence
    (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band)
  event : MassBound (out.getD zero).event (rectangleMass m joint (conditionalPrior w a b c.band) true)
  complement : MassBound (out.getD zero).complement
    (rectangleMass m joint (conditionalPrior w a b c.band) false)
  partition : (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band) =
    rectangleMass m joint (conditionalPrior w a b c.band) true +
      rectangleMass m joint (conditionalPrior w a b c.band) false

theorem component_sound (hn : n = 1 ∨ n = 2) (first second : String) (c : Component) (weight : ℚ)
    (m : ForecastModel w held) (joint : Coupling qs m.calibrated)
    (a b : Clock) (named : NamedClocks w first second a b) {out : Option Masses}
    (run : component? w held first second c weight qs = some out) :
    ComponentSound m joint a b c weight out := by
  unfold component? at run
  obtain ⟨⟨base, cut⟩, built, rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨source, hb, hc, pos, cut0, ratio, region⟩ := clipped_inputs hn a b named built
  obtain ⟨geo, transport⟩ := measure_transport hn a b c base cut source hb hc pos ratio region
  dsimp only at rest
  split at rest
  · rename_i valid
    split at rest
    · rename_i empty
      split at rest
      · rename_i weight0
        cases Option.some.inj rest
        have null : c.probability = 0 := by simp [ratio, empty]
        have μ0 : conditionalPrior w a b c.band = 0 := by
          have zeroSet : CoupledPosteriorPrior.originalPrior w (CoupledLagWindowMeasure.lagSet a b c.band) = 0 := by
            simp [geo, null]
          simp [conditionalPrior, Measure.restrict_eq_zero.mpr zeroSet]
        refine ⟨valid.1, geo, ⟨valid.2, Or.inl weight0⟩, by simp [null], by rw [μ0]; infer_instance,
          ?_, ?_, ?_, ?_⟩ <;>
          simp [μ0, zero, rectangleMass] <;> exact ⟨le_rfl, by norm_num, by norm_num⟩
      · cases rest
    · rename_i nonempty
      have gp : 0 < c.probability := by
        rw [ratio]
        exact div_pos (lt_of_le_of_ne cut0 (Ne.symm nonempty)) pos
      obtain ⟨raw, replayed, rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest
      · rename_i endpoints
        cases Option.some.inj rest
        have subset : domain cut.rows ⊆ domain base.rows := by
          rw [region]
          exact inter_subset_left
        obtain ⟨_, _, _, registered, positive⟩ := valid.1
        let clocks := CoupledPosteriorOriginals.clocks (n := n)
        let kernel := joint.pullback clocks (CoupledPosteriorDomain.clocks_continuous n).measurable
        let target := CalibratedPosteriorSensors.response w.target
        have fitted : CalibratedPosteriorMeasure.FittedReadings cut (registeredSensors w held) m.toWorldModel.reading :=
          (ae_mono (Measure.restrict_mono subset le_rfl)) (m.toWorldModel.fittedReadings hn source)
        have represented (q : Instrument) (used : q ∈ qs) :
            CalibratedMomentMeasure.Represents cut (registeredSensors w held) target (some q.name)
              (fun x => m.calibrated q.name (clocks x)) := by
          have key : some q.name ∈ none :: held.map some := by simp [(registered q used).1]
          intro x hx
          exact CoupledPosteriorPhysicalMoments.represents m hn source (some q.name) key x (subset hx)
        have bounds := CalibratedJointPredictionMeasure.replay_sound cut _ _ replayed m.toWorldModel.reading
          (fun k x => m.calibrated k (clocks x)) kernel target positive fitted
          (fun s hs fit => (m.toWorldModel.reading_measurable s hs fit).aemeasurable)
          (fun q used => (registered q used).2.1) (fun q used => (represented q used).ae)
        let μ := conditionalPrior w a b c.band
        letI : IsProbabilityMeasure μ := by
          constructor
          rw [show μ = conditionalPrior w a b c.band from rfl, conditionalPrior, Measure.smul_apply,
            Measure.restrict_apply_univ, smul_eq_mul, geo]
          exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast gp)))
            ENNReal.ofReal_ne_top
        have hl := likelihood_measurable m.toWorldModel
        have e := transported_integral cut μ transport _ hl
        have y := transported_integral cut μ transport _ (joint.measured.mul hl)
        have o := transported_integral cut μ transport _
          (((measurable_const : Measurable (fun _ : Fin n → ℝ => (1 : ℝ))).sub joint.measured).mul hl)
        obtain ⟨⟨eb, yb, ob⟩, partition⟩ := bounds
        change _ = rectangleMass m joint μ true at y
        change _ = rectangleMass m joint μ false at o
        refine ⟨valid.1, geo, ⟨valid.2, Or.inr gp⟩, by simp [ne_of_gt gp], inferInstance, ?_, ?_, ?_, ?_⟩
        · rw [← e]
          exact ⟨endpoints.1, eb.1, eb.2⟩
        · rw [← y]
          exact ⟨endpoints.2.1, yb.1, yb.2⟩
        · rw [← o]
          exact ⟨endpoints.2.2, ob.1, ob.2⟩
        · rw [← e, ← y, ← o]
          exact partition
      · cases rest
  · cases rest

private theorem rectangle_integrable (m : ForecastModel w held) (joint : Coupling qs m.calibrated)
    (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (hit : Bool) :
    Integrable (fun z => (if hit then joint.chance z else 1 - joint.chance z) *
      physicalLikelihood m.toWorldModel z) μ := by
  let chance := fun z => if hit then joint.chance z else 1 - joint.chance z
  have measured : Measurable chance := by
    cases hit with
    | false => exact measurable_const.sub joint.measured
    | true => exact joint.measured
  have unit (z : Fin n → ℝ) : 0 ≤ chance z ∧ chance z ≤ 1 := by
    cases hit with
    | false => exact ⟨sub_nonneg.mpr (joint.unit z).2, sub_le_self _ (joint.unit z).1⟩
    | true => exact joint.unit z
  have likelihood := CoupledChronologyPrior.likelihood_integrable m.toWorldModel μ
  apply likelihood.mono (measured.aestronglyMeasurable.mul likelihood.aestronglyMeasurable)
  filter_upwards [] with z
  change ‖chance z * _‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (chance z), abs_of_nonneg (unit z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (unit z).2

structure WorldSound (q : Registration) (r : Entry) (slots : Slots)
    (m : ForecastModel w q.withheld) (joint : Coupling qs m.calibrated)
    (a b : Clock) (out : Masses) : Prop where
  components : ∀ v ∈ r.2.components, ∃ result, slots.lookup v.1 = some result ∧
    ComponentSound m joint a b v.2 (componentWeight q r v) result
  evidence : MassBound out.evidence
    (∫ z, physicalLikelihood m.toWorldModel z ∂priorMeasure w a b (CoupledChronologyMixture.components q r))
  event : MassBound out.event (rectangleMass m joint (priorMeasure w a b (CoupledChronologyMixture.components q r)) true)
  complement : MassBound out.complement (rectangleMass m joint (priorMeasure w a b (CoupledChronologyMixture.components q r)) false)
  partition : (∫ z, physicalLikelihood m.toWorldModel z ∂priorMeasure w a b (CoupledChronologyMixture.components q r)) =
    rectangleMass m joint (priorMeasure w a b (CoupledChronologyMixture.components q r)) true +
      rectangleMass m joint (priorMeasure w a b (CoupledChronologyMixture.components q r)) false

theorem world_sound (hn : n = 1 ∨ n = 2) (q : Registration) (r : Entry) (slots : Slots)
    (m : ForecastModel w q.withheld) (joint : Coupling qs m.calibrated) (a b : Clock)
    (named : NamedClocks w q.first q.second a b) {out : Masses}
    (run : world? w q r slots qs = some out) : WorldSound q r slots m joint a b out := by
  unfold world? at run
  split at run
  · rename_i valid
    cases Option.some.inj run
    let weight := componentWeight q r
    let cells := r.2.components
    let μ := fun v : Item => conditionalPrior w a b v.2.band
    let original := priorMeasure w a b (components q r)
    have checks (v : Item) (used : v ∈ cells) : ∃ o, slots.lookup v.1 = some o ∧
        component? w q.withheld q.first q.second v.2 (weight v) qs = some o := by
      have checked := List.all_eq_true.mp valid.2 v used
      cases found : slots.lookup v.1 with
      | none => simp [found] at checked
      | some o => exact ⟨o, rfl, by simpa [found, weight] using checked⟩
    have certified (v : Item) (used : v ∈ cells) : ∃ o, slots.lookup v.1 = some o ∧
        ComponentSound m joint a b v.2 (weight v) o := by
      obtain ⟨o, found, accepted⟩ := checks v used
      exact ⟨o, found, component_sound hn q.first q.second v.2 (weight v) m joint a b named accepted⟩
    have item (v : Item) (used : v ∈ cells) :=
      component_sound hn q.first q.second v.2 (weight v) m joint a b named (checks v used).choose_spec.2
    have weight0 (v : Item) (used : v ∈ cells) := (item v used).admitted.1
    have part (v : Item) (used : v ∈ cells) := CoupledChronologyPrior.conditional_component w a b (weight v, v.2)
      (item v used).geometry (item v used).admitted.2
    have integral (g : (Fin n → ℝ) → ℝ) (integrable : ∀ v ∈ cells, Integrable g (μ v)) :
        (∫ z, g z ∂original) = weightedMass cells weight (fun v => ∫ z, g z ∂μ v) := by
      have same : components q r = cells.map (fun v => (weight v, v.2)) := by
        unfold components
        apply List.map_congr_left
        intro v _
        cases v
        rfl
      dsimp only [original]
      rw [same]
      exact (roster_integral w a b weight cells g part weight0 integrable).2
    have evidence := integral (physicalLikelihood m.toWorldModel) (fun v used => by
      letI := (item v used).finite
      exact CoupledChronologyPrior.likelihood_integrable m.toWorldModel _)
    have event (hit : Bool) :
        rectangleMass m joint original hit =
          weightedMass cells weight (fun v => rectangleMass m joint (μ v) hit) :=
      integral _ (fun v used => by
        letI := (item v used).finite
        exact rectangle_integrable m joint _ hit)
    refine ⟨certified, ?_, ?_, ?_, ?_⟩
    · rw [evidence]
      apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ weight0
      intro v used
      obtain ⟨o, found, bound⟩ := certified v used
      simpa [reported, found] using bound.evidence
    · rw [event true]
      apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ weight0
      intro v used
      obtain ⟨o, found, bound⟩ := certified v used
      simpa [reported, found] using bound.event
    · rw [event false]
      apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ weight0
      intro v used
      obtain ⟨o, found, bound⟩ := certified v used
      simpa [reported, found] using bound.complement
    · rw [evidence, event true, event false, ← CalibratedPosteriorBounds.weightedMass_add]
      unfold weightedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro v used
      exact congrArg ((weight v : ℝ) * ·) (item v used).partition
  · cases run

#print axioms component_sound
#print axioms world_sound

end
end SciCert.UQ.CoupledChronologyJointPredictiveMeasure
