import SciCert.UQ.CalibratedOrderMeasure
import SciCert.UQ.StratigraphicDateMeasure

/-! Order of the original geological horizons under the fitted observation
likelihood, on the original archive's shared calibration and deposition plane. -/
namespace SciCert.UQ.StratigraphicOrderMeasure

open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated Masses integrate_records)
open CalibratedPosteriorBounds (Direction Contains MassBound weightedMass_add)
open CalibratedPosteriorMeasure
open StratigraphicDateMeasure (WorldReadings)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (ScenarioReport scenarios)
open StratigraphicPosteriorReports (Rows Reports mass weightsOK weight weightsOK_lookup
  namedScenario_of_prior namedNormalizer_encloses component enclosure relation)
open MeasureTheory Set

private def directions : List Direction := [.before,.after,.tie]

private def orderLowers (m : Masses) : Bool :=
  decide (0 ≤ m.evidence.1) &&
    directions.all (fun d => decide (0 ≤ (d.part m).1 ∧ 0 ≤ (d.other m).1))

private def archiveCheck (followup : Bool) (first second : String) (a : ArchiveIntegrals) : Bool :=
  match a.clock, a.inputs.domains followup with
  | some c, some regions =>
    decide (c.names = (first,second)) && a.worlds.all fun w =>
      match w.phase followup with
      | none => false
      | some run => orderLowers run.masses &&
        CalibratedOrderMeasure.checkRegions regions (a.inputs.prior.integral []) w.registered c.lag run.masses
  | _, _ => false

def orderChecks (study : Reconstruction) (followup : Bool) (first second : String) : Bool :=
  study.order && study.archives.all (archiveCheck followup first second)

theorem order_clock {study : Reconstruction} {phase : Bool} {first second : String}
    (checked : orderChecks study phase first second = true) (a : ArchiveIntegrals) (used : a ∈ study.archives) :
    ∃ clock, a.clock = some clock := by
  unfold orderChecks at checked
  have entered := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 a used
  cases found : a.clock with
  | none => simp [archiveCheck,found] at entered
  | some clock => exact ⟨clock,rfl⟩

noncomputable section

private abbrev Point := Fin 2 → ℝ

def geologicalEvent (clock : EventClock) (d : Direction) : Set Point :=
  let a := fun x : Point => eventSeconds clock.first (x clock.index)
  let b := fun x : Point => eventSeconds clock.second (x clock.index)
  match d with
  | .before => {x | a x < b x}
  | .after => {x | b x < a x}
  | .tie => {x | a x = b x}

theorem geological_selection (clock : EventClock) (d : Direction) :
    CalibratedOrderMeasure.selection d clock.lag = geologicalEvent clock d := by
  ext x
  cases d with
  | before => exact first_before_iff clock.index clock.first clock.second x
  | after =>
    have clockDifference := original_lag_seconds clock.index clock.first clock.second x
    change clock.lag.realValue x < 0 ↔
      eventSeconds clock.second (x clock.index) < eventSeconds clock.first (x clock.index)
    change 31557600 * clock.lag.realValue x =
      eventSeconds clock.second (x clock.index) - eventSeconds clock.first (x clock.index) at clockDifference
    constructor <;> intro h <;> linarith only [clockDifference,h]
  | tie => exact tie_iff clock.index clock.first clock.second x

def geologicalMass (a : ArchiveIntegrals) {w : WorldIntegrals} {regions : List Region}
    (data : WorldReadings w regions) (s : Set Point) : ℝ :=
  ∫ x in datedSupport regions, s.indicator (registeredLikelihood w.registered data.reading) x
    ∂(uniformPrior a.inputs.prior)

def PhysicalOrderMasses (study : Reconstruction) (followup : Bool) (d : Direction) (yes no : WorldId → ℝ) : Prop :=
  ∀ a ∈ study.archives, ∀ w ∈ a.worlds, ∃ c, a.clock = some c ∧
    ∃ regions, a.inputs.domains followup = some regions ∧ ∃ data : WorldReadings w regions,
      yes (a.name,w.name) = geologicalMass a data (geologicalEvent c d) ∧
      no (a.name,w.name) = geologicalMass a data (geologicalEvent c d)ᶜ

theorem physical_order_rows (study : Reconstruction) (followup : Bool) {first second : String}
    (checks : orderChecks study followup first second = true)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true) (rows : Rows) (opened : study.phaseIntegrals followup = some rows)
    (d : Direction) (yes no : WorldId → ℝ) (actual : PhysicalOrderMasses study followup d yes no) :
    ∀ row ∈ rows, MassBound row.2.masses.evidence (yes row.1 + no row.1) ∧
      MassBound (d.part row.2.masses) (yes row.1) ∧ MassBound (d.other row.2.masses) (no row.1) := by
  intro row used
  obtain ⟨a, ha, w, hw, identity, published⟩ := study.phaseIntegrals_source followup opened used
  obtain ⟨clock, retained, regions, dated, data, eventValue, otherValue⟩ := actual a ha w hw
  have studyOK : study.order = true ∧ study.archives.all (archiveCheck followup first second) = true := by
    simpa only [orderChecks, Bool.and_eq_true] using checks
  have archiveOK := List.all_eq_true.mp studyOK.2 a ha
  simp only [archiveCheck, retained, dated, Bool.and_eq_true] at archiveOK
  have rowOK : orderLowers row.2.masses = true ∧ CalibratedOrderMeasure.checkRegions regions
      (a.inputs.prior.integral []) w.registered clock.lag row.2.masses = true := by
    have checked := List.all_eq_true.mp archiveOK.2 w hw
    simpa only [published, Bool.and_eq_true] using checked
  have signs := Bool.and_eq_true_iff.mp rowOK.1
  have positiveEvidence : 0 ≤ row.2.masses.evidence.1 := of_decide_eq_true signs.1
  have included : d ∈ directions := by cases d <;> simp [directions]
  have positiveSides : 0 ≤ (d.part row.2.masses).1 ∧ 0 ≤ (d.other row.2.masses).1 :=
    of_decide_eq_true (List.all_eq_true.mp signs.2 d included)
  have original := source a ha
  have replayed := original.replayed w hw followup regions row.2 dated published
  simp only [ArchiveIntegrals.lag, retained, Option.map_some] at replayed
  obtain ⟨root, trace, ordered⟩ := a.phase_geometry original (List.all_eq_true.mp geometry a ha)
    (List.all_eq_true.mp separation a ha) w hw followup regions row.2 dated published
  have verified (r : Region) (hr : r ∈ regions) : r.verified = true :=
    List.all_eq_true.mp trace r (integrate_records replayed hr)
  have disjoint := datedSeparation_sound regions a.inputs.dateCoordinate verified ordered
  have inPrior := original.contained followup regions dated
  have bounds := CalibratedOrderMeasure.integrate_uniform_order_regions a.inputs.prior root regions w.target
    a.inputs.event w.registered clock.lag replayed trace rowOK.2 inPrior disjoint data.reading data.adopted data.measured d
  let likelihood := registeredLikelihood w.registered data.reading
  have integrable : IntegrableOn likelihood (datedSupport regions) :=
    (regionalIntegral_support regions likelihood disjoint (fun r hr =>
      registeredLikelihood_integrable r (verified r hr) w.registered data.reading (data.measured r hr))).1
  let selection := CalibratedOrderMeasure.selection d clock.lag
  have eq := geological_selection clock d
  have partition := CalibratedOrderMeasure.support_partition a.inputs.prior root (datedSupport regions)
    selection (datedSupport_subset regions inPrior) (CalibratedOrderMeasure.selection_measurable d clock.lag)
    likelihood integrable
  change data.evidence a.inputs.prior = geologicalMass a data selection + geologicalMass a data selectionᶜ at partition
  change ProxyCalibration.inside row.2.masses.evidence (data.evidence a.inputs.prior) ∧
    ProxyCalibration.inside (d.part row.2.masses) (geologicalMass a data selection) ∧
    ProxyCalibration.inside (d.other row.2.masses) (geologicalMass a data selectionᶜ) at bounds
  rw [partition] at bounds
  dsimp only [selection] at bounds
  rw [eq] at bounds
  rw [identity, eventValue, otherValue]
  exact ⟨⟨positiveEvidence,bounds.1.1,bounds.1.2⟩,
    ⟨positiveSides.1,bounds.2.1.1,bounds.2.1.2⟩,⟨positiveSides.2,bounds.2.2.1,bounds.2.2.2⟩⟩

def PhysicalOrderEncloses (study : Reconstruction) (followup : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals followup = some rows → scenarios study followup = some reports →
    ∀ d (yes no : WorldId → ℝ), PhysicalOrderMasses study followup d yes no →
    ∀ name p, (name,p) ∈ study.priors →
      let evidence := mass rows p yes + mass rows p no
      let probability := mass rows p yes / evidence
      ∃ r, (name,r) ∈ reports ∧ MassBound r.normalizer evidence ∧
        (r.normalizer.2 = 0 → evidence = 0) ∧
        (∀ c, r.conditional = some c →
          0 < evidence ∧ ∀ band, c.orders[d.index]? = some band → Contains band probability) ∧
        (∀ hull, enclosure (some d) reports = some hull → 0 < evidence ∧ Contains hull probability)

theorem physical_order_encloses (study : Reconstruction) (followup : Bool) {first second : String}
    (checks : orderChecks study followup first second = true)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true)
    (weights : (study.phaseIntegrals followup).map (weightsOK study) = some true) :
    PhysicalOrderEncloses study followup := by
  intro rows reports opened published d yes no actual name p registered
  dsimp only
  have rowsSound := physical_order_rows study followup checks source geometry separation rows opened d yes no actual
  have weightsOK' : weightsOK study rows = true := by simpa [opened] using weights
  obtain ⟨r, entered, run⟩ := namedScenario_of_prior study followup rows reports opened published name p registered
  have normalizer : MassBound r.normalizer (mass rows p yes + mass rows p no) := by
    have total := namedNormalizer_encloses weightsOK' registered run (fun id => yes id + no id)
      (fun row used => (rowsSound row used).1)
    rw [mass, weightedMass_add] at total
    exact total
  have ordered : study.order = true := (Bool.and_eq_true_iff.mp checks).1
  have localOrder (c : StratigraphicPosteriorMixture.Conditional) (hc : r.conditional = some c) :
      0 < mass rows p yes + mass rows p no ∧
      ∀ band, c.orders[d.index]? = some band →
        Contains band (mass rows p yes / (mass rows p yes + mass rows p no)) := by
    unfold StratigraphicPosteriorMixture.scenario at run
    obtain ⟨raw, accepted, output⟩ := Option.bind_eq_some_iff.mp run
    have wrapper : (⟨raw.normalizer, raw.conditional.map fun part =>
      ⟨part.worlds,part.groups,part.target,part.targetMean,part.orders,part.predictions⟩⟩ : ScenarioReport) = r :=
      Option.some.inj output
    rw [← wrapper] at hc
    obtain ⟨rawConditional, available, rfl⟩ := Option.map_eq_some_iff.mp hc
    have lookup (row : WorldId × Integrated) (used : row ∈ rows) :=
      weightsOK_lookup weightsOK' registered used
    have positive := (CalibratedPosteriorBounds.scenario_normalizer (study.archives.map ArchiveIntegrals.name)
      study.withheld study.order rows p (weight p) (fun r h => (lookup r h).1) accepted).2.mp
      (by simp [available])
    have evidencePositive : 0 < mass rows p yes + mass rows p no :=
      normalizer.positive_of_lower (by simpa only [← wrapper] using positive)
    refine ⟨evidencePositive, ?_⟩
    intro band bound
    rw [ordered] at accepted
    exact CalibratedPosteriorBounds.scenario_order_encloses (study.archives.map ArchiveIntegrals.name)
      study.withheld d rows p (weight p) (fun r h => (lookup r h).1) accepted available bound yes no
      (fun r h => (lookup r h).2) (fun r h => (rowsSound r h).2.1) (fun r h => (rowsSound r h).2.2) evidencePositive
  refine ⟨r, entered, normalizer, normalizer.zero_of_upper, localOrder, ?_⟩
  intro hull publishedHull
  obtain ⟨bands, collected, hullEq⟩ := Option.bind_eq_some_iff.mp publishedHull
  obtain ⟨band, member, included⟩ := CalibratedPosteriorStudy.map_some_member (component (some d)) reports collected entered
  cases outcome : r.conditional with
  | none => simp [component, outcome] at included
  | some c =>
    have orderBand : c.orders[d.index]? = some band := by simpa [component, outcome] using included
    obtain ⟨positive, bounded⟩ := localOrder c outcome
    exact ⟨positive, CalibratedPosteriorStudy.hull_contains hullEq member _ (bounded band orderBand)⟩

def relationName : Direction → String
  | .before => "first-before-second"
  | .after => "second-before-first"
  | .tie => "equal"

private theorem unit_hull {reports : Reports} {name : String} (output : relation reports = some name) :
    ∃ d : Direction, name = relationName d ∧ enclosure (some d) reports = some (1,1) := by
  unfold relation at output
  split at output
  · exact ⟨.before,(Option.some.inj output).symm,by assumption⟩
  · split at output
    · exact ⟨.after,(Option.some.inj output).symm,by assumption⟩
    · split at output
      · exact ⟨.tie,(Option.some.inj output).symm,by assumption⟩
      · contradiction

def PhysicalOrderRelation (study : Reconstruction) (followup : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals followup = some rows → scenarios study followup = some reports →
    ∀ label, relation reports = some label → ∃ d : Direction, label = relationName d ∧
      ∀ (yes no : WorldId → ℝ), PhysicalOrderMasses study followup d yes no →
      ∀ name p, (name,p) ∈ study.priors →
        0 < mass rows p yes + mass rows p no ∧ mass rows p yes / (mass rows p yes + mass rows p no) = 1

theorem physical_order_relation (study : Reconstruction) (followup : Bool)
    (sound : PhysicalOrderEncloses study followup) : PhysicalOrderRelation study followup := by
  intro rows reports opened published label output
  obtain ⟨d, same, point⟩ := unit_hull output
  refine ⟨d, same, ?_⟩
  intro yes no actual name p registered
  obtain ⟨_,_,_,_,_,hulls⟩ := sound rows reports opened published d yes no actual name p registered
  obtain ⟨positive, interval⟩ := hulls (1,1) point
  have atMost : mass rows p yes / (mass rows p yes + mass rows p no) ≤ 1 := by simpa using interval.2
  have atLeast : 1 ≤ mass rows p yes / (mass rows p yes + mass rows p no) := by simpa using interval.1
  exact ⟨positive, le_antisymm atMost atLeast⟩

#print axioms geological_selection
#print axioms physical_order_rows
#print axioms physical_order_encloses
#print axioms physical_order_relation
end
end SciCert.UQ.StratigraphicOrderMeasure
