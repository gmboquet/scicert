import SciCert.UQ.CalibratedMomentMeasure
import SciCert.UQ.StratigraphicDateMeasure

/-! Signed target and withheld-reading means on the same original dated
supports and under the same fitted likelihood as the archive posterior. -/
namespace SciCert.UQ.StratigraphicMomentMeasure

open AffinePolygonMoments (Band)
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated Sensor FirstMoment integrate_valid integrate_records)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedPosteriorMeasure
open CalibratedMomentBounds (ValidMoment worldMoment blend blended mean_encloses)
open CalibratedMomentMeasure (ObservableRegistered RepresentsAE represents_integrable_ae verifyRegions verify_regions_sound_ae)
open StratigraphicDateMeasure (WorldReadings phase_evidence nonnegativeEvidence)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (Conditional forPrior scenarios)
open StratigraphicPosteriorReports (Rows mass weight weightsOK namedScenario_of_prior
  namedNormalizer_encloses namedNormalizer_positive)
open MeasureTheory Set

def observables (study : Reconstruction) : List (Option String) := none :: study.withheld.map some

private def registeredCheck (sensors : List Sensor) (key : Option String) : Bool :=
  match key with
  | none => true
  | some label => sensors.any (fun s => decide (s.name = label ∧ s.fitted = false))

private theorem registered_of_check (sensors : List Sensor) (key : Option String)
    (checked : registeredCheck sensors key = true) : ObservableRegistered sensors key := by
  cases key with
  | none => trivial
  | some label =>
    obtain ⟨s, used, yes⟩ := List.any_eq_true.mp checked
    exact ⟨s, used, of_decide_eq_true yes⟩

private def worldCheck (a : ArchiveIntegrals) (regions : List Region) (w : WorldIntegrals)
    (run : Integrated) (key : Option String) : Bool :=
  registeredCheck w.registered key &&
    match worldMoment key run.masses with
    | none => false
    | some value => verifyRegions a.inputs.prior regions w.registered w.target key value

def worldChecks (study : Reconstruction) (phase : Bool) : Bool :=
  study.archives.all fun a =>
    match a.inputs.domains phase with
    | none => false
    | some regions => a.worlds.all fun w =>
      match w.phase phase with
      | none => false
      | some run => (observables study).all (worldCheck a regions w run)

def reportedMean (key : Option String) (c : Conditional) : Option Band :=
  match key with
  | none => some c.targetMean
  | some k => c.predictions.lookup k

private def meanCheck (rows : Rows) (p : Prior) (z : Band) (c : Conditional) (key : Option String) : Bool :=
  match blend p key rows, reportedMean key c with
  | some moment, some band => decide (CalibratedPosteriorMixture.mean z moment = some band)
  | _, _ => false

def meansChecks (study : Reconstruction) (rows : Rows) : Bool :=
  nonnegativeEvidence rows && study.priors.all fun (_,p) =>
    match forPrior study rows p with
    | none => false
    | some r =>
      match r.conditional with
      | none => true
      | some c => (observables study).all (meanCheck rows p r.normalizer c)

theorem checked_registered {study : Reconstruction} {phase : Bool} (checks : worldChecks study phase = true)
    {a : ArchiveIntegrals} (ha : a ∈ study.archives) {w : WorldIntegrals} (hw : w ∈ a.worlds)
    {regions : List Region} (selected : a.inputs.domains phase = some regions)
    {run : Integrated} (replayed : w.phase phase = some run) {key : Option String}
    (observable : key ∈ observables study) : ObservableRegistered w.registered key := by
  unfold worldChecks at checks
  have archiveOK := List.all_eq_true.mp checks a ha
  simp only [selected] at archiveOK
  have worldOK := List.all_eq_true.mp archiveOK w hw
  simp only [replayed] at worldOK
  have momentOK := List.all_eq_true.mp worldOK key observable
  unfold worldCheck at momentOK
  exact registered_of_check _ _ (Bool.and_eq_true_iff.mp momentOK).1

noncomputable section

private abbrev Point := Fin 2 → ℝ

structure WorldObservables (w : WorldIntegrals) (regions : List Region) (keys : List (Option String))
    extends WorldReadings w regions where
  observable : Option String → Point → ℝ
  outputMeasurable : ∀ k ∈ keys, Measurable (observable k)
  targetBound : ∀ d ∈ regions, ∀ x ∈ domain d.rows,
    |observable none x - w.target.nominal.realValue x| ≤ (w.target.radius : ℝ)
  represented : ∀ k ∈ keys, ∀ d ∈ regions, RepresentsAE d w.registered w.target k (observable k)

def observableFromSignals (target : Point → ℝ) (reading : String → Point → ℝ) : Option String → Point → ℝ
  | none => target
  | some name => reading name

private theorem jointly_realized {sensors : List Sensor} {reading : String → Point → ℝ} {d : Region}
    (each : ∀ s ∈ sensors, ∀ᵐ x ∂(volume.restrict (domain d.rows)), s.Realizes x (reading s.name x)) :
    ∀ᵐ x ∂(volume.restrict (domain d.rows)), ∀ s ∈ sensors, s.Realizes x (reading s.name x) := by
  classical
  have finite : {s | s ∈ sensors}.Countable := by
    simpa only [List.coe_toFinset] using sensors.toFinset.finite_toSet.countable
  exact (ae_ball_iff finite).2 each

def WorldObservables.ofSignals {w : WorldIntegrals} {regions : List Region} {keys : List (Option String)}
    (target : Point → ℝ) (reading : String → Point → ℝ)
    (targetMeasurable : Measurable target) (readingMeasurable : ∀ name, Measurable (reading name))
    (targetBound : ∀ d ∈ regions, ∀ x ∈ domain d.rows, |target x - w.target.nominal.realValue x| ≤ (w.target.radius : ℝ))
    (sensorBound : ∀ d ∈ regions, ∀ s ∈ w.registered,
      ∀ᵐ x ∂(volume.restrict (domain d.rows)), s.Realizes x (reading s.name x)) :
    WorldObservables w regions keys where
  toWorldReadings := {
    reading := reading
    adopted := fun d used => by
      unfold CalibratedPosteriorMeasure.FittedReadings
      have all := jointly_realized (sensorBound d used)
      exact all.mono (fun x hx s enrolled _ => hx s enrolled)
    measured := fun _ _ s _ _ => (readingMeasurable s.name).aemeasurable }
  observable := observableFromSignals target reading
  outputMeasurable := fun key _ => by
    cases key with
    | none => exact targetMeasurable
    | some name => exact readingMeasurable name
  targetBound := targetBound
  represented := fun key _ d used => by
    cases key with
    | none =>
      exact (ae_restrict_mem (domain_closed d.rows).measurableSet).mono (fun x inside => targetBound d used x inside)
    | some name =>
      have all := jointly_realized (sensorBound d used)
      refine all.mono ?_
      intro x hx s registered same _
      simpa only [observableFromSignals,same] using hx s registered

def WorldObservables.restrict {w fitted keys} (data : WorldObservables w fitted keys) (regions : List Region)
    (inside : ∀ d ∈ regions, ∃ f ∈ fitted, domain d.rows ⊆ domain f.rows) :
    WorldObservables w regions keys where
  toWorldReadings := data.toWorldReadings.restrict regions inside
  observable := data.observable
  outputMeasurable := data.outputMeasurable
  targetBound := fun d used x hx => by
    obtain ⟨f, hf, included⟩ := inside d used
    exact data.targetBound f hf x (included hx)
  represented := fun key listed d used => by
    obtain ⟨f, hf, included⟩ := inside d used
    exact ae_restrict_of_ae_restrict_of_subset included (data.represented key listed f hf)

def WorldObservables.targetRealization (a : ArchiveIntegrals) {w regions keys}
    (data : WorldObservables w regions keys) (selected : none ∈ keys) :
    StratigraphicPosteriorMeasure.WorldRealization a w regions where
  reading := data.reading
  target := data.observable none
  measurable := by
    change MeasurableSet ((data.observable none) ⁻¹' Set.Icc (a.inputs.event.1 : ℝ) (a.inputs.event.2 : ℝ))
    exact (data.outputMeasurable none selected) measurableSet_Icc
  adopted := data.adopted
  measured := data.measured
  within := data.targetBound

/-- All admitted phases use the fitted model's same signal functions. -/
def WorldObservables.Phases (a : ArchiveIntegrals) {w keys}
    (fitted : WorldObservables w a.inputs.fitted keys) : Prop :=
  ∀ phase regions, a.inputs.domains phase = some regions →
    ∃ data : WorldObservables w regions keys,
      data.reading = fitted.reading ∧ data.observable = fitted.observable ∧
        ∃ target : StratigraphicPosteriorMeasure.WorldRealization a w regions,
          target.reading = fitted.reading ∧ target.target = fitted.observable none

theorem WorldObservables.phases (a : ArchiveIntegrals) {w keys}
    (fitted : WorldObservables w a.inputs.fitted keys) (source : a.SourceSound) (listed : none ∈ keys) :
    fitted.Phases a := by
  intro phase regions selected
  cases phase with
  | false =>
    have same : a.inputs.fitted = regions := Option.some.inj selected
    subst regions
    exact ⟨fitted,rfl,rfl,fitted.targetRealization a listed,rfl,rfl⟩
  | true =>
    let data := fitted.restrict regions (source.followupCells regions selected)
    exact ⟨data,rfl,rfl,data.targetRealization a listed,rfl,rfl⟩

def WorldObservables.moment {w regions keys} (data : WorldObservables w regions keys)
    (prior : Region) (key : Option String) : ℝ :=
  ∫ x in datedSupport regions, data.observable key x * registeredLikelihood w.registered data.reading x
    ∂(uniformPrior prior)

/-- The target and every withheld prediction are integrated under one fitted
likelihood per world. The prior weights act on those same world identities. -/
def PhysicalMoments (study : Reconstruction) (phase : Bool) (e : WorldId → ℝ)
    (v : Option String → WorldId → ℝ) : Prop :=
  ∀ a ∈ study.archives, ∀ w ∈ a.worlds, ∃ regions, a.inputs.domains phase = some regions ∧
    ∃ data : WorldObservables w regions (observables study),
      e (a.name,w.name) = data.toWorldReadings.evidence a.inputs.prior ∧
      ∀ k ∈ observables study, v k (a.name,w.name) = data.moment a.inputs.prior k

theorem physical_moment_rows (study : Reconstruction) (phase : Bool)
    (worlds : worldChecks study phase = true)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true) (rows : Rows) (opened : study.phaseIntegrals phase = some rows)
    (lowers : nonnegativeEvidence rows = true)
    (e : WorldId → ℝ) (v : Option String → WorldId → ℝ) (actual : PhysicalMoments study phase e v)
    (key : Option String) (selected : key ∈ observables study) :
    ∀ row ∈ rows, MassBound row.2.masses.evidence (e row.1) ∧
      ∀ m, worldMoment key row.2.masses = some m → ValidMoment m (e row.1) (v key row.1) := by
  intro row used
  obtain ⟨a, ha, w, hw, identity, reported⟩ := study.phaseIntegrals_source phase opened used
  obtain ⟨regions, dated, data, eValue, vValue⟩ := actual a ha w hw
  have original := source a ha
  have checked := List.all_eq_true.mp geometry a ha
  have separated := List.all_eq_true.mp separation a ha
  have accepted := original.replayed w hw phase regions row.2 dated reported
  have evidence := phase_evidence a original checked separated w hw phase regions row.2 dated reported data.toWorldReadings
  have sign : 0 ≤ row.2.masses.evidence.1 := of_decide_eq_true (List.all_eq_true.mp lowers row used)
  obtain ⟨_, trace, ordered⟩ := a.phase_geometry original checked separated w hw phase regions row.2 dated reported
  have verified (d : Region) (hd : d ∈ regions) : d.verified = true :=
    List.all_eq_true.mp trace d (integrate_records accepted hd)
  have disjoint := datedSeparation_sound regions a.inputs.dateCoordinate verified ordered
  rw [identity, eValue, vValue key selected]
  refine ⟨⟨sign,evidence.1,evidence.2⟩,?_⟩
  intro m computed
  unfold worldChecks at worlds
  have archiveOK := List.all_eq_true.mp worlds a ha
  simp only [dated] at archiveOK
  have found := List.all_eq_true.mp archiveOK w hw
  simp only [reported] at found
  have momentOK := List.all_eq_true.mp found key selected
  simp only [worldCheck, computed, Bool.and_eq_true] at momentOK
  have available := registered_of_check w.registered key momentOK.1
  let likelihood := registeredLikelihood w.registered data.reading
  have integrable (d : Region) (hd : d ∈ regions) : IntegrableOn (fun x => data.observable key x * likelihood x)
      (domain d.rows) :=
    represents_integrable_ae d (verified d hd) w.registered w.target key available _ _
      (data.outputMeasurable key selected) (data.represented key selected d hd)
      (registeredLikelihood_integrable d (verified d hd) _ _ (data.measured d hd))
  exact verify_regions_sound_ae a.inputs.prior regions w.registered w.target key m momentOK.2
    (original.contained phase regions dated) disjoint data.reading (data.observable key)
    (integrate_valid accepted).2.1 data.adopted data.measured (data.represented key selected) integrable

def PhysicalMeansEnclose (study : Reconstruction) (phase : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals phase = some rows → scenarios study phase = some reports →
    ∀ name p, (name,p) ∈ study.priors →
      ∀ e v, PhysicalMoments study phase e v →
        ∃ r, (name,r) ∈ reports ∧ MassBound r.normalizer (mass rows p e) ∧
          ∀ c, r.conditional = some c → 0 < mass rows p e ∧
            ∀ key ∈ observables study, ∀ band, reportedMean key c = some band →
              Contains band (mass rows p (v key) / mass rows p e)

theorem physical_means_enclose (study : Reconstruction) (phase : Bool)
    (worlds : worldChecks study phase = true)
    (means : (study.phaseIntegrals phase).map (meansChecks study) = some true)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true)
    (weights : (study.phaseIntegrals phase).map (weightsOK study) = some true) :
    PhysicalMeansEnclose study phase := by
  intro rows reports opened published name p registered e v actual
  have checked : weightsOK study rows = true := by simpa [opened] using weights
  have ready : meansChecks study rows = true := by simpa [opened] using means
  unfold meansChecks at ready
  have inputs := Bool.and_eq_true_iff.mp ready
  have rowsSound := physical_moment_rows study phase worlds source geometry separation rows opened inputs.1 e v actual
  obtain ⟨r, present, run⟩ := namedScenario_of_prior study phase rows reports opened published name p registered
  have computed : forPrior study rows p = some r := run
  have evidence := namedNormalizer_encloses checked registered computed e (fun row used =>
    (rowsSound none (by simp [observables]) row used).1)
  refine ⟨r,present,evidence,?_⟩
  intro c conditioned
  have positive := namedNormalizer_positive checked registered computed conditioned
  refine ⟨evidence.positive_of_lower positive,?_⟩
  intro key selected band output
  have allMeans := List.all_eq_true.mp inputs.2 (name,p) registered
  simp only [computed,conditioned] at allMeans
  have verified := List.all_eq_true.mp allMeans key selected
  cases mixed : blend p key rows with
  | none => simp [meanCheck, mixed, output] at verified
  | some m =>
    have result : CalibratedPosteriorMixture.mean r.normalizer m = some band :=
      of_decide_eq_true (by simpa only [meanCheck, mixed, output] using verified)
    have moments := (blended rows (fun row => e row.1) (fun row => v key row.1) mixed (by
      intro row used
      obtain ⟨bound, valid⟩ := rowsSound key selected row used
      exact ⟨(show (0 : ℝ) ≤ (row.2.masses.evidence.1 : ℝ) by exact_mod_cast bound.nonnegative).trans bound.lower,
        valid⟩)).2
    exact mean_encloses moments evidence positive result

#print axioms physical_moment_rows
#print axioms physical_means_enclose
end
end SciCert.UQ.StratigraphicMomentMeasure
