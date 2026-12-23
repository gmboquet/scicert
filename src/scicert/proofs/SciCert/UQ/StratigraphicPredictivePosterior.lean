import SciCert.UQ.CoupledPosteriorPredictive
import SciCert.UQ.StratigraphicPredictiveRegions
import SciCert.UQ.StratigraphicPriorSensitivity
import SciCert.UQ.StratigraphicJointMeasure

/-! A dated posterior forecast uses the registered calibration chart and an
independent fresh instrument error. Each archive keeps its own calibrated
physical center, while the fitted likelihood omits the withheld channel. -/
namespace SciCert.UQ.StratigraphicPredictivePosterior

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.AffineMeasurementOriginals (Fields)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorReports (Rows mass weightsOK weightsOK_lookup)
open StratigraphicPredictiveRegions (Point chance)
open CalibratedForecastInstruments (Instrument)
open CalibratedPosteriorBounds (Contains)
open CalibratedPolygonPosterior (Integrated Sensor)

structure Registration where
  instrument : Instrument
  source : String
  calibration : String
  deriving DecidableEq

/-- Resolve the withheld measurement and the chosen output chart from the
original model roster and the independently adopted request. -/
def registration (request : Value) (physics : Fields) (a : ArchiveIntegrals) : Option Registration := do
  let .object q := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? q "format")
  let .string modelsPin ← field? q "models" | none
  let models ← object? ["format","models"] (← physics.lookup modelsPin)
  literal? "scicert-stratigraphic-history-models/1" (← field? models "format")
  let .object roster ← field? models "models" | none
  let .string wrapperPin ← field? roster a.name | none
  let wrapper ← physics.lookup wrapperPin
  let fields ← object? ["format","physical_model","calibrations"] wrapper
  let .string modelPin ← field? fields "physical_model" | none
  let model ← physics.lookup modelPin
  let future ← field? q "future_reading"
  let withheld ← field? q "withheld_channels"
  let futureRequest := Value.object [("format",.string "scicert-coupled-history-posterior-request/4"),
    ("future_reading",future),("withheld_channels",withheld)]
  let spec ← CoupledPosteriorPredictive.registration futureRequest wrapper model true
  let w ← a.worlds.head?
  let sensor ← w.registered.find? (fun s => !s.fitted && s.name == spec.channel)
  return ⟨⟨spec.channel,sensor.instrumentWidth,spec.interval⟩,spec.source,spec.calibration⟩

def registrations (request : Value) (physics : Fields) (study : Reconstruction) :
    Option (List (String × Registration)) :=
  study.archives.mapM fun a => (registration request physics a).map (fun r => (a.name,r))

def instrumentRegistered (q : Instrument) (registered : List Sensor) : Bool :=
  decide (0 < q.width ∧ q.interval.1 ≤ q.interval.2 ∧
    ((registered.filter fun s => s.name == q.name).map fun s => (s.fitted,s.instrumentWidth)) =
      [(false,q.width)]) &&
    registered.all (fun s => !s.fitted || decide (s.reading.1 < s.reading.2))

structure Replay where
  archive : ArchiveIntegrals
  world : WorldIntegrals
  reg : Registration
  regions : List AffineTriangleFan.Region
  fit : Integrated
  output : CalibratedPredictiveMeasure.Masses

def Replay.row (r : Replay) : WorldId × Integrated :=
  let old := r.fit.masses
  ((r.archive.name,r.world.name),{r.fit with masses :=
    {old with event := r.output.event, complement := r.output.complement}})

def Replay.id (r : Replay) : WorldId := r.row.1

private def worldReplay (a : ArchiveIntegrals) (reg : Registration) (regions : List AffineTriangleFan.Region)
    (phase : Bool) (w : WorldIntegrals) : Option Replay := do
  let fit ← w.phase phase
  let output ← StratigraphicPredictiveRegions.integrate a.inputs.prior regions w.registered reg.instrument
  return ⟨a,w,reg,regions,fit,output⟩

private def archiveReplay (request : Value) (physics : Fields) (phase : Bool) (a : ArchiveIntegrals) : Option (List Replay) := do
  let q ← registration request physics a
  let regions ← a.inputs.domains phase
  a.worlds.mapM (worldReplay a q regions phase)

def replays (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) : Option (List Replay) := do
  let groups ← s.archives.mapM (archiveReplay request physics phase)
  return groups.flatten

structure Replay.Original (r : Replay) (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) : Prop where
  archive : r.archive ∈ s.archives
  world : r.world ∈ r.archive.worlds
  registration : registration request physics r.archive = some r.reg
  regions : r.archive.inputs.domains phase = some r.regions
  fit : r.world.phase phase = some r.fit
  forecast : StratigraphicPredictiveRegions.integrate r.archive.inputs.prior r.regions r.world.registered
    r.reg.instrument = some r.output

theorem original {s request physics phase rows} (opened : replays s request physics phase = some rows)
    {r : Replay} (used : r ∈ rows) : r.Original s request physics phase := by
  obtain ⟨groups,built,joined⟩ := Option.bind_eq_some_iff.mp opened
  have same : groups.flatten = rows := Option.some.inj joined
  rw [← same] at used
  obtain ⟨group,entered,member⟩ := List.mem_flatten.mp used
  obtain ⟨a,archived,started⟩ := mapM_output _ s.archives built entered
  obtain ⟨q,pinned,next⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨regions,selected,running⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨w,registered,reported⟩ := mapM_output _ a.worlds running member
  obtain ⟨fit,replayed,forecast⟩ := Option.bind_eq_some_iff.mp reported
  obtain ⟨m,computed,published⟩ := Option.bind_eq_some_iff.mp forecast
  have shape : (⟨a,w,q,regions,fit,m⟩ : Replay) = r := Option.some.inj published
  subst r
  exact ⟨archived,registered,pinned,selected,replayed,computed⟩

def checks (s : Reconstruction) (rows : List Replay) : Bool :=
  decide (rows.map Replay.id = s.worldIds ∧ (s.worldIds).Nodup) &&
    (weightsOK s (rows.map Replay.row) && rows.all fun r =>
      decide (r.reg.instrument.name ∈ s.withheld) &&
        (instrumentRegistered r.reg.instrument r.world.registered &&
          decide (r.output.evidence = r.fit.masses.evidence ∧ 0 ≤ r.output.evidence.1 ∧
            0 ≤ r.output.event.1 ∧ 0 ≤ r.output.complement.1)))

def probabilities (s : Reconstruction) (rows : List Replay) : List (String × Option AffinePolygonMoments.Band) :=
  s.priors.map fun (name,p) =>
    (name,(StratigraphicPriorSensitivity.vertexReport (rows.map Replay.row) p).probability)

def hull (reports : List (String × Option AffinePolygonMoments.Band)) : Option AffinePolygonMoments.Band :=
  (reports.mapM Prod.snd).bind CalibratedPosteriorStudy.hull?

def resultKind (reports : List (String × Option AffinePolygonMoments.Band)) : String :=
  match reports.mapM Prod.snd with
  | some (b :: rest) =>
    if (b :: rest).all (fun p => p.1 == p.2) then "exact-posterior-quantities" else "outer-enclosure"
  | _ => "unresolved"

noncomputable section

open MeasureTheory Set
open CalibratedPosteriorMeasure
open AffineRegionBounds (domain)
open StratigraphicMomentMeasure (WorldObservables observables)
open StratigraphicJointMeasure (SignalFamily)
open StratigraphicPriorSensitivity (WorldBounds denominator vertex_probability)

abbrev Reading (r : Replay) :=
  WorldObservables r.world r.archive.inputs.fitted [none,some r.reg.instrument.name]

def readingFromFamily {r : Replay} {s request physics phase} (original : r.Original s request physics phase)
    (held : r.reg.instrument.name ∈ s.withheld) (signals : SignalFamily s) : Reading r := by
  let fit := signals r.archive original.archive r.world original.world
  have listed (key : Option String) (mem : key ∈ [none,some r.reg.instrument.name]) : key ∈ observables s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · simp [observables]
    · simp [observables,held]
  exact {
    toWorldReadings := fit.toWorldReadings
    observable := fit.observable
    outputMeasurable := fun key h => fit.outputMeasurable key (listed key h)
    targetBound := fit.targetBound
    represented := fun key h => fit.represented key (listed key h) }

def lawInputs (r : Replay) (m : Reading r) :=
  ((uniformPrior r.archive.inputs.prior).restrict (datedSupport r.regions),
   registeredLikelihood r.world.registered m.reading,m.observable (some r.reg.instrument.name))

def readingMass (r : Replay) (m : Reading r) (inside : Bool) : ℝ :=
  let (μ,f,center) := lawInputs r m
  ∫ x, (if inside then chance r.reg.instrument center x else 1 - chance r.reg.instrument center x) * f x ∂μ

def independentEvent (r : Replay) (m : Reading r) : ENNReal :=
  let (μ,f,center) := lawInputs r m
  let q := r.reg.instrument
  ((μ.withDensity (fun x => ENNReal.ofReal (f x))).prod (TriangularReadingPrediction.noise q.width))
    {p | (q.interval.1 : ℝ) ≤ center p.1 + p.2 ∧ center p.1 + p.2 ≤ (q.interval.2 : ℝ)}

theorem world_bounds {r : Replay} {s request physics phase} (original : r.Original s request physics phase)
    (source : r.archive.SourceSound) (geometry : r.archive.geometry = true) (separation : r.archive.datesSeparated = true)
    (registered : instrumentRegistered r.reg.instrument r.world.registered = true)
    (numeric : r.output.evidence = r.fit.masses.evidence ∧ 0 ≤ r.output.evidence.1 ∧
      0 ≤ r.output.event.1 ∧ 0 ≤ r.output.complement.1) (m : Reading r) :
    WorldBounds r.row (readingMass r m true) (readingMass r m false) ∧
      independentEvent r m = ENNReal.ofReal (readingMass r m true) := by
  let q := r.reg.instrument
  let w := r.world
  let a := r.archive
  let μ := (uniformPrior a.inputs.prior).restrict (datedSupport r.regions)
  let f := registeredLikelihood w.registered m.reading
  let center := m.observable (some q.name)
  have gate := Bool.and_eq_true_iff.mp registered
  obtain ⟨width,ordered,_⟩ := of_decide_eq_true gate.1
  have used : some q.name ∈ [none,some r.reg.instrument.name] := by simp [q]
  obtain ⟨adopted,readEq,obsEq,_,_,_⟩ :=
    m.phases a source (by simp) phase r.regions original.regions
  have computed := source.replayed w original.world phase r.regions r.fit original.regions original.fit
  obtain ⟨prior,verified,order⟩ := a.phase_geometry source geometry separation w original.world phase
    r.regions r.fit original.regions original.fit
  have cells (d) (used : d ∈ r.regions) : d.verified = true :=
    List.all_eq_true.mp verified d (CalibratedPolygonPosterior.integrate_records computed used)
  have disjoint := datedSeparation_sound r.regions a.inputs.dateCoordinate cells order
  have widthOK (sensor : Sensor) (member : sensor ∈ w.registered) (fit : sensor.fitted = true) :
      sensor.reading.1 < sensor.reading.2 := by
    have found := List.all_eq_true.mp gate.2 sensor member
    simpa [fit] using found
  have hm : Measurable center := m.outputMeasurable _ used
  have model := StratigraphicPredictiveRegions.integrate_sound a.inputs.prior prior
    (CalibratedPolygonPosterior.integrate_valid computed).1 r.regions cells
    (source.contained phase r.regions original.regions) disjoint w.registered q width ordered
    m.reading center w.target widthOK
    (by simpa only [readEq] using adopted.adopted) (by simpa only [readEq] using adopted.measured)
    hm (fun d hd => by simpa only [obsEq] using adopted.represented (some q.name) used d hd) original.forecast
  have partition : (∫ x, f x ∂μ) = readingMass r m true + readingMass r m false := by
    change (∫ x, f x ∂μ) = (∫ x, chance q center x * f x ∂μ) + ∫ x, (1 - chance q center x) * f x ∂μ
    have low : (0 : ℝ) < q.width := by exact_mod_cast width
    have bounds : (q.interval.1 : ℝ) ≤ q.interval.2 := by exact_mod_cast ordered
    have pMeasurable : Measurable (chance q center) :=
      (TriangularReadingPrediction.probability_continuous low _ _).measurable.comp hm
    have unit (x) : 0 ≤ chance q center x ∧ chance q center x ≤ 1 :=
      TriangularReadingPrediction.probability_mem_unit low bounds _
    have product {g : Point → ℝ} (measurable : Measurable g) (between : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
        Integrable (fun x => g x * f x) μ := by
      apply model.2.mono (measurable.aestronglyMeasurable.mul model.2.aestronglyMeasurable)
      filter_upwards [] with x
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g x),abs_of_nonneg (between x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (between x).2
    have yes := product pMeasurable unit
    have no := product (measurable_const.sub pMeasurable)
      (fun x => ⟨sub_nonneg.mpr (unit x).2,sub_le_self _ (unit x).1⟩)
    rw [← integral_add yes no]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  refine ⟨⟨?_,⟨numeric.2.2.1,model.1.2.1.1,model.1.2.1.2⟩,
    ⟨numeric.2.2.2,model.1.2.2.1,model.1.2.2.2⟩⟩,?_⟩
  · change CalibratedPosteriorBounds.MassBound r.fit.masses.evidence _
    rw [← numeric.1,← partition]
    exact ⟨numeric.2.1,model.1.1.1,model.1.1.2⟩
  · exact TriangularReadingPrediction.weighted_independent_reading_event μ f center model.2
      (Filter.Eventually.of_forall (registeredLikelihood_nonnegative _ _)) hm
      (by exact_mod_cast width) (by exact_mod_cast ordered)

def Physical (rows : List Replay) (event other : WorldId → ℝ) : Prop :=
  ∀ r ∈ rows, ∃ m : Reading r, event r.id = readingMass r m true ∧ other r.id = readingMass r m false

def Sound (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) (rows : List Replay) : Prop :=
  rows.map Replay.id = s.worldIds ∧
  (∀ r ∈ rows, ∃ original : r.Original s request physics phase,
    (∀ signals : SignalFamily s, ∃ m : Reading r,
      m.reading = (signals r.archive original.archive r.world original.world).reading ∧
      m.observable = (signals r.archive original.archive r.world original.world).observable) ∧
    ∀ m : Reading r, WorldBounds r.row (readingMass r m true) (readingMass r m false) ∧
      independentEvent r m = ENNReal.ofReal (readingMass r m true)) ∧
  ∀ event other, Physical rows event other → ∀ name p, (name,p) ∈ s.priors →
    let forecasts := probabilities s rows
    let full := denominator (rows.map Replay.row) p event other
    let value := mass (rows.map Replay.row) p event / full
    ∃ bound, (name,bound) ∈ forecasts ∧
      (∀ b, bound = some b → 0 < full ∧ Contains b value) ∧
      ∀ b, hull forecasts = some b → 0 < full ∧ Contains b value

theorem sound {s request physics phase rows} (opened : replays s request physics phase = some rows)
    (checked : checks s rows = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    Sound s request physics phase rows := by
  have roster := Bool.and_eq_true_iff.mp checked
  have decoded : rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup := of_decide_eq_true roster.1
  obtain ⟨weights,masses⟩ := Bool.and_eq_true_iff.mp roster.2
  have each (r : Replay) (used : r ∈ rows) := original opened used
  have bounds (r : Replay) (used : r ∈ rows) (m : Reading r) := by
    obtain ⟨instrument,arithmetic⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp masses r used)).2
    have o := each r used
    exact world_bounds o (source r.archive o.archive) (List.all_eq_true.mp geometry r.archive o.archive)
      (List.all_eq_true.mp separation r.archive o.archive) instrument (of_decide_eq_true arithmetic) m
  refine ⟨decoded.1,?_,?_⟩
  · intro r used
    have held : r.reg.instrument.name ∈ s.withheld :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp masses r used)).1
    exact ⟨each r used,fun signals => ⟨readingFromFamily (each r used) held signals,rfl,rfl⟩,bounds r used⟩
  intro event other represented name p selected
  let rs := rows.map Replay.row
  let v := (StratigraphicPriorSensitivity.vertexReport rs p).probability
  have member : (name,v) ∈ probabilities s rows := List.mem_map.mpr ⟨(name,p),selected,rfl⟩
  have signs (r) (used : r ∈ rs) := (weightsOK_lookup weights selected used).2
  have bounded (r) (used : r ∈ rs) : WorldBounds r (event r.1) (other r.1) := by
    obtain ⟨entry,member,rfl⟩ := List.mem_map.mp used
    obtain ⟨m,hit,outside⟩ := represented entry member
    change WorldBounds entry.row (event entry.id) (other entry.id)
    rw [hit,outside]
    exact (bounds entry member m).1
  have intervals := (vertex_probability rs p event other signs bounded).2
  refine ⟨v,member,intervals,?_⟩
  intro band published
  unfold hull at published
  obtain ⟨bands,all,chosen⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨inner,used,same⟩ := CalibratedPosteriorStudy.map_some_member Prod.snd (probabilities s rows) all member
  obtain ⟨positive,close⟩ := intervals inner same
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains chosen used _ close⟩

#print axioms original
#print axioms world_bounds
#print axioms sound
end
end SciCert.UQ.StratigraphicPredictivePosterior
