import SciCert.UQ.CalibratedJointReadingForecast
import SciCert.UQ.StratigraphicPredictivePosterior

/-! Replay a joint reading forecast from the original date and physical
documents. All component probabilities are functions of one shared history. -/
namespace SciCert.UQ.StratigraphicJointForecast

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.AffineMeasurementOriginals (Fields)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorReports (mass weightsOK weightsOK_lookup)
open StratigraphicPredictiveRegions (Point)
open CalibratedForecastInstruments (Instrument)
open StratigraphicPredictivePosterior (Registration instrumentRegistered)
open CalibratedPosteriorBounds (Contains)
open CalibratedPolygonPosterior (Integrated Sensor)
open CalibratedJointReadingForecast (InstrumentValid chance)

private def specification (request : Value) : Option (List (String × Value)) := do
  let .object q := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? q "format")
  let .object event ← field? q "joint_future_readings" | none
  let optional := ["include_prior_family"].filter fun field => (event.lookup field).isSome
  object? (["channels","noise_law"] ++ optional) (.object event)

private def familyFlag (event : List (String × Value)) : Option Bool :=
  match event.lookup "include_prior_family" with
  | none => some false
  | some (.bool enabled) => some enabled
  | _ => none

private def selections (request : Value) : Option (List (String × Value)) := do
  let event ← specification request
  let enabled ← familyFlag event
  guard (!enabled || (StratigraphicPriorSensitivity.read request).isSome)
  let .object q := request | none
  let noise ← field? event "noise_law"
  literal? "fresh-conditionally-independent-triangular-reading/v1" noise
  let .object rows ← field? event "channels" | none
  guard (2 ≤ rows.length ∧ rows.length ≤ 64 ∧ (rows.map Prod.fst).Nodup)
  let ordered := rows.mergeSort (fun a b => a.1 ≤ b.1)
  ordered.mapM fun (name,limits) => do
    let band ← object? ["unit","lower","upper"] limits
    let future := Value.object (("channel",.string name) :: ("noise_law",noise) :: band)
    let single := Value.object (("future_reading",future) :: q.filter (fun e => e.1 != "future_reading"))
    return (name,single)

private def attach (selected : List (String × Value)) (physics : Fields) (a : ArchiveIntegrals) :
    Option (List Registration) :=
  selected.mapM fun (_,req) => StratigraphicPredictivePosterior.registration req physics a

def registrations (request : Value) (physics : Fields) (s : Reconstruction) : Option (List (String × List Registration)) := do
  let selected ← selections request
  s.archives.mapM fun a => (attach selected physics a).map (fun r => (a.name,r))

structure Replay where
  archive : ArchiveIntegrals
  world : WorldIntegrals
  registered : List Registration
  regions : List AffineTriangleFan.Region
  fit : Integrated
  output : CalibratedPredictiveMeasure.Masses

def Replay.instruments (r : Replay) : List Instrument := r.registered.map Registration.instrument

def Replay.id (r : Replay) : WorldId := (r.archive.name,r.world.name)

def Replay.row (r : Replay) : WorldId × Integrated :=
  let old := r.fit.masses
  (r.id,{r.fit with masses := {old with event := r.output.event,complement := r.output.complement}})

private def worldReplay (a : ArchiveIntegrals) (registered : List Registration) (regions : List AffineTriangleFan.Region)
    (phase : Bool) (w : WorldIntegrals) : Option Replay := do
  let fit ← w.phase phase
  let output ← CalibratedJointReadingForecast.integrate a.inputs.prior regions w.registered
    (registered.map Registration.instrument)
  return ⟨a,w,registered,regions,fit,output⟩

private def archiveReplay (selected : List (String × Value)) (physics : Fields) (phase : Bool) (a : ArchiveIntegrals) :
    Option (List Replay) := do
  let registered ← attach selected physics a
  let regions ← a.inputs.domains phase
  a.worlds.mapM (worldReplay a registered regions phase)

def replay (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) : Option (List Replay) := do
  let selected ← selections request
  let groups ← s.archives.mapM (archiveReplay selected physics phase)
  return groups.flatten

structure Replay.Original (r : Replay) (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) : Prop where
  archive : r.archive ∈ s.archives
  world : r.world ∈ r.archive.worlds
  calibration : ∃ selected, selections request = some selected ∧ attach selected physics r.archive = some r.registered
  dated : r.archive.inputs.domains phase = some r.regions
  phaseFit : r.world.phase phase = some r.fit
  integrated : CalibratedJointReadingForecast.integrate r.archive.inputs.prior r.regions r.world.registered r.instruments =
    some r.output

theorem original {s request physics phase} {rows : List Replay} (opened : replay s request physics phase = some rows)
    {r : Replay} (used : r ∈ rows) : r.Original s request physics phase := by
  obtain ⟨selected,picked,later⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨groups,built,joined⟩ := Option.bind_eq_some_iff.mp later
  have roster : groups.flatten = rows := Option.some.inj joined
  rw [← roster] at used
  obtain ⟨group,entered,member⟩ := List.mem_flatten.mp used
  obtain ⟨a,archived,started⟩ := mapM_output _ s.archives built entered
  obtain ⟨q,calibrated,next⟩ := Option.bind_eq_some_iff.mp started
  obtain ⟨regions,dated,running⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨w,registered,computed⟩ := mapM_output _ a.worlds running member
  obtain ⟨fit,replayed,forecast⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨m,integrated,published⟩ := Option.bind_eq_some_iff.mp forecast
  have shape : (⟨a,w,q,regions,fit,m⟩ : Replay) = r := Option.some.inj published
  subst r
  exact ⟨archived,registered,⟨selected,picked,calibrated⟩,dated,replayed,integrated⟩

def checks (s : Reconstruction) (rows : List Replay) : Bool :=
  decide (rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup) &&
    (weightsOK s (rows.map Replay.row) && rows.all fun r =>
      (r.instruments.all fun q => decide (q.name ∈ s.withheld) && instrumentRegistered q r.world.registered) &&
      ((r.world.registered.all fun k => !k.fitted || decide (k.reading.1 < k.reading.2)) &&
        decide (r.output.evidence = r.fit.masses.evidence ∧ 0 ≤ r.output.evidence.1 ∧
          0 ≤ r.output.event.1 ∧ 0 ≤ r.output.complement.1)))

def probabilities (s : Reconstruction) (rows : List Replay) : List (String × Option AffinePolygonMoments.Band) :=
  s.priors.map fun (name,p) =>
    (name,(StratigraphicPriorSensitivity.vertexReport (rows.map Replay.row) p).probability)

def familyVertices (s : Reconstruction) (request : Value) : Option StratigraphicPriorSensitivity.Vertices := do
  let event ← specification request
  let enabled ← familyFlag event
  guard (enabled = true)
  let family ← StratigraphicPriorSensitivity.read request
  StratigraphicPriorSensitivity.vertices s family

def familyProbabilities (reports : StratigraphicPriorSensitivity.Reports) :
    List (String × Option AffinePolygonMoments.Band) :=
  (reports.map fun (name,r) => (name,r.probability)).mergeSort (fun a b => a.1 ≤ b.1)

noncomputable section

open MeasureTheory Set
open CalibratedPosteriorMeasure
open AffineRegionBounds (domain)
open StratigraphicMomentMeasure (WorldObservables observables)
open StratigraphicJointMeasure (SignalFamily)
open StratigraphicPriorSensitivity (WorldBounds denominator vertex_probability)
open StratigraphicPredictivePosterior (hull)

abbrev Model (s : Reconstruction) (r : Replay) :=
  WorldObservables r.world r.archive.inputs.fitted (observables s)

def fromFamily {s request physics phase r} (o : r.Original s request physics phase)
    (signals : SignalFamily s) : Model s r :=
  signals r.archive o.archive r.world o.world

def readingMass {s r} (m : Model s r) (inside : Bool) : ℝ :=
  let f := registeredLikelihood r.world.registered m.reading
  let p := chance r.instruments (fun n => m.observable (some n))
  ∫ x in datedSupport r.regions, (if inside then p x else 1 - p x) * f x
    ∂(uniformPrior r.archive.inputs.prior)

theorem world_bounds {s request physics phase r} (o : r.Original s request physics phase)
    (source : r.archive.SourceSound) (geometry : r.archive.geometry = true) (separation : r.archive.datesSeparated = true)
    (held : ∀ q ∈ r.instruments, q.name ∈ s.withheld ∧ InstrumentValid q)
    (widths : ∀ k ∈ r.world.registered, k.fitted = true → k.reading.1 < k.reading.2)
    (numeric : r.output.evidence = r.fit.masses.evidence ∧ 0 ≤ r.output.evidence.1 ∧
      0 ≤ r.output.event.1 ∧ 0 ≤ r.output.complement.1) (m : Model s r) :
    WorldBounds r.row (readingMass m true) (readingMass m false) := by
  let a := r.archive
  let f := registeredLikelihood r.world.registered m.reading
  let centers := fun n => m.observable (some n)
  let p := chance r.instruments centers
  let μ := (uniformPrior a.inputs.prior).restrict (datedSupport r.regions)
  have listed (q) (used : q ∈ r.instruments) : some q.name ∈ observables s := by simp [observables,(held q used).1]
  have valid (q) (used : q ∈ r.instruments) := (held q used).2
  have hm (q) (used : q ∈ r.instruments) := m.outputMeasurable _ (listed q used)
  obtain ⟨data,readEq,obsEq,_,_,_⟩ := m.phases a source (by simp [observables]) phase r.regions o.dated
  have computed := source.replayed r.world o.world phase r.regions r.fit o.dated o.phaseFit
  obtain ⟨prior,verified,order⟩ := a.phase_geometry source geometry separation r.world o.world phase
    r.regions r.fit o.dated o.phaseFit
  have cells (d) (used : d ∈ r.regions) : d.verified = true :=
    List.all_eq_true.mp verified d (CalibratedPolygonPosterior.integrate_records computed used)
  have disjoint := datedSeparation_sound r.regions a.inputs.dateCoordinate cells order
  have enclosed := CalibratedJointReadingForecast.integrate_sound a.inputs.prior prior
    (CalibratedPolygonPosterior.integrate_valid computed).1 r.regions cells (source.contained phase r.regions o.dated)
    disjoint r.world.registered r.instruments valid m.reading centers r.world.target widths
    (by simpa only [readEq] using data.adopted) (by simpa only [readEq] using data.measured) hm
    (fun d used q chosen => by simpa only [obsEq] using data.represented (some q.name) (listed q chosen) d used)
    o.integrated
  have partition : (∫ x, f x ∂μ) = readingMass m true + readingMass m false := by
    change (∫ x, f x ∂μ) = (∫ x, p x * f x ∂μ) + ∫ x, (1-p x)*f x ∂μ
    have pm : Measurable p := CalibratedJointReadingForecast.chance_measurable _ _ valid hm
    have unit (x) : 0 ≤ p x ∧ p x ≤ 1 := CalibratedJointReadingForecast.chance_unit _ _ valid x
    have product {g : Point → ℝ} (measurable : Measurable g) (between : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
        Integrable (fun x => g x * f x) μ := by
      apply enclosed.2.mono (measurable.aestronglyMeasurable.mul enclosed.2.aestronglyMeasurable)
      filter_upwards [] with x
      rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (g x),abs_of_nonneg (between x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (between x).2
    have yes := product pm unit
    have no := product (measurable_const.sub pm)
      (fun x => ⟨sub_nonneg.mpr (unit x).2,sub_le_self _ (unit x).1⟩)
    rw [← integral_add yes no]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  refine ⟨?_,⟨numeric.2.2.1,enclosed.1.2.1.1,enclosed.1.2.1.2⟩,
    ⟨numeric.2.2.2,enclosed.1.2.2.1,enclosed.1.2.2.2⟩⟩
  change CalibratedPosteriorBounds.MassBound r.fit.masses.evidence _
  rw [← numeric.1,← partition]
  exact ⟨numeric.2.1,enclosed.1.1.1,enclosed.1.1.2⟩

def Physical {s request physics phase} {rows : List Replay} (origins : ∀ r ∈ rows, r.Original s request physics phase)
    (signals : SignalFamily s) (event other : WorldId → ℝ) : Prop :=
  ∀ r (used : r ∈ rows), event r.id = readingMass (fromFamily (origins r used) signals) true ∧
    other r.id = readingMass (fromFamily (origins r used) signals) false

private theorem physical_bounds {s request physics phase} {rows : List Replay}
    (origins : ∀ r ∈ rows, r.Original s request physics phase)
    (checked : checks s rows = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    (signals : SignalFamily s) (event other : WorldId → ℝ) (represented : Physical origins signals event other) :
    ∀ r ∈ rows.map Replay.row, WorldBounds r (event r.1) (other r.1) := by
  have masses := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
  intro r used
  obtain ⟨entry,here,rfl⟩ := List.mem_map.mp used
  obtain ⟨instruments,next⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp masses entry here)
  obtain ⟨fitted,value⟩ := Bool.and_eq_true_iff.mp next
  have valid (q) (used : q ∈ entry.instruments) : q.name ∈ s.withheld ∧ InstrumentValid q := by
    obtain ⟨member,accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp instruments q used)
    obtain ⟨width,ordered,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).1
    exact ⟨of_decide_eq_true member,width,ordered⟩
  have widths (k) (used : k ∈ entry.world.registered) (enabled : k.fitted = true) :
      k.reading.1 < k.reading.2 := by
    have good := List.all_eq_true.mp fitted k used
    simpa [enabled] using good
  let o := origins entry here
  obtain ⟨a,b⟩ := represented entry here
  change WorldBounds entry.row (event entry.id) (other entry.id)
  rw [a,b]
  exact world_bounds o (source _ o.archive) (List.all_eq_true.mp geometry _ o.archive)
    (List.all_eq_true.mp separation _ o.archive) valid widths (of_decide_eq_true value) (fromFamily o signals)

def Sound (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool) (rows : List Replay) : Prop :=
  rows.map Replay.id = s.worldIds ∧
  ∃ origins : ∀ r ∈ rows, r.Original s request physics phase,
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ, Physical origins signals event other →
      ∀ name p, (name,p) ∈ s.priors →
        let full := denominator (rows.map Replay.row) p event other
        let value := mass (rows.map Replay.row) p event / full
        ∃ report, (name,report) ∈ probabilities s rows ∧
          (∀ b, report = some b → 0 < full ∧ Contains b value) ∧
          ∀ b, hull (probabilities s rows) = some b → 0 < full ∧ Contains b value

theorem sound {s request physics phase} {rows : List Replay} (opened : replay s request physics phase = some rows)
    (checked : checks s rows = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    Sound s request physics phase rows := by
  obtain ⟨identity,cap⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ids,_⟩ : rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup := of_decide_eq_true identity
  have weights := (Bool.and_eq_true_iff.mp cap).1
  let origins : ∀ r ∈ rows, r.Original s request physics phase := fun _ used => original opened used
  refine ⟨ids,origins,?_⟩
  intro signals event other represented name p selected
  let rs := rows.map Replay.row
  let v := (StratigraphicPriorSensitivity.vertexReport rs p).probability
  have member : (name,v) ∈ probabilities s rows := List.mem_map.mpr ⟨(name,p),selected,rfl⟩
  have signs (r) (used : r ∈ rs) := (weightsOK_lookup weights selected used).2
  have bounded := physical_bounds origins checked source geometry separation signals event other represented
  have close := (vertex_probability rs p event other signs bounded).2
  refine ⟨v,member,close,?_⟩
  intro band published
  unfold hull at published
  obtain ⟨bands,all,chosen⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨inner,used,shape⟩ := CalibratedPosteriorStudy.map_some_member Prod.snd (probabilities s rows) all member
  obtain ⟨positive,bounded⟩ := close inner shape
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains chosen used _ bounded⟩

def FamilySound (s : Reconstruction) (request : Value) (physics : Fields) (phase : Bool)
    (rows : List Replay) (vs : StratigraphicPriorSensitivity.Vertices) : Prop :=
  familyVertices s request = some vs ∧
  ∃ origins : ∀ r ∈ rows, r.Original s request physics phase,
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ, Physical origins signals event other →
      StratigraphicPriorSensitivity.FamilyEnclosures (rows.map Replay.row) vs event other

theorem family_sound {s request physics phase rows vs} (opened : replay s request physics phase = some rows)
    (registered : familyVertices s request = some vs) (checked : checks s rows = true)
    (weights : StratigraphicPriorSensitivity.checks (rows.map Replay.row) vs = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true) : FamilySound s request physics phase rows vs := by
  let origins : ∀ r ∈ rows, r.Original s request physics phase := fun _ used => original opened used
  refine ⟨registered,origins,?_⟩
  intro signals event other represented
  exact StratigraphicPriorSensitivity.enclose_family _ vs event other weights
    (physical_bounds origins checked source geometry separation signals event other represented)

#print axioms original
#print axioms world_bounds
#print axioms sound
#print axioms family_sound
end
end SciCert.UQ.StratigraphicJointForecast
