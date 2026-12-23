import SciCert.UQ.StratigraphicReadingScore
import SciCert.UQ.StratigraphicCalendarModes
import SciCert.UQ.StratigraphicPriorModeSensitivity

/-! Condition the selected chronological phase on the joint density of the
released readings. All original instruments use the same calibrated physical
state and the same adopted dated support. -/
namespace SciCert.UQ.StratigraphicReadingUpdate

open StratigraphicReadingScore (Readings)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorReports (mass weightsOK weightsOK_lookup)
open CalibratedPolygonPosterior (Integrated Sensor readingCenter readingWidth)
open StratigraphicPriorSensitivity (WorldBounds denominator vertex_probability)
open AffinePolygonMoments (Band)

abbrev Sample := Sensor × ℚ

def recenter (center : ℚ) (s : Sensor) : Sensor :=
  let w := readingWidth s.reading
  {s with reading := (center-w,center+w), fitted := true}

def roster (w : WorldIntegrals) (samples : List Sample) : List Sensor :=
  samples.map (fun p => recenter p.2 p.1) ++ w.registered.filter Sensor.fitted

def recoverSamples (q : Readings) (w : WorldIntegrals) : Option (List Sample) :=
  q.mapM fun (name,y) => (w.registered.find? (fun s => !s.fitted && s.name == name)).map (fun s => (s,y))

structure Replay where
  archive : ArchiveIntegrals
  world : WorldIntegrals
  regions : List AffineTriangleFan.Region
  base : Integrated
  samples : List Sample
  output : Integrated

def Replay.id (r : Replay) : WorldId := (r.archive.name,r.world.name)
def Replay.row (r : Replay) : WorldId × Integrated := (r.id,r.output)
def Replay.names (r : Replay) : List String := r.samples.map (fun p => p.1.name)

private def worldReplay (q : Readings) (phase : Bool) (a : ArchiveIntegrals) (w : WorldIntegrals) :
    Option Replay := do
  let regions ← a.inputs.domains phase
  let base ← w.phase phase
  let samples ← recoverSamples q w
  let output ← CalibratedPolygonPosterior.integrate regions (a.inputs.prior.integral []) w.target
    a.inputs.event (roster w samples) none
  return ⟨a,w,regions,base,samples,output⟩

def replay (s : Reconstruction) (q : Readings) (phase : Bool) : Option (List Replay) := do
  let groups ← s.archives.mapM (fun a => a.worlds.mapM (worldReplay q phase a))
  return groups.flatten

structure Replay.Original (r : Replay) (s : Reconstruction) (q : Readings) (phase : Bool) : Prop where
  archive : r.archive ∈ s.archives
  world : r.world ∈ r.archive.worlds
  dated : r.archive.inputs.domains phase = some r.regions
  priorFit : r.world.phase phase = some r.base
  acquired : recoverSamples q r.world = some r.samples
  integrated : CalibratedPolygonPosterior.integrate r.regions (r.archive.inputs.prior.integral [])
    r.world.target r.archive.inputs.event (roster r.world r.samples) none = some r.output

theorem original {s q phase rows} (opened : replay s q phase = some rows) {r : Replay} (used : r ∈ rows) :
    r.Original s q phase := by
  obtain ⟨groups,built,published⟩ := Option.bind_eq_some_iff.mp opened
  have eq : groups.flatten = rows := Option.some.inj published
  rw [← eq] at used
  obtain ⟨group,inGroups,member⟩ := List.mem_flatten.mp used
  obtain ⟨a,archived,registered⟩ := mapM_output _ s.archives built inGroups
  obtain ⟨w,world,computed⟩ := mapM_output _ a.worlds registered member
  obtain ⟨regions,dated,next⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨base,fit,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨samples,acquired,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨output,integrated,shape⟩ := Option.bind_eq_some_iff.mp next
  have eq : (⟨a,w,regions,base,samples,output⟩ : Replay) = r := Option.some.inj shape
  subst r
  exact ⟨archived,world,dated,fit,acquired,integrated⟩

def sampleCheck (r : Replay) (p : Sample) : Bool :=
  decide (p.1 ∈ r.world.registered ∧ p.1.fitted = false)

def oldDistinct (r : Replay) : Bool :=
  r.world.registered.all (fun k => !k.fitted || decide (k.name ∉ r.names))

def checks (s : Reconstruction) (q : Readings) (rows : List Replay) : Bool :=
  decide (q ≠ [] ∧ (q.map Prod.fst).Nodup ∧ rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup) &&
    (q.all (fun p => decide (p.1 ∈ s.withheld)) &&
      (weightsOK s (rows.map Replay.row) &&
        (StratigraphicPriorSensitivity.nonnegative (rows.map Replay.row) && rows.all fun r =>
          decide (r.samples.map (fun p => (p.1.name,p.2)) = q) &&
            (r.samples.all (sampleCheck r) && (r.output.geometry && oldDistinct r)))))

def report (s : Reconstruction) (rows : List Replay) : StratigraphicPriorSensitivity.Reports :=
  StratigraphicPriorSensitivity.reports (rows.map Replay.row) s.priors

def worldMasses (rows : List Replay) : List (WorldId × (Band × Band × Band)) :=
  rows.map fun r => (r.id,r.output.masses.evidence,r.output.masses.event,r.output.masses.complement)

def rowsOf (rows : List Replay) : StratigraphicPosteriorReports.Rows := rows.map Replay.row

def updatedEvidence : StratigraphicCalendarModes.RowMass := fun r => r.2.masses.evidence

def modeViews (s : Reconstruction) (rows : List Replay) : StratigraphicCalendarModes.Views :=
  StratigraphicCalendarModes.onRows updatedEvidence s (rowsOf rows)

def modeChecks (s : Reconstruction) (rows : List Replay) : Bool :=
  StratigraphicCalendarModes.checks s (rowsOf rows)

def familyReplay (s : Reconstruction) (release : Readings) (phase : Bool)
    (q : StratigraphicPriorSensitivity.Registration) :
    Option (List Replay × StratigraphicPriorSensitivity.Vertices) := do
  let rows ← replay s release phase
  let vs ← StratigraphicPriorSensitivity.vertices s q
  return (rows,vs)

theorem family_replay_sources {s release phase q rows vs}
    (accepted : familyReplay s release phase q = some (rows,vs)) :
    replay s release phase = some rows ∧ StratigraphicPriorSensitivity.vertices s q = some vs := by
  obtain ⟨worlds,opened,next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨priors,picked,published⟩ := Option.bind_eq_some_iff.mp next
  have shape : (worlds,priors) = (rows,vs) := Option.some.inj published
  obtain ⟨rowsEq,priorsEq⟩ := Prod.mk.inj shape
  exact ⟨rowsEq ▸ opened,priorsEq ▸ picked⟩

noncomputable section

open MeasureTheory Set
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPosteriorMeasure
open CalibratedPosteriorBounds (MassBound Contains)
open StratigraphicMomentMeasure (WorldObservables observables)
open StratigraphicJointMeasure (SignalFamily)

abbrev Model (s : Reconstruction) (r : Replay) :=
  WorldObservables r.world r.archive.inputs.fitted (observables s)

def releaseSignal {s r} (m : Model s r) (name : String) :=
  if name ∈ r.names then m.observable (some name) else m.reading name

def likelihood {s r} (m : Model s r) (x : Fin 2 → ℝ) : ℝ :=
  ((r.samples.map fun p => TriangularHistoryEnvelope.kernel (readingWidth p.1.reading)
    |m.observable (some p.1.name) x - (p.2 : ℝ)|).prod) *
      registeredLikelihood r.world.registered m.reading x

private theorem retainedWidth (y : ℚ) (s : Sensor) :
    readingWidth (recenter y s).reading = readingWidth s.reading := by
  simp [recenter,readingWidth]

private theorem releasedCenter (y : ℚ) (s : Sensor) :
    readingCenter (recenter y s).reading = y := by
  simp [recenter,readingCenter]

private theorem old_name {r : Replay} (distinct : oldDistinct r = true)
    {t : Sensor} (member : t ∈ r.world.registered.filter Sensor.fitted) : t.name ∉ r.names := by
  obtain ⟨used,enabled⟩ := List.mem_filter.mp member
  have different := List.all_eq_true.mp distinct t used
  simpa [enabled] using different

private theorem sample_name {r : Replay} {p : Sample} (used : p ∈ r.samples) : p.1.name ∈ r.names :=
  List.mem_map.mpr ⟨p,used,rfl⟩

theorem likelihood_factor {s r} (m : Model s r) (distinct : oldDistinct r = true) :
    registeredLikelihood (roster r.world r.samples) (releaseSignal m) = likelihood m := by
  funext x
  have retained : registeredLikelihood r.world.registered (releaseSignal m) x =
      registeredLikelihood r.world.registered m.reading x := by
    simp only [registeredLikelihood]
    apply congrArg List.prod
    apply List.map_congr_left
    intro t ht
    rw [releaseSignal,if_neg (old_name distinct ht)]
  have enabled (t : Sensor) (used : t ∈ r.samples.map (fun p => recenter p.2 p.1)) : t.fitted = true := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
    rfl
  unfold roster likelihood
  rw [registeredLikelihood_extend _ _ enabled,retained]
  apply congrArg (fun v : ℝ => v * registeredLikelihood r.world.registered m.reading x)
  simp only [List.map_map,Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p used
  rw [retainedWidth,releasedCenter]
  simp only [recenter,releaseSignal,if_pos (sample_name used)]

private theorem ae_for_samples {X : Type*} [MeasurableSpace X] (μ : Measure X) (samples : List Sample)
    (realized : Sample → X → Prop) (each : ∀ p ∈ samples, ∀ᵐ x ∂μ, realized p x) :
    ∀ᵐ x ∂μ, ∀ p ∈ samples, realized p x := by
  classical
  have finite : {p | p ∈ samples}.Countable := by
    simpa only [List.coe_toFinset] using samples.toFinset.finite_toSet.countable
  exact (ae_ball_iff finite).2 each

def targetSet {s r} (m : Model s r) : Set (Fin 2 → ℝ) :=
  targetEvent (m.observable none) r.archive.inputs.event

def readingMass {s r} (m : Model s r) (inside : Bool) : ℝ :=
  let selection := targetSet m
  ∫ x in datedSupport r.regions, (if inside then selection else selectionᶜ).indicator (likelihood m) x
    ∂(uniformPrior r.archive.inputs.prior)

theorem world_bounds {q s r phase} (o : r.Original s q phase) (source : r.archive.SourceSound)
    (geometry : r.archive.geometry = true) (separation : r.archive.datesSeparated = true)
    (samples : ∀ p ∈ r.samples, p.1 ∈ r.world.registered ∧ p.1.fitted = false)
    (held : ∀ p ∈ r.samples, p.1.name ∈ s.withheld) (verified : r.output.geometry = true)
    (distinct : oldDistinct r = true)
    (signs : 0 ≤ r.output.masses.evidence.1 ∧ 0 ≤ r.output.masses.event.1 ∧ 0 ≤ r.output.masses.complement.1)
    (m : Model s r) : WorldBounds r.row (readingMass m true) (readingMass m false) := by
  let a := r.archive
  let ds := r.regions
  let sensors := roster r.world r.samples
  let selection := targetSet m
  let f := registeredLikelihood sensors (releaseSignal m)
  have targetKey : none ∈ observables s := by simp [observables]
  have readingKey (p : Sample) (used : p ∈ r.samples) : some p.1.name ∈ observables s := by
    simp [observables,held p used]
  obtain ⟨data,readEq,obsEq,_,_,_⟩ := m.phases a source targetKey phase ds o.dated
  have underlying (d : Region) (hd : d ∈ ds) : FittedReadings d r.world.registered m.reading := by
    simpa only [readEq] using data.adopted d hd
  have underlyingMeasured (d : Region) (hd : d ∈ ds) (t : Sensor) (used : t ∈ r.world.registered)
      (fitted : t.fitted = true) : AEMeasurable (m.reading t.name) (volume.restrict (domain d.rows)) := by
    simpa only [readEq] using data.measured d hd t used fitted
  have within (d : Region) (hd : d ∈ ds) (x) (hx : x ∈ domain d.rows) :
      |m.observable none x - r.world.target.nominal.realValue x| ≤ (r.world.target.radius : ℝ) := by
    simpa only [obsEq] using data.targetBound d hd x hx
  have hm : MeasurableSet selection := (m.targetRealization a targetKey).measurable
  obtain ⟨root,_,ordered⟩ := a.phase_geometry source geometry separation r.world o.world
    phase ds r.base o.dated o.priorFit
  have regionOK (d : Region) (hd : d ∈ ds) : d.verified = true :=
    List.all_eq_true.mp verified d (CalibratedPolygonPosterior.integrate_records o.integrated hd)
  have disjoint := datedSeparation_sound ds a.inputs.dateCoordinate regionOK ordered
  have included := source.contained phase ds o.dated
  have adopted (d : Region) (hd : d ∈ ds) : FittedReadings d sensors (releaseSignal m) := by
    have each (p : Sample) (used : p ∈ r.samples) :
        ∀ᵐ x ∂(volume.restrict (domain d.rows)), p.1.Realizes x (m.observable (some p.1.name) x) := by
      have hk := data.represented (some p.1.name) (readingKey p used) d hd
      rw [obsEq] at hk
      exact hk.mono (fun x hx => hx p.1 (samples p used).1 rfl (samples p used).2)
    have fresh := ae_for_samples (volume.restrict (domain d.rows)) r.samples
      (fun p x => p.1.Realizes x (m.observable (some p.1.name) x)) each
    filter_upwards [underlying d hd,fresh] with x hx hf
    intro t entered _
    change t ∈ r.samples.map (fun p => recenter p.2 p.1) ++ r.world.registered.filter Sensor.fitted at entered
    rcases List.mem_append.mp entered with earlier | later
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp earlier
      simpa only [recenter,Sensor.Realizes,releaseSignal,if_pos (sample_name used)] using hf p used
    · obtain ⟨registered,enabled⟩ := List.mem_filter.mp later
      simpa only [releaseSignal,if_neg (old_name distinct later)] using hx t registered enabled
  have measured (d : Region) (hd : d ∈ ds) (t : Sensor) (entered : t ∈ sensors) (_ : t.fitted = true) :
      AEMeasurable (releaseSignal m t.name) (volume.restrict (domain d.rows)) := by
    change t ∈ r.samples.map (fun p => recenter p.2 p.1) ++ r.world.registered.filter Sensor.fitted at entered
    rcases List.mem_append.mp entered with earlier | later
    · obtain ⟨p,used,rfl⟩ := List.mem_map.mp earlier
      simpa only [recenter,releaseSignal,if_pos (sample_name used)] using
        (m.outputMeasurable _ (readingKey p used)).aemeasurable
    · obtain ⟨registered,enabled⟩ := List.mem_filter.mp later
      simpa only [releaseSignal,if_neg (old_name distinct later)] using underlyingMeasured d hd t registered enabled
  have localInt (d : Region) (hd : d ∈ ds) : IntegrableOn f (domain d.rows) :=
    registeredLikelihood_integrable d (regionOK d hd) sensors _ (measured d hd)
  have integrable := (regionalIntegral_support ds f disjoint localInt).1
  have partition := CalibratedOrderMeasure.support_partition a.inputs.prior root (datedSupport ds)
    selection (datedSupport_subset ds included) hm f integrable
  have enclosed := integrate_uniform_enclosed a.inputs.prior root ds r.world.target a.inputs.event sensors none
    o.integrated verified included disjoint (releaseSignal m) (m.observable none) hm adopted measured within
  have factor : f = likelihood m := likelihood_factor m distinct
  change WorldBounds r.row (∫ x in datedSupport ds, selection.indicator (likelihood m) x ∂uniformPrior a.inputs.prior)
    (∫ x in datedSupport ds, selectionᶜ.indicator (likelihood m) x ∂uniformPrior a.inputs.prior)
  rw [← factor]
  refine ⟨⟨signs.1,?_,?_⟩,⟨signs.2.1,enclosed.2.1.1,enclosed.2.1.2⟩,
    ⟨signs.2.2,enclosed.2.2.1,enclosed.2.2.2⟩⟩
  · rw [← partition]
    exact enclosed.1.1
  · rw [← partition]
    exact enclosed.1.2

def fromFamily {s q r phase} (o : r.Original s q phase) (signals : SignalFamily s) : Model s r :=
  signals r.archive o.archive r.world o.world

def Physical {s : Reconstruction} (q : Readings) {phase : Bool} {rows : List Replay}
    (originals : ∀ r ∈ rows, r.Original s q phase) (signals : SignalFamily s) (event other : WorldId → ℝ) : Prop :=
  ∀ r (used : r ∈ rows), event r.id = readingMass (fromFamily (originals r used) signals) true ∧
    other r.id = readingMass (fromFamily (originals r used) signals) false

theorem physical_bounds {s q phase rows} (originals : ∀ r ∈ rows, r.Original s q phase)
    (checked : checks s q rows = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    (signals : SignalFamily s) (event other : WorldId → ℝ) (represented : Physical q originals signals event other) :
    ∀ r ∈ rowsOf rows, WorldBounds r (event r.1) (other r.1) := by
  have rest := (Bool.and_eq_true_iff.mp checked).2
  obtain ⟨adopted,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨signs,localChecks⟩ := Bool.and_eq_true_iff.mp rest
  intro r used
  have bandSigns : 0 ≤ r.2.masses.evidence.1 ∧ 0 ≤ r.2.masses.event.1 ∧ 0 ≤ r.2.masses.complement.1 :=
    of_decide_eq_true (List.all_eq_true.mp signs r used)
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp used
  have origin := originals w h
  obtain ⟨values,rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp localChecks w h)
  obtain ⟨registered,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨verified,distinct⟩ := Bool.and_eq_true_iff.mp rest
  have same : w.samples.map (fun p => (p.1.name,p.2)) = q := of_decide_eq_true values
  have samples (p : Sample) (used : p ∈ w.samples) : p.1 ∈ w.world.registered ∧ p.1.fitted = false :=
    of_decide_eq_true (List.all_eq_true.mp registered p used)
  have held (p : Sample) (used : p ∈ w.samples) : p.1.name ∈ s.withheld := by
    have entry : (p.1.name,p.2) ∈ q := same ▸ List.mem_map.mpr ⟨p,used,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp adopted _ entry)
  obtain ⟨e,n⟩ := represented w h
  change WorldBounds w.row (event w.id) (other w.id)
  rw [e,n]
  exact world_bounds origin (source w.archive origin.archive) (List.all_eq_true.mp geometry _ origin.archive)
    (List.all_eq_true.mp separation _ origin.archive) samples held verified distinct bandSigns (fromFamily origin signals)

def Sound (s : Reconstruction) (q : Readings) (phase : Bool) (rows : List Replay) : Prop :=
  ∃ source : ∀ r ∈ rows, r.Original s q phase,
    rows.map Replay.id = s.worldIds ∧
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ,
      Physical q source signals event other →
      ∀ name p, (name,p) ∈ s.priors →
        let full := denominator (rows.map Replay.row) p event other
        let value := mass (rows.map Replay.row) p event / full
        ∃ entry, (name,entry) ∈ report s rows ∧ MassBound entry.normalizer full ∧
          (entry.normalizer.2 = 0 → full = 0) ∧
          (∀ b, entry.probability = some b → 0 < full ∧ Contains b value) ∧
          ∀ b, StratigraphicPriorSensitivity.hull (report s rows) = some b → 0 < full ∧ Contains b value

theorem sound {s q phase rows} (opened : replay s q phase = some rows) (checked : checks s q rows = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    Sound s q phase rows := by
  obtain ⟨roster,rest⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,_,ids,_⟩ : q ≠ [] ∧ (q.map Prod.fst).Nodup ∧ rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup :=
    of_decide_eq_true roster
  have weights := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).2).1
  let originals : ∀ r ∈ rows, r.Original s q phase := fun _ used => original opened used
  refine ⟨originals,ids,?_⟩
  intro signals event other represented name p selected
  let rs := rowsOf rows
  let entry := StratigraphicPriorSensitivity.vertexReport rs p
  have member : (name,entry) ∈ report s rows := List.mem_map.mpr ⟨(name,p),selected,rfl⟩
  have nonneg (r) (used : r ∈ rs) := (weightsOK_lookup weights selected used).2
  have enclosed := physical_bounds originals checked source geometry separation signals event other represented
  obtain ⟨z,probability⟩ := vertex_probability rs p event other nonneg enclosed
  refine ⟨entry,member,z,z.zero_of_upper,probability,?_⟩
  intro range published
  unfold StratigraphicPriorSensitivity.hull at published
  obtain ⟨bands,all,chosen⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨inner,used,same⟩ := CalibratedPosteriorStudy.map_some_member (fun r => r.2.probability)
    (report s rows) all member
  obtain ⟨positive,close⟩ := probability inner same
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains chosen used _ close⟩

def ModeSound (s : Reconstruction) (q : Readings) (phase : Bool) (rows : List Replay) : Prop :=
  ∃ source : ∀ r ∈ rows, r.Original s q phase,
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ, Physical q source signals event other →
    ∀ name p, (name,p) ∈ s.priors →
      StratigraphicCalendarModes.ModeWeightsEnclose s (rowsOf rows) (modeViews s rows) name p
        (fun id => event id + other id)

theorem mode_sound {s q phase rows} (opened : replay s q phase = some rows) (checked : checks s q rows = true)
    (complete : modeChecks s rows = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    ModeSound s q phase rows := by
  obtain ⟨roster,rest⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨_,_,ids,_⟩ : q ≠ [] ∧ (q.map Prod.fst).Nodup ∧ rows.map Replay.id = s.worldIds ∧ s.worldIds.Nodup :=
    of_decide_eq_true roster
  have weights := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp rest).2).1
  let originals : ∀ r ∈ rows, r.Original s q phase := fun _ used => original opened used
  refine ⟨originals,?_⟩
  intro signals event other represented name p selected
  have rowsMatch : (rowsOf rows).map Prod.fst = s.worldIds := by
    simpa only [rowsOf,List.map_map,Function.comp_def,Replay.row] using ids
  have enclosed := physical_bounds originals checked source geometry separation signals event other represented
  exact StratigraphicCalendarModes.mode_weights_from_bounds updatedEvidence s (rowsOf rows) rowsMatch
    complete weights name p selected (fun id => event id + other id) (fun r used => (enclosed r used).evidence)

def FamilySound (s : Reconstruction) (release : Readings) (phase : Bool)
    (q : StratigraphicPriorSensitivity.Registration) (rows : List Replay) (vs : StratigraphicPriorSensitivity.Vertices) : Prop :=
  StratigraphicPriorSensitivity.vertices s q = some vs ∧
  ∃ source : ∀ r ∈ rows, r.Original s release phase,
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ, Physical release source signals event other →
      StratigraphicPriorSensitivity.FamilyEnclosures (rowsOf rows) vs event other

theorem family_sound {s release phase q rows vs}
    (recovered : familyReplay s release phase q = some (rows,vs))
    (checked : checks s release rows = true) (members : StratigraphicPriorSensitivity.checks (rowsOf rows) vs = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    FamilySound s release phase q rows vs := by
  obtain ⟨opened,priors⟩ := family_replay_sources recovered
  let origins : ∀ r ∈ rows, r.Original s release phase := fun _ used => original opened used
  refine ⟨priors,origins,?_⟩
  intro signals event other represented
  exact StratigraphicPriorSensitivity.enclose_family (rowsOf rows) vs event other members
    (physical_bounds origins checked source geometry separation signals event other represented)

def ModeFamilySound (s : Reconstruction) (release : Readings) (phase : Bool)
    (q : StratigraphicPriorSensitivity.Registration) (rows : List Replay) (vs : StratigraphicPriorSensitivity.Vertices) : Prop :=
  StratigraphicPriorSensitivity.vertices s q = some vs ∧
  ∃ origins : ∀ r ∈ rows, r.Original s release phase,
    ∀ signals : SignalFamily s, ∀ event other : WorldId → ℝ, Physical release origins signals event other →
      StratigraphicPriorModeSensitivity.FromEvidence s (rowsOf rows) vs (fun id => event id + other id)

theorem mode_family_sound {s release phase q rows vs}
    (recovered : familyReplay s release phase q = some (rows,vs))
    (checked : checks s release rows = true) (members : StratigraphicPriorSensitivity.checks (rowsOf rows) vs = true)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true) :
    ModeFamilySound s release phase q rows vs := by
  obtain ⟨opened,priors⟩ := family_replay_sources recovered
  let origins : ∀ r ∈ rows, r.Original s release phase := fun _ used => original opened used
  refine ⟨priors,origins,?_⟩
  intro signals event other represented
  have enclosed := physical_bounds origins checked source geometry separation signals event other represented
  exact StratigraphicPriorModeSensitivity.modes_from_evidence s (rowsOf rows) vs (fun id => event id + other id)
    members (fun r used => (enclosed r used).evidence)

#print axioms family_replay_sources
#print axioms family_sound
#print axioms mode_family_sound
#print axioms original
#print axioms likelihood_factor
#print axioms world_bounds
#print axioms sound
#print axioms mode_sound
end
end SciCert.UQ.StratigraphicReadingUpdate
