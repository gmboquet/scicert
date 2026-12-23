import SciCert.UQ.CalibratedStratigraphicOriginals
import SciCert.UQ.CalibratedPosteriorSensors
import SciCert.UQ.CalibratedPosteriorMixture
import SciCert.UQ.CalibratedPosteriorStudy

/-! Recompute the named calibrated posterior arithmetic from original
archive modes, chronology cells, dynamics, readings and prior weights. -/
namespace SciCert.UQ.StratigraphicPosteriorOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (Fields label?)
open AffineFeasibility (Row entry)
open StratigraphicOriginals (Phase)
open AffinePolygonMoments
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior
open AffineRegionBounds (domain)
open MeasureTheory
open CalibratedPosteriorMeasure (datedSupport uniformPrior FittedReadings targetEvent registeredLikelihood EvidenceEnclosed)

abbrev WorldId := CalibratedPosteriorMixture.WorldId
abbrev Prior := CalibratedPosteriorMixture.Prior
abbrev response := CalibratedPosteriorSensors.response

abbrev sensorOf {n : Nat} {box : Fin n → Band} {centered : Bool}
    (c : CalibratedHistoryOriginals.Channel box centered) (fitted : Bool) : Sensor :=
  CalibratedPosteriorSensors.sensorOf c fitted

theorem original_sensor_error {region : Region} {box : Fin 2 → Band} {centered fitted : Bool}
    (c : CalibratedHistoryOriginals.Channel box centered) (p : PreparedCurve region (sensorOf c fitted))
    (x : Fin 2 → ℝ) (insideRegion : x ∈ AffineRegionBounds.domain region.rows)
    (insideBox : ContinuousForwardOriginals.InBox box x)
    (s t : ProxyCalibration.Segment) (nominalBranch : s ∈ p.branches) (actualBranch : t ∈ c.calibration.segments)
    (nominalPosition : ProxyCalibration.inside (s.x0,s.x1) ((CalibratedPosteriorSensors.form c.response).realValue x))
    (d calibrated : ℝ) (structural : |d| ≤ (c.probe.profile.structural : ℝ))
    (actualPosition : ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference x d))
    (calibration : |calibrated - t.value (c.probe.profile.reference x d)| ≤ (c.calibration.discrepancy : ℝ)) :
    |calibrated - (branchOutput (CalibratedPosteriorSensors.form c.response) s).realValue x| ≤ (p.radius : ℝ) :=
  CalibratedPosteriorSensors.original_sensor_error c p x insideRegion insideBox s t nominalBranch actualBranch
    nominalPosition d calibrated structural actualPosition calibration

private abbrev lessEqual := CalibratedPosteriorStudy.plane 2

def originalPoint {n : Nat} (two : n = 2) (x : Fin 2 → ℝ) : Fin n → ℝ :=
  fun i => x (Fin.cast two i)

theorem originalPoint_continuous {n : Nat} (two : n = 2) : Continuous (originalPoint two) :=
  continuous_pi fun i => continuous_apply (Fin.cast two i)

private theorem halfPlane_iff {n : Nat} (two : n = 2) (r : Row) (x : Fin 2 → ℝ) :
    0 ≤ (lessEqual r).realValue x ↔ ContinuousForwardOriginals.Satisfies (originalPoint two x) r := by
  subst n
  simp [lessEqual,CalibratedPosteriorStudy.plane,Form.realValue,ContinuousForwardOriginals.Satisfies,
    originalPoint,Fin.sum_univ_two] <;> constructor <;> intro h <;> linarith

theorem physicalDomain_fits {n : Nat} (two : n = 2) (box : Fin n → Band) (extra : List Row)
    {base : Region} (built : CalibratedPosteriorStudy.physicalDomain box extra = some base) (x : Fin 2 → ℝ) :
    x ∈ domain base.rows ↔ AffineFeasibility.Fits n (CalibratedHistoryOriginals.boxPrior box extra)
      (originalPoint two x) := by
  subst n
  have prepared : (extra.map lessEqual).foldl Region.clip (Region.rectangle (box 0) (box 1)) = base := by
    simpa [CalibratedPosteriorStudy.physicalDomain,List.ofFn_succ] using built
  have rectangle : x ∈ domain (Region.rectangle (box 0) (box 1)).rows ↔
      ContinuousForwardOriginals.InBox box (originalPoint rfl x) := by
    simp [domain,Region.rectangle,Form.realValue,ContinuousForwardOriginals.InBox,
      originalPoint,Fin.forall_fin_two] <;> grind
  rw [← prepared,Region.clips_iff,rectangle,CalibratedHistoryOriginals.box_prior_iff]
  simp only [List.forall_mem_map, halfPlane_iff rfl]

def physicalDomain {n} (box : Fin n → Band) (restrictions : List Row) : Option Region := do
  let bounds := List.ofFn box
  let x ← bounds[0]?
  let y ← bounds[1]?
  return (restrictions.map lessEqual).foldl Region.clip (Region.rectangle x y)

private def datedDomain (binding : StratigraphicOriginals.ModelBinding) (base : Region)
    (phase : Phase) (cell : ChronologyOriginals.Cell) : Region :=
  ((phase.rows cell).map fun p => lessEqual (p.lift binding.calibration binding.deposition)).foldl Region.clip base

private theorem datedDomain_iff (binding : StratigraphicOriginals.ModelBinding)
    (two : binding.axes.length = 2) (base : Region) (phase : Phase) (cell : ChronologyOriginals.Cell) (x : Fin 2 → ℝ) :
    x ∈ domain (datedDomain binding base phase cell).rows ↔ x ∈ domain base.rows ∧
      ∀ r ∈ phase.rows cell, r.Holds (originalPoint two x binding.calibration) (originalPoint two x binding.deposition) := by
  rw [datedDomain,Region.clips_iff]
  simp only [List.forall_mem_map, halfPlane_iff two, ChronologyAffineCells.lifted_plane_iff]

def archiveLag (index : Nat) (first second : ChronologyOriginals.EventAge) : Form :=
  let offset := first.yearsBP.1 - second.yearsBP.1
  let slope := first.yearsBP.2 - second.yearsBP.2
  ⟨offset, if index = 0 then slope else 0, if index = 1 then slope else 0⟩

/-- The fitted date coordinate is years before 1950. The common seconds clock
therefore reverses its sign, with 31,557,600 model seconds in a year. -/
noncomputable def eventSeconds (e : ChronologyOriginals.EventAge) (deposition : ℝ) : ℝ :=
  -31557600 * ((e.yearsBP.1 : ℝ)+(e.yearsBP.2 : ℝ)*deposition)

theorem original_lag_seconds (i : Fin 2) (first second : ChronologyOriginals.EventAge) (x : Fin 2 → ℝ) :
    31557600 * (archiveLag i.val first second).realValue x =
      eventSeconds second (x i) - eventSeconds first (x i) := by
  fin_cases i <;> simp [archiveLag,Form.realValue,eventSeconds] <;> ring

theorem first_before_iff (i : Fin 2) (first second : ChronologyOriginals.EventAge) (x : Fin 2 → ℝ) :
    0 < (archiveLag i.val first second).realValue x ↔
      eventSeconds first (x i) < eventSeconds second (x i) := by
  have h := original_lag_seconds i first second x
  constructor <;> intro h' <;> linarith

theorem tie_iff (i : Fin 2) (first second : ChronologyOriginals.EventAge) (x : Fin 2 → ℝ) :
    (archiveLag i.val first second).realValue x = 0 ↔
      eventSeconds first (x i) = eventSeconds second (x i) := by
  have h := original_lag_seconds i first second x
  constructor <;> intro h' <;> linarith

structure EventClock where
  index : Fin 2
  first : ChronologyOriginals.EventAge
  second : ChronologyOriginals.EventAge
  deriving DecidableEq

def EventClock.names (clock : EventClock) := (clock.first.location.name, clock.second.location.name)

def EventClock.lag (clock : EventClock) := archiveLag clock.index.val clock.first clock.second

def clock? (events : List ChronologyOriginals.EventAge) (deposition : Nat) (order : Option (String × String)) :
    Option (Option EventClock) := do
  match order with
  | none => return none
  | some (a,b) =>
    let first ← events.find? (fun e => e.location.name == a)
    let second ← events.find? (fun e => e.location.name == b)
    if inPlane : deposition < 2 then return some ⟨⟨deposition,inPlane⟩,first,second⟩
    else none

def lag? (events : List ChronologyOriginals.EventAge) (deposition : Nat) (order : Option (String × String)) :
    Option (Option Form) :=
  (clock? events deposition order).map (Option.map EventClock.lag)

/-- For an ODE probe each physical-input reduction splits into the error of the
Euler trajectory and the enclosure for the shared uncertain sampling age. -/
abbrev Split := (ℚ × ℚ) × List (String × (ℚ × ℚ))

structure WorldIntegrals where
  name : String
  fit : Integrated
  followup : Option Integrated
  target : Response
  sensors : List (String × (Response × ℚ))
  zeroDefect : Bool := true
  split : Option Split := none
  registered : List Sensor := []
  deriving DecidableEq

structure CellAreas where
  index : Nat
  fit : ℚ
  followup : Option ℚ
  deriving DecidableEq

structure ArchivePhaseInputs where
  prior : Region
  fitted : List Region
  withheld : Option (List Region)
  dateCoordinate : Form
  event : Band
  deriving DecidableEq

def ArchivePhaseInputs.domains (a : ArchivePhaseInputs) (heldout : Bool) : Option (List Region) :=
  if heldout then a.withheld else some a.fitted

structure ArchiveIntegrals where
  name : String
  area : ℚ
  cells : List CellAreas
  worlds : List WorldIntegrals
  areaRegions : List Region
  inputs : ArchivePhaseInputs
  clock : Option EventClock := none
  deriving DecidableEq

def ArchiveIntegrals.lag (a : ArchiveIntegrals) : Option Form := a.clock.map EventClock.lag

structure PhysicalWorld where
  target : Response
  sensors : List Sensor
  zeroDefect : Bool
  split : Option Split

def PhysicalWorld.registered (world : PhysicalWorld) : List Sensor :=
  world.sensors.mergeSort (fun a b => a.name ≤ b.name)

def WorldIntegrals.Original (result : WorldIntegrals) (entry : String × PhysicalWorld) : Prop :=
  result.name = entry.1 ∧ result.target = entry.2.target ∧ result.registered = entry.2.registered ∧
    result.zeroDefect = entry.2.zeroDefect ∧ result.split = entry.2.split

structure ArchiveSource where
  name : String
  binding : StratigraphicOriginals.ModelBinding
  cells : List ChronologyOriginals.Cell
  events : List ChronologyOriginals.EventAge
  base : Region
  worlds : List (String × PhysicalWorld)

def sharedPhysicalDomain {α : Type*} (worlds : List α) (domainOf : α → Option Region) : Option Region :=
  worlds.head?.bind fun first => do
    let base ← domainOf first
    guard (worlds.all fun w => decide (domainOf w = some base))
    return base

theorem sharedPhysicalDomain_sound {α : Type*} {worlds : List α} {domainOf : α → Option Region} {base : Region}
    (built : sharedPhysicalDomain worlds domainOf = some base) :
    ∀ w ∈ worlds, domainOf w = some base := by
  unfold sharedPhysicalDomain at built
  obtain ⟨_,_,opened⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨candidate,_,selected⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨_,checked,same⟩ := Option.bind_eq_some_iff.mp selected
  have eq : candidate = base := Option.some.inj same
  subst candidate
  have all : (worlds.all fun w => decide (domainOf w = some base)) = true := by
    by_contra rejected
    simp [guard,rejected] at checked
  exact fun w used => of_decide_eq_true (List.all_eq_true.mp all w used)

def calibratedWorld {n : Nat} (w : CalibratedHistoryOriginals.World n) (withheld : List String) : PhysicalWorld :=
  ⟨response w.target,w.channels.map (fun c => sensorOf c (!(withheld.contains c.name))),true,none⟩

def calibratedArchiveRecord (archive : CalibratedStratigraphicOriginals.Archive)
    (withheld : List String) (base : Region) : ArchiveSource :=
  ⟨archive.name,archive.binding,archive.cells,archive.events,base,
    archive.worlds.map (fun (name,w) => (name,calibratedWorld w withheld))⟩

private def calibratedArchive (archive : CalibratedStratigraphicOriginals.Archive) (withheld : List String) :
    Option ArchiveSource := do
  let base ← sharedPhysicalDomain archive.worlds (fun w => CalibratedPosteriorStudy.physicalDomain w.2.box w.2.restrictions)
  return calibratedArchiveRecord archive withheld base

def archiveInputs (archive : ArchiveSource) (event : Band) (followup : Bool) : ArchivePhaseInputs :=
  let base := archive.base
  let index := archive.binding.calibration.val
  ⟨base, archive.cells.map (datedDomain archive.binding base .conditioned),
    if followup then some (archive.cells.map (datedDomain archive.binding base .withheld)) else none,
    ⟨0, if index = 0 then 1 else 0, if index = 1 then 1 else 0⟩, event⟩

private def worldIntegrals (inputs : ArchivePhaseInputs) (lag : Option Form)
    (entry : String × PhysicalWorld) : Option WorldIntegrals := do
  let (name, world) := entry
  let channels := world.registered
  let area := inputs.prior.integral []
  let fit ← integrate inputs.fitted area world.target inputs.event channels lag
  let followup := match inputs.withheld with
    | none => some none
    | some regions => (integrate regions area world.target inputs.event channels lag).map some
  followup.map fun held =>
    ⟨name,fit,held,world.target,channels.map (fun (c : Sensor) => (c.name,(c.response,c.discrepancy))),
      world.zeroDefect,world.split,channels⟩

private def finishArchive (archive : ArchiveSource) (inputs : ArchivePhaseInputs) (followup : Bool)
    (clock : Option EventClock) (worlds : List WorldIntegrals) : ArchiveIntegrals :=
  let area := inputs.prior.integral []
  let cells : List CellAreas := List.zipWith (fun (cell : ChronologyOriginals.Cell) (p,q) =>
      ⟨cell.index, p.integral [] / area, if followup then some (q.integral [] / area) else none⟩)
    archive.cells (inputs.fitted.zip (inputs.withheld.getD inputs.fitted))
  ⟨archive.name,area,cells,worlds,inputs.prior :: (inputs.fitted ++ inputs.withheld.getD []),inputs,clock⟩

private def archiveIntegrals (archive : ArchiveSource) (event : Band)
    (withheld : List String) (order : Option (String × String)) (followup : Bool) :
    Option ArchiveIntegrals := do
  guard (archive.binding.axes.length = 2 ∧ withheld.Nodup ∧ ∀ k ∈ withheld, k ∈ archive.binding.channels)
  let inputs := archiveInputs archive event followup
  let area := inputs.prior.integral []
  guard (0 < area)
  let clock ← clock? archive.events archive.binding.deposition.val order
  let worlds ← archive.worlds.mapM (worldIntegrals inputs (clock.map EventClock.lag))
  return finishArchive archive inputs followup clock worlds

def WorldIntegrals.phase (world : WorldIntegrals) (followup : Bool) : Option Integrated :=
  if followup then world.followup else some world.fit

theorem mapM_output {α β : Type*} (f : α → Option β) (source : List α) {outputs : List β}
    (completed : source.mapM f = some outputs) {output : β} (used : output ∈ outputs) :
    ∃ x ∈ source, f x = some output := by
  induction source generalizing outputs with
  | nil =>
    have empty : outputs = [] := by simpa using completed.symm
    simp [empty] at used
  | cons head tail ih =>
    rw [List.mapM_cons] at completed
    cases selected : f head with
    | none => simp [selected] at completed
    | some row =>
      cases later : tail.mapM f with
      | none => simp [selected, later] at completed
      | some rest =>
        have same : outputs = row :: rest := by simpa [selected, later] using completed.symm
        subst outputs
        rcases List.mem_cons.mp used with rfl | elsewhere
        · exact ⟨head, by simp, selected⟩
        · obtain ⟨x, inTail, found⟩ := ih later elsewhere
          exact ⟨x, List.mem_cons.mpr (Or.inr inTail), found⟩

theorem mapM_projection {α β γ : Type*} (f : α → Option β) (source : List α) {outputs : List β}
    (completed : source.mapM f = some outputs) (sourceKey : α → γ) (outputKey : β → γ)
    (preserved : ∀ x y, f x = some y → outputKey y = sourceKey x) :
    outputs.map outputKey = source.map sourceKey := by
  induction source generalizing outputs with
  | nil =>
    have empty : outputs = [] := by simpa using completed.symm
    simp [empty]
  | cons x rest ih =>
    rw [List.mapM_cons] at completed
    cases hf : f x with
    | none => simp [hf] at completed
    | some y =>
      cases tail : rest.mapM f with
      | none => simp [hf, tail] at completed
      | some values =>
        have same : outputs = y :: values := by simpa [hf, tail] using completed.symm
        simp [same, preserved x y hf, ih tail]

private theorem worldIntegrals_original (inputs : ArchivePhaseInputs) (lag : Option Form)
    (entry : String × PhysicalWorld) {output : WorldIntegrals}
    (completed : worldIntegrals inputs lag entry = some output) : output.Original entry := by
  obtain ⟨name, world⟩ := entry
  unfold worldIntegrals at completed
  obtain ⟨fit, _, rest⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨held, _, built⟩ := Option.map_eq_some_iff.mp rest
  subst output
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem worldIntegrals_replayed (inputs : ArchivePhaseInputs) (lag : Option Form)
    (entry : String × PhysicalWorld) {output : WorldIntegrals}
    (completed : worldIntegrals inputs lag entry = some output)
    (followup : Bool) (domains : List Region) (run : Integrated)
    (dated : inputs.domains followup = some domains) (reported : output.phase followup = some run) :
    integrate domains (inputs.prior.integral []) output.target inputs.event output.registered lag = some run := by
  obtain ⟨name, world⟩ := entry
  let channels := world.registered
  let area := inputs.prior.integral []
  change ((integrate inputs.fitted area world.target inputs.event channels lag).bind fun fit =>
    (match inputs.withheld with
    | none => some none
    | some later => (integrate later area world.target inputs.event channels lag).map some).map
      (fun held => ⟨name, fit, held, world.target, channels.map (fun (c : Sensor) => (c.name,(c.response,c.discrepancy))),
        world.zeroDefect, world.split, channels⟩)) = some output at completed
  obtain ⟨fit, fitted, assembled⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨held, followed, built⟩ := Option.map_eq_some_iff.mp assembled
  subst output
  cases followup with
  | false =>
    have same : domains = inputs.fitted := by simpa [ArchivePhaseInputs.domains] using dated.symm
    have result : fit = run := by simpa [WorldIntegrals.phase] using reported
    subst domains
    subst run
    exact fitted
  | true =>
    have selected : inputs.withheld = some domains := by simpa [ArchivePhaseInputs.domains] using dated
    have result : held = some run := by simpa [WorldIntegrals.phase] using reported
    rw [selected, result] at followed
    obtain ⟨actual, accepted, equal⟩ := Option.map_eq_some_iff.mp followed
    have same := Option.some.inj equal
    simpa only [same] using accepted

private theorem archiveInputs_contained (archive : ArchiveSource) (event : Band) (hasFollowup : Bool)
    (followup : Bool) (regions : List Region)
    (selected : (archiveInputs archive event hasFollowup).domains followup = some regions)
    (r : Region) (used : r ∈ regions) : domain r.rows ⊆ domain archive.base.rows := by
  have one (phase : Phase) (cell : ChronologyOriginals.Cell) :
      domain (datedDomain archive.binding archive.base phase cell).rows ⊆ domain archive.base.rows :=
    Region.clips_subset _ _
  cases followup with
  | false =>
    have same : regions = archive.cells.map (datedDomain archive.binding archive.base .conditioned) := by
      simpa [ArchivePhaseInputs.domains, archiveInputs] using selected.symm
    rw [same] at used
    obtain ⟨cell, _, rfl⟩ := List.mem_map.mp used
    exact one .conditioned cell
  | true =>
    cases hasFollowup with
    | false => simp [ArchivePhaseInputs.domains, archiveInputs] at selected
    | true =>
      have same : regions = archive.cells.map (datedDomain archive.binding archive.base .withheld) := by
        simpa [ArchivePhaseInputs.domains, archiveInputs] using selected.symm
      rw [same] at used
      obtain ⟨cell, _, rfl⟩ := List.mem_map.mp used
      exact one .withheld cell

private theorem archiveInputs_followup_cells (archive : ArchiveSource) (event : Band) (hasFollowup : Bool)
    (regions : List Region) (selected : (archiveInputs archive event hasFollowup).withheld = some regions)
    (r : Region) (used : r ∈ regions) :
    ∃ fit ∈ (archiveInputs archive event hasFollowup).fitted, domain r.rows ⊆ domain fit.rows := by
  cases hasFollowup with
  | false => simp [archiveInputs] at selected
  | true =>
    have same : regions = archive.cells.map (datedDomain archive.binding archive.base .withheld) := by
      simpa [archiveInputs] using selected.symm
    rw [same] at used
    obtain ⟨cell, entered, rfl⟩ := List.mem_map.mp used
    let fitted := datedDomain archive.binding archive.base .conditioned cell
    have added : datedDomain archive.binding archive.base .withheld cell =
        (cell.withheldRows.map fun p => lessEqual (p.2.lift archive.binding.calibration archive.binding.deposition)).foldl
          Region.clip fitted := by
      simp [fitted, datedDomain, Phase.rows, List.foldl_append, Function.comp_def]
    refine ⟨fitted, List.mem_map.mpr ⟨cell, entered, rfl⟩, ?_⟩
    rw [added]
    exact Region.clips_subset fitted _

structure ArchiveIntegrals.SourceSound (a : ArchiveIntegrals) : Prop where
  area : a.area = a.inputs.prior.integral []
  trace : a.areaRegions = a.inputs.prior :: (a.inputs.fitted ++ a.inputs.withheld.getD [])
  contained : ∀ followup domains, a.inputs.domains followup = some domains →
    ∀ r ∈ domains, domain r.rows ⊆ domain a.inputs.prior.rows
  replayed : ∀ w ∈ a.worlds, ∀ followup domains run, a.inputs.domains followup = some domains →
    w.phase followup = some run →
    integrate domains (a.inputs.prior.integral []) w.target a.inputs.event w.registered a.lag = some run
  followupCells : ∀ regions, a.inputs.withheld = some regions → ∀ r ∈ regions,
    ∃ fit ∈ a.inputs.fitted, domain r.rows ⊆ domain fit.rows

theorem ArchiveIntegrals.SourceSound.followupContained {a : ArchiveIntegrals} (h : a.SourceSound)
    (regions : List Region) (selected : a.inputs.withheld = some regions) :
    datedSupport regions ⊆ datedSupport a.inputs.fitted := by
  intro x position
  obtain ⟨r, hr, inside⟩ := (CalibratedPosteriorMeasure.mem_datedSupport regions x).mp position
  obtain ⟨fit, recorded, restricts⟩ := h.followupCells regions selected r hr
  exact (CalibratedPosteriorMeasure.mem_datedSupport _ _).mpr ⟨fit, recorded, restricts inside⟩

structure ArchiveIntegrals.Original (result : ArchiveIntegrals) (archive : ArchiveSource)
    (event : Band) (order : Option (String × String)) (followup : Bool) : Prop where
  name : result.name = archive.name
  inputs : result.inputs = archiveInputs archive event followup
  twoAxes : archive.binding.axes.length = 2
  clock : clock? archive.events archive.binding.deposition.val order = some result.clock
  worldNames : result.worlds.map WorldIntegrals.name = archive.worlds.map Prod.fst
  worlds : ∀ w ∈ result.worlds, ∃ entry ∈ archive.worlds, w.Original entry

/-- The real support of each replayed phase is exactly the original prior
with that phase's original dated restrictions at the same coordinates. -/
theorem ArchiveIntegrals.Original.dated_support_iff {a : ArchiveIntegrals} {src : ArchiveSource}
    {event order hasHeldout} (origin : a.Original src event order hasHeldout)
    (followup : Bool) {regions : List Region} (selected : a.inputs.domains followup = some regions)
    (x : Fin 2 → ℝ) :
    x ∈ datedSupport regions ↔ x ∈ domain a.inputs.prior.rows ∧
      ∃ cell ∈ src.cells, ∀ r ∈ (if followup then Phase.withheld else Phase.conditioned).rows cell,
        r.Holds (originalPoint origin.twoAxes x src.binding.calibration)
          (originalPoint origin.twoAxes x src.binding.deposition) := by
  let phase := if followup then Phase.withheld else Phase.conditioned
  have recorded : regions = src.cells.map (datedDomain src.binding src.base phase) := by
    rw [origin.inputs] at selected
    cases followup with
    | false => simpa [phase,ArchivePhaseInputs.domains,archiveInputs] using selected.symm
    | true =>
      cases hasHeldout with
      | false => simp [ArchivePhaseInputs.domains,archiveInputs] at selected
      | true => simpa [phase,ArchivePhaseInputs.domains,archiveInputs] using selected.symm
  have base : a.inputs.prior = src.base := congrArg ArchivePhaseInputs.prior origin.inputs
  rw [recorded,base,CalibratedPosteriorMeasure.mem_datedSupport]
  constructor
  · rintro ⟨region,used,inside⟩
    obtain ⟨cell,found,rfl⟩ := List.mem_map.mp used
    obtain ⟨prior,rows⟩ := (datedDomain_iff src.binding origin.twoAxes src.base phase cell x).mp inside
    exact ⟨prior,cell,found,rows⟩
  · rintro ⟨prior,cell,found,rows⟩
    refine ⟨datedDomain src.binding src.base phase cell,List.mem_map.mpr ⟨cell,found,rfl⟩,?_⟩
    exact (datedDomain_iff src.binding origin.twoAxes src.base phase cell x).mpr ⟨prior,rows⟩

private theorem archiveIntegrals_build (archive : ArchiveSource) (event : Band) (withheld : List String)
    (order : Option (String × String)) (followup : Bool) {output : ArchiveIntegrals}
    (completed : archiveIntegrals archive event withheld order followup = some output) :
    ∃ clock worlds, archive.binding.axes.length = 2 ∧
      clock? archive.events archive.binding.deposition.val order = some clock ∧
      archive.worlds.mapM (worldIntegrals (archiveInputs archive event followup) (clock.map EventClock.lag)) =
        some worlds ∧ finishArchive archive (archiveInputs archive event followup) followup clock worlds = output := by
  unfold archiveIntegrals at completed
  obtain ⟨_, checked, rest⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨_, _, reached⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨clock, recorded, merged⟩ := Option.bind_eq_some_iff.mp reached
  obtain ⟨worlds, replayed, assembled⟩ := Option.bind_eq_some_iff.mp merged
  have axes : archive.binding.axes.length = 2 := by
    by_contra unequal
    simp [guard,unequal] at checked
  exact ⟨clock,worlds,axes,recorded,replayed,Option.some.inj assembled⟩

private theorem archiveIntegrals_original (archive : ArchiveSource) (event : Band) (withheld : List String)
    (order : Option (String × String)) (followup : Bool) {output : ArchiveIntegrals}
    (completed : archiveIntegrals archive event withheld order followup = some output) :
    output.Original archive event order followup := by
  obtain ⟨clock,worlds,axes,recorded,replayed,assembled⟩ :=
    archiveIntegrals_build archive event withheld order followup completed
  subst output
  refine ⟨rfl,rfl,axes,recorded,?_,?_⟩
  · exact mapM_projection _ archive.worlds replayed Prod.fst WorldIntegrals.name
      (fun entry _ integrated => (worldIntegrals_original _ _ entry integrated).1)
  · intro w used
    obtain ⟨entry, member, integrated⟩ := mapM_output _ archive.worlds replayed used
    exact ⟨entry,member,worldIntegrals_original _ _ entry integrated⟩

private theorem archiveIntegrals_source (archive : ArchiveSource) (event : Band) (withheld : List String)
    (order : Option (String × String)) (followup : Bool) {output : ArchiveIntegrals}
    (completed : archiveIntegrals archive event withheld order followup = some output) : output.SourceSound := by
  obtain ⟨clock,worlds,_,_,replayed,assembled⟩ := archiveIntegrals_build archive event withheld order followup completed
  subst output
  refine ⟨rfl, rfl, archiveInputs_contained archive event followup, ?_, archiveInputs_followup_cells archive event followup⟩
  intro w used phase domains run dated reported
  obtain ⟨entry, _, accepted⟩ := mapM_output _ archive.worlds replayed used
  exact worldIntegrals_replayed _ (clock.map EventClock.lag) entry accepted phase domains run dated reported

private def weights? (archives : List ArchiveIntegrals) (v : Value) : Option Prior := do
  let rows ← object? (archives.map ArchiveIntegrals.name) v
  let weights ← archives.mapM fun a => do
    let row ← object? (a.worlds.map WorldIntegrals.name) (← field? rows a.name)
    a.worlds.mapM fun world => do
      let w ← rational? 256 (← field? row world.name)
      guard (0 ≤ w)
      return ((a.name,world.name),w)
  let values := weights.flatten
  guard ((values.map Prod.snd).sum = 1)
  return values

structure Reconstruction where
  archives : List ArchiveIntegrals
  priors : List (String × Prior)
  heldout : Bool
  order : Bool
  withheld : List String

private def classifiedRequest (q : Fields) (coupled : Bool) : Value :=
  let retained := ["chronology","models","target_event","target_id","channel_events",
                   if coupled then "steps" else "trajectory_reduction","heldout_controls"]
  .object (("format", .string (if coupled then "scicert-stratigraphic-history-set-request/4"
    else "scicert-stratigraphic-history-set-request/3")) ::
    q.filter (fun f => retained.contains f.1))

structure Request where
  setRequest : Value
  event : Band
  priors : Value
  withheld : List String
  order : Option (String × String)

def readRequest (request : Value) (coupled : Bool) : Option Request := do
  let .object fields := request | none
  let keys := ["format","chronology","models","target_event","target_id","channel_events",
               if coupled then "steps" else "trajectory_reduction","law","history_priors","target_interval","withheld_channels"]
  let optional := ["heldout_controls","temporal_order"] ++ (if coupled then
    ["calendar_age_window","prior_sensitivity","future_reading","joint_future_readings","history_evidence_comparison"] else [])
  let extra := optional.filter (fun k => (fields.lookup k).isSome)
  let q ← object? (keys ++ extra) request
  literal? (if coupled then "scicert-stratigraphic-history-posterior-request/2"
    else "scicert-stratigraphic-history-posterior-request/1") (← field? q "format")
  literal? "uniform-physical-prior/hard-dated-bands/conditionally-independent-triangular-proxies/v1"
    (← field? q "law")
  let .array [a,b] ← field? q "target_interval" | none
  let lo ← rational? 96 a
  let hi ← rational? 96 b
  guard (lo ≤ hi)
  let withheld ← array? label? (← field? q "withheld_channels")
  let order ← match q.lookup "temporal_order" with
    | none => some none
    | some value => do
      let pair ← object? ["first","second"] value
      let first ← label? (← field? pair "first")
      let second ← label? (← field? pair "second")
      guard (first ≠ second)
      pure (some (first, second))
  return ⟨classifiedRequest q coupled,(lo,hi),← field? q "history_priors",withheld,order⟩

/-- A prospective release supplies the held-out choice separately from the adopted request. -/
def Request.admitsRelease (q : Request) (released : Option (String × String)) : Bool :=
  released.isNone ||
    match q.setRequest with
    | .object fields => (fields.lookup "heldout_controls").isNone
    | _ => false

private def studyPriors (q : Request) (archives : List ArchiveIntegrals) : Option (List (String × Prior)) := do
  let .object scenarios := q.priors | none
  guard (!scenarios.isEmpty && scenarios.length ≤ 64)
  (scenarios.mergeSort (fun a b => a.1 ≤ b.1)).mapM fun (name,value) => do
    let _ ← label? (.string name)
    return (name, ← weights? archives value)

def integrateStudy (q : Request) (sources : List ArchiveSource) (followup : Bool) : Option Reconstruction := do
  let first ← sources.head?
  let instruments (archive : ArchiveSource) := archive.binding.channels.zip archive.binding.readings
  guard (sources.all fun archive => instruments archive == instruments first)
  let archives ← sources.mapM fun archive => archiveIntegrals archive q.event q.withheld q.order followup
  let priors ← studyPriors q archives
  return ⟨archives,priors,followup,q.order.isSome,q.withheld.mergeSort (fun a b => a ≤ b)⟩

private theorem integrateStudy_build (q : Request) (sources : List ArchiveSource) (followup : Bool)
    {result : Reconstruction} (completed : integrateStudy q sources followup = some result) :
    result.withheld = q.withheld.mergeSort (fun a b => a ≤ b) ∧
      ∀ a ∈ result.archives, ∃ source ∈ sources,
        archiveIntegrals source q.event q.withheld q.order followup = some a := by
  unfold integrateStudy at completed
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨archives, replayed, finished⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨priors, _, built⟩ := Option.bind_eq_some_iff.mp finished
  cases Option.some.inj built
  exact ⟨rfl,fun a used => mapM_output
    (fun archive => archiveIntegrals archive q.event q.withheld q.order followup) sources replayed used⟩

theorem integrateStudy_origins (q : Request) (sources : List ArchiveSource) (followup : Bool)
    {result : Reconstruction} (completed : integrateStudy q sources followup = some result) :
    result.withheld = q.withheld.mergeSort (fun a b => a ≤ b) ∧
      ∀ a ∈ result.archives, ∃ source ∈ sources, a.Original source q.event q.order followup := by
  obtain ⟨withheld,archives⟩ := integrateStudy_build q sources followup completed
  refine ⟨withheld,?_⟩
  intro a used
  obtain ⟨source,recorded,compiled⟩ := archives a used
  exact ⟨source,recorded,archiveIntegrals_original source q.event q.withheld q.order followup compiled⟩

theorem integrateStudy_sources (q : Request) (sources : List ArchiveSource) (followup : Bool)
    {result : Reconstruction} (completed : integrateStudy q sources followup = some result) :
    ∀ a ∈ result.archives, a.SourceSound := by
  intro a used
  obtain ⟨source,_,compiled⟩ := (integrateStudy_build q sources followup completed).2 a used
  exact archiveIntegrals_source source q.event q.withheld q.order followup compiled

private def recoverCalibratedInputs (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option (Request × CalibratedStratigraphicOriginals.Reconstruction) := do
  let q ← readRequest request false
  guard (q.admitsRelease released)
  let decoded ← CalibratedStratigraphicOriginals.reconstructValues q.setRequest chronology
    dating physics chronologyPin supports released
  return (q,decoded)

def recoverProfiles (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option CalibratedStratigraphicOriginals.Reconstruction :=
  (recoverCalibratedInputs request chronology dating physics chronologyPin supports released).map Prod.snd

def reconstructValues (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option Reconstruction := do
  let (q,decoded) ← recoverCalibratedInputs request chronology dating physics chronologyPin supports released
  let sources ← decoded.archives.mapM fun a => calibratedArchive a q.withheld
  integrateStudy q sources (!decoded.heldout.isEmpty)

private theorem reconstructValues_parts {request chronology dating physics chronologyPin supports released result}
    (completed : reconstructValues request chronology dating physics chronologyPin supports released = some result) :
    ∃ q original sources, readRequest request false = some q ∧
      recoverProfiles request chronology dating physics chronologyPin supports released = some original ∧
      original.archives.mapM (fun a => calibratedArchive a q.withheld) = some sources ∧
      integrateStudy q sources (!original.heldout.isEmpty) = some result := by
  unfold reconstructValues at completed
  obtain ⟨⟨q,original⟩, entered, rest⟩ := Option.bind_eq_some_iff.mp completed
  obtain ⟨sources, prepared, integrated⟩ := Option.bind_eq_some_iff.mp rest
  have retained : recoverProfiles request chronology dating physics chronologyPin supports released = some original := by
    simp [recoverProfiles,entered]
  unfold recoverCalibratedInputs at entered
  obtain ⟨decoded,read,selected⟩ := Option.bind_eq_some_iff.mp entered
  obtain ⟨_,_,gated⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨archive,_,built⟩ := Option.bind_eq_some_iff.mp gated
  have same : (decoded,archive) = (q,original) := Option.some.inj built
  have requestEq : decoded = q := congrArg Prod.fst same
  rw [requestEq] at read
  exact ⟨q,original,sources,read,retained,prepared,integrated⟩

theorem reconstructValues_sources {request chronology : Value} {dating physics : Fields} {chronologyPin : String}
    {supports : List (String × String)} {released : Option (String × String)} {result : Reconstruction}
    (completed : reconstructValues request chronology dating physics chronologyPin supports released = some result) :
    ∀ a ∈ result.archives, a.SourceSound := by
  obtain ⟨q,original,sources,_,_,_,integrated⟩ := reconstructValues_parts completed
  exact integrateStudy_sources q sources (!original.heldout.isEmpty) integrated

def OriginalCalibratedRoster (s : Reconstruction) (original : CalibratedStratigraphicOriginals.Reconstruction)
    (q : Request) : Prop :=
  s.withheld = q.withheld.mergeSort (fun a b => a ≤ b) ∧
    ∀ a ∈ s.archives, ∃ archive ∈ original.archives,
      a.Original (calibratedArchiveRecord archive q.withheld a.inputs.prior) q.event q.order (!original.heldout.isEmpty) ∧
      ∀ w ∈ a.worlds, ∃ row ∈ archive.worlds,
        w.Original (row.1,calibratedWorld row.2 q.withheld) ∧
          CalibratedPosteriorStudy.physicalDomain row.2.box row.2.restrictions = some a.inputs.prior

theorem reconstructed_calibrated_roster {request chronology dating physics chronologyPin supports released result original}
    (stored : reconstructValues request chronology dating physics chronologyPin supports released = some result)
    (opened : recoverProfiles request chronology dating physics chronologyPin supports released = some original) :
    ∃ q, readRequest request false = some q ∧ OriginalCalibratedRoster result original q := by
  obtain ⟨q,decoded,sources,read,recovered,prepared,integrated⟩ := reconstructValues_parts stored
  have same := Option.some.inj (recovered.symm.trans opened)
  subst decoded
  obtain ⟨withheld,entered⟩ := integrateStudy_origins q sources (!original.heldout.isEmpty) integrated
  refine ⟨q,read,withheld,?_⟩
  intro a used
  obtain ⟨src,recorded,origin⟩ := entered a used
  obtain ⟨archive,present,built⟩ := mapM_output _ original.archives prepared recorded
  unfold calibratedArchive at built
  obtain ⟨base,checked,sourceEq⟩ := Option.bind_eq_some_iff.mp built
  cases Option.some.inj sourceEq
  have prior : a.inputs.prior = base := congrArg ArchivePhaseInputs.prior origin.inputs
  refine ⟨archive,present,by simpa only [prior] using origin,?_⟩
  intro w registered
  obtain ⟨entry,sourceWorld,retained⟩ := origin.worlds w registered
  obtain ⟨row,inOriginal,rfl⟩ := List.mem_map.mp sourceWorld
  exact ⟨row,inOriginal,retained,by simpa only [prior] using sharedPhysicalDomain_sound checked row inOriginal⟩

def ArchiveIntegrals.geometry (archive : ArchiveIntegrals) : Bool :=
  archive.areaRegions.all Region.verified && archive.worlds.all fun world =>
    world.fit.geometry && (world.followup.map Integrated.geometry).getD true

def Reconstruction.geometry (study : Reconstruction) : Bool :=
  study.archives.all ArchiveIntegrals.geometry

def ArchiveIntegrals.datesSeparated (a : ArchiveIntegrals) : Bool :=
  CalibratedPosteriorMeasure.datedSeparation a.inputs.fitted a.inputs.dateCoordinate &&
    (a.inputs.withheld.map fun regions =>
      CalibratedPosteriorMeasure.datedSeparation regions a.inputs.dateCoordinate).getD true

def Reconstruction.datesSeparated (study : Reconstruction) : Bool :=
  study.archives.all ArchiveIntegrals.datesSeparated

theorem ArchiveIntegrals.phase_geometry (archive : ArchiveIntegrals) (source : archive.SourceSound)
    (geometry : archive.geometry = true) (separation : archive.datesSeparated = true)
    (world : WorldIntegrals) (used : world ∈ archive.worlds)
    (followup : Bool) (domains : List Region) (run : Integrated)
    (selected : archive.inputs.domains followup = some domains) (reported : world.phase followup = some run) :
    archive.inputs.prior.verified = true ∧ run.geometry = true ∧
      CalibratedPosteriorMeasure.datedSeparation domains archive.inputs.dateCoordinate = true := by
  have trace := Bool.and_eq_true_iff.mp geometry
  have root : archive.inputs.prior.verified = true := List.all_eq_true.mp trace.1 archive.inputs.prior
    (by rw [source.trace]; simp)
  have worldTrace := Bool.and_eq_true_iff.mp (List.all_eq_true.mp trace.2 world used)
  have accepted : run.geometry = true := by
    cases followup with
    | false =>
      have same : world.fit = run := by simpa [WorldIntegrals.phase] using reported
      simpa only [same] using worldTrace.1
    | true =>
      have same : world.followup = some run := by simpa [WorldIntegrals.phase] using reported
      simpa [same] using worldTrace.2
  have ordered := Bool.and_eq_true_iff.mp separation
  refine ⟨root, accepted, ?_⟩
  cases followup with
  | false =>
    have same : archive.inputs.fitted = domains := by simpa [ArchivePhaseInputs.domains] using selected
    simpa only [same] using ordered.1
  | true =>
    have same : archive.inputs.withheld = some domains := by simpa [ArchivePhaseInputs.domains] using selected
    simpa [same] using ordered.2

/-- The retained original archive data supply the physical prior, date
regions, event band and fitted sensor roster for the published world mass. -/
theorem ArchiveIntegrals.phase_measure (archive : ArchiveIntegrals) (source : archive.SourceSound)
    (geometry : archive.geometry = true) (separation : archive.datesSeparated = true)
    (world : WorldIntegrals) (used : world ∈ archive.worlds)
    (followup : Bool) (domains : List Region) (run : Integrated)
    (selected : archive.inputs.domains followup = some domains) (reported : world.phase followup = some run)
    (reading : String → (Fin 2 → ℝ) → ℝ) (actual : (Fin 2 → ℝ) → ℝ)
    (measurable : MeasurableSet (targetEvent actual archive.inputs.event))
    (adopted : ∀ d ∈ domains, FittedReadings d world.registered reading)
    (measured : ∀ d ∈ domains, ∀ s ∈ world.registered, s.fitted = true →
      AEMeasurable (reading s.name) ((volume : Measure (Fin 2 → ℝ)).restrict (domain d.rows)))
    (within : ∀ d ∈ domains, ∀ x ∈ domain d.rows, |actual x - world.target.nominal.realValue x| ≤ (world.target.radius : ℝ)) :
    let likelihood := registeredLikelihood world.registered reading
    let event := targetEvent actual archive.inputs.event
    let prior := uniformPrior archive.inputs.prior
    EvidenceEnclosed run.masses
      (∫ x in datedSupport domains, likelihood x ∂prior)
      (∫ x in datedSupport domains, event.indicator likelihood x ∂prior)
      (∫ x in datedSupport domains, eventᶜ.indicator likelihood x ∂prior) := by
  have replayed := source.replayed world used followup domains run selected reported
  obtain ⟨root, accepted, phaseOrder⟩ :=
    archive.phase_geometry source geometry separation world used followup domains run selected reported
  have disjoint := CalibratedPosteriorMeasure.datedSeparation_sound domains archive.inputs.dateCoordinate
    (fun r used => List.all_eq_true.mp accepted r (integrate_records replayed used)) phaseOrder
  exact CalibratedPosteriorMeasure.integrate_uniform_enclosed archive.inputs.prior root domains world.target
    archive.inputs.event world.registered archive.lag replayed accepted (source.contained followup domains selected)
    disjoint reading actual measurable adopted measured within

def Reconstruction.phaseIntegrals (study : Reconstruction) (followup : Bool) :
    Option (List (WorldId × Integrated)) := do
  let archived ← study.archives.mapM fun a =>
    a.worlds.mapM fun world =>
      (world.phase followup).map fun result => ((a.name,world.name),result)
  return archived.flatten

def Reconstruction.worldIds (study : Reconstruction) : List WorldId :=
  study.archives.flatMap fun a => a.worlds.map fun w => (a.name,w.name)

/-- Successful phases replay the same archive/world identifiers in the
same order, even when a held-out restriction deletes all of a world's mass. -/
theorem Reconstruction.phaseIntegrals_ids (study : Reconstruction) (followup : Bool)
    {rows : List (WorldId × Integrated)} (completed : study.phaseIntegrals followup = some rows) :
    rows.map Prod.fst = study.worldIds := by
  unfold Reconstruction.phaseIntegrals at completed
  obtain ⟨grouped, replayed, built⟩ := Option.bind_eq_some_iff.mp completed
  have same : grouped.flatten = rows := Option.some.inj built
  have keys (a : ArchiveIntegrals) (localRows : List (WorldId × Integrated))
      (computed : a.worlds.mapM (fun w => (w.phase followup).map fun r => ((a.name,w.name),r)) = some localRows) :
      localRows.map Prod.fst = a.worlds.map (fun w => (a.name,w.name)) :=
    mapM_projection _ a.worlds computed (fun w => (a.name,w.name)) Prod.fst (by
      intro w row run
      obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp run
      rfl)
  have withinGroups : grouped.map (List.map Prod.fst) =
      study.archives.map (fun a => a.worlds.map (fun w => (a.name,w.name))) :=
    mapM_projection _ study.archives replayed _ _ keys
  rw [← same, List.map_flatten, withinGroups, Reconstruction.worldIds, List.flatMap_def]

theorem Reconstruction.phaseIntegrals_source (study : Reconstruction) (followup : Bool)
    {rows : List (WorldId × Integrated)} (completed : study.phaseIntegrals followup = some rows)
    {row : WorldId × Integrated} (used : row ∈ rows) :
    ∃ a ∈ study.archives, ∃ w ∈ a.worlds, row.1 = (a.name,w.name) ∧ w.phase followup = some row.2 := by
  unfold Reconstruction.phaseIntegrals at completed
  obtain ⟨grouped, compiled, built⟩ := Option.bind_eq_some_iff.mp completed
  have same : grouped.flatten = rows := Option.some.inj built
  rw [← same] at used
  obtain ⟨localRows, group, member⟩ := List.mem_flatten.mp used
  obtain ⟨a, inArchives, fromArchive⟩ := mapM_output (fun a : ArchiveIntegrals =>
    a.worlds.mapM fun w => (w.phase followup).map (fun integrated => ((a.name, w.name), integrated)))
    study.archives compiled group
  obtain ⟨w, inWorlds, fromWorld⟩ := mapM_output
    (fun w : WorldIntegrals => (w.phase followup).map (fun integrated => ((a.name,w.name),integrated)))
    a.worlds fromArchive member
  obtain ⟨run, chosen, rfl⟩ := Option.map_eq_some_iff.mp fromWorld
  exact ⟨a, inArchives, w, inWorlds, rfl, chosen⟩

def Reconstruction.phaseExact (study : Reconstruction) (followup : Bool) : Option Bool := do
  let integrals ← study.phaseIntegrals followup
  return (study.archives.all fun a => a.worlds.all WorldIntegrals.zeroDefect) && integrals.all (fun r => r.2.exact)

theorem Reconstruction.phase_exact_iff (study : Reconstruction) (followup : Bool) :
    study.phaseExact followup = some true ↔
      (∀ archive ∈ study.archives, ∀ w ∈ archive.worlds, w.zeroDefect = true) ∧
      ∃ rows, study.phaseIntegrals followup = some rows ∧ ∀ r ∈ rows, r.2.exact = true := by
  cases hs : study.phaseIntegrals followup with
  | none => simp [Reconstruction.phaseExact,hs]
  | some rows => simp [Reconstruction.phaseExact,hs,List.all_eq_true,Bool.and_eq_true]

#print axioms original_sensor_error
#print axioms integrateStudy_sources
#print axioms integrateStudy_origins
#print axioms physicalDomain_fits
#print axioms ArchiveIntegrals.Original.dated_support_iff
#print axioms reconstructValues_sources
#print axioms reconstructed_calibrated_roster
#print axioms ArchiveIntegrals.phase_measure
#print axioms Reconstruction.phaseIntegrals_source
#print axioms Reconstruction.phaseIntegrals_ids
#print axioms Reconstruction.phase_exact_iff
end SciCert.UQ.StratigraphicPosteriorOriginals
