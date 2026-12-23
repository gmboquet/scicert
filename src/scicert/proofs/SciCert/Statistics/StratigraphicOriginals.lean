import SciCert.Statistics.ChronologyOriginals

/-! Composition of reconstructed dated controls, original physical trajectories
and proxy readings. The host computes the content-addressed identities,
including the support addresses of recovered event locations. -/
namespace SciCert.Statistics.StratigraphicOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineMeasurementOriginals (Fields Document read readFiles readFiles_sound label?)
open ContinuousForwardOriginals (CheckedStudy Form Projection ProjectedWorld referencePossible projectedPossible)
open ChronologyOriginals (Cell EventAge History)
open ChronologyAffineCells (Plane)

def pins? (value : Value) : Option String := do
  let .string pin := value | none
  guard (Measures.digestSyntax pin)
  return pin

private def names? : Value → Option (List String)
  | .object fields => some ((fields.map Prod.fst).mergeSort (fun a b => a ≤ b))
  | _ => none

def originals (files : Fields) (pins : List String) : Option Fields :=
  pins.mapM fun pin => do return (pin, ← files.lookup pin)

def timeDatum : String := "sha256:ac480b2c06c1c20c2c3dcf7782c81fbee1bd1910b015e9733a95fe61253dabfb"

def eventClock (event : EventAge) (deposition : String) (axes : List String) : Form :=
  ⟨-31557600 * event.yearsBP.1,
   axes.map fun name => if name = deposition then -31557600 * event.yearsBP.2 else 0⟩

private def bindProbe (probe : Value) (events : List EventAge) (supports : List (String × String))
    (deposition : String) (axes : List String) (name : String) : Option Unit := do
  let event ← events.find? (fun e => e.location.name == name)
  let support ← supports.lookup name
  let .object fields := probe | none
  literal? timeDatum (← field? fields "time_datum")
  literal? support (← field? fields "support")
  let original ← ContinuousForwardOriginals.form? axes (← field? fields "age")
  guard (original = eventClock event deposition axes)

structure Coordinate where
  meaning : String
  displayUnit : String
  chart : Measures.Unit
  deriving DecidableEq

private def coordinate? (value : Value) : Option Coordinate := do
  let coord ← object? ["canonical_meaning","display_unit","chart"] value
  let meaning ← label? (← field? coord "canonical_meaning")
  let displayUnit ← label? (← field? coord "display_unit")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  return ⟨meaning, displayUnit, chart⟩

private def axisIndex (name : String) (axes : List String) : Option (Fin axes.length) := do
  let i ← axes.findIdx? (· == name)
  if valid : i < axes.length then some ⟨i, valid⟩ else none

structure ArchiveStudy where
  name : String
  model : String
  coordinate : Coordinate
  readings : List String
  laws : List String
  axes : List String
  calibration : Fin axes.length
  deposition : Fin axes.length
  physical : CheckedStudy axes.length
  cells : List Cell

structure ModelBinding where
  coordinate : Coordinate
  axes : List String
  calibration : Fin axes.length
  deposition : Fin axes.length
  constraints : List String
  channels : List String
  readings : List String
  simulations : List (String × String)

def bindModel (model : Value) (supports : List (String × String))
    (calibration deposition targetEvent : String) (channelEvents : Value) (history : History) :
    Option ModelBinding := do
  let .object fields := model | none
  let coordinate ← coordinate? (← field? fields "target_coordinate")
  let axes ← names? (← field? fields "nuisance_bounds")
  let calibrationIdx ← axisIndex calibration axes
  let depositionIdx ← axisIndex deposition axes
  let priorNames ← names? (← field? fields "nuisance_constraints")
  let channelRoster ← field? fields "channels"
  let worldRoster ← field? fields "worlds"
  let channels ← names? channelRoster
  let worlds ← names? worldRoster
  let channelRows ← object? channels channelRoster
  let worldRows ← object? worlds worldRoster
  let eventRows ← object? channels channelEvents
  let probes ← object? ["target","channels"] (← field? fields "probes")
  let channelProbes ← object? channels (← field? probes "channels")
  bindProbe (← field? probes "target") history.events supports deposition axes targetEvent
  for name in channels do
    let .string event ← field? eventRows name | none
    bindProbe (← field? channelProbes name) history.events supports deposition axes event
  let readings ← channels.mapM fun name => do
    let row ← object? ["quantity","support","unit","source"] (← field? channelRows name)
    pins? (← field? row "source")
  let simulations ← worlds.mapM fun name => do
    let row ← object? ["dynamics"] (← field? worldRows name)
    return (name, ← pins? (← field? row "dynamics"))
  return ⟨coordinate, axes, calibrationIdx, depositionIdx, priorNames, channels, readings, simulations⟩

private def modelStudy? (files : Fields) (supports : List (String × String))
    (calibration deposition modelPin target targetEvent : String) (channelEvents : Value) (history : History) :
    Option ArchiveStudy := do
  let model ← files.lookup modelPin
  let binding ← bindModel model supports calibration deposition targetEvent channelEvents history
  let laws := (binding.simulations.map Prod.snd).eraseDups
  let request : Value := .object [
    ("format", .string "scicert-joint-identification-request/1"),
    ("model_digest", .string modelPin), ("target_id", .string target)]
  let recovered ← ContinuousForwardOriginals.reconstructStudy model (← originals files binding.readings)
    (← originals files laws) request modelPin target binding.axes binding.constraints binding.channels
    (binding.simulations.map Prod.fst)
  return ⟨history.name, modelPin, binding.coordinate, binding.readings, laws, binding.axes,
    binding.calibration, binding.deposition, recovered, history.cells⟩

structure Reconstruction where
  archives : List ArchiveStudy
  heldout : List String

def requestedHeldout (q : Fields) : Option (List String) :=
  match q.lookup "heldout_controls" with
  | none => some []
  | some value => do
    let names ← array? label? value
    guard (!names.isEmpty)
    return names

private def roster? (q : Fields) (files : Fields) (histories : List History) (multi : Bool) :
    Option (List (History × String)) := do
  if multi then
    let pin ← pins? (← field? q "models")
    let doc ← object? ["format","models"] (← files.lookup pin)
    literal? "scicert-stratigraphic-history-models/1" (← field? doc "format")
    let sorted := histories.mergeSort (fun a b => a.name ≤ b.name)
    let map ← object? (sorted.map History.name) (← field? doc "models")
    sorted.mapM fun h => do return (h, ← pins? (← field? map h.name))
  else
    let .string name ← field? q "archive_history" | none
    let history ← histories.find? (fun h => h.name == name)
    let model ← pins? (← field? q "model")
    return [(history, model)]

structure StudyScope where
  target : String
  targetEvent : String
  channelEvents : Value
  reduction : Option String
  calibration : String
  deposition : String
  roster : List (History × String)
  heldout : List String

/-- Decode the adopted request and link its complete chronology and original model roster. -/
def scope? (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String))
    (calibrated : Bool) (coupled : Bool := false) : Option StudyScope := do
  let .object fields := request | none
  let .string format ← field? fields "format" | none
  let version := if coupled then "/4" else if calibrated then "/3" else "/2"
  let multi := format == "scicert-stratigraphic-history-set-request" ++ version ||
    (coupled && format == "scicert-stratigraphic-history-set-request/5")
  guard (multi || format == "scicert-stratigraphic-identification-request" ++ version ||
    (coupled && format == "scicert-stratigraphic-identification-request/5"))
  let selection := if multi then
      if (fields.lookup "heldout_controls").isSome then ["models","heldout_controls"] else ["models"]
    else ["model","archive_history"]
  let extra := if coupled then selection ++ ["steps"] else if calibrated then selection ++ ["trajectory_reduction"]
    else selection
  let bounds := coupled && (format == "scicert-stratigraphic-history-set-request/5" ||
    format == "scicert-stratigraphic-identification-request/5")
  let extra := if bounds && (fields.lookup "reading_conflict").isSome then extra ++ ["reading_conflict"] else extra
  let extra := if bounds && multi && (fields.lookup "heldout_discrimination").isSome then
    extra ++ ["heldout_discrimination"] else extra
  let q ← object? (["format","chronology","target_event","target_id","channel_events"] ++ extra) request
  let pin ← pins? (← field? q "chronology")
  guard (pin = chronologyPin)
  let target ← label? (← field? q "target_id")
  let .string targetEvent ← field? q "target_event" | none
  if coupled then
    let steps ← natural? 4096 (← field? q "steps")
    guard (0 < steps)
  let reduction ← if calibrated && !coupled then do
      let .string name ← field? q "trajectory_reduction" | none
      guard (["drop-quadratic-from-origin/v1", "centered-affine-on-age-support/v1"].contains name)
      pure (some name)
    else pure none
  let selected ← requestedHeldout q
  guard (released.isNone || (multi && selected.isEmpty))
  let recovered ← ChronologyOriginals.reconstructValues chronology dating selected released
  let heldout := (released.map (fun c => [c.1])).getD selected
  let scopes ← roster? q physics recovered.histories multi
  let names := supports.map Prod.fst
  let firstHistory ← recovered.histories.head?
  guard (names.Nodup ∧ names.Perm (firstHistory.events.map (fun e => e.location.name)))
  guard (supports.all (fun (_, support) => Measures.digestSyntax support))
  guard ((physics.map Prod.fst).Nodup)
  let events ← field? q "channel_events"
  return ⟨target, targetEvent, events, reduction, recovered.calibration, recovered.deposition, scopes, heldout⟩

/-- Reconstruct the entire adopted archive roster and bind each original
physical probe to the corresponding reconstructed event clock. -/
def reconstructValues (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option Reconstruction := do
  let scope ← scope? request chronology dating physics chronologyPin supports released false
  let archives ← scope.roster.mapM fun (history, model) =>
    modelStudy? physics supports scope.calibration scope.deposition model scope.target scope.targetEvent
      scope.channelEvents history
  let first ← archives.head?
  guard (archives.all fun s => decide (s.coordinate = first.coordinate ∧ s.readings.Perm first.readings))
  return ⟨archives, scope.heldout⟩

inductive Phase where
  | prior | conditioned | withheld
  deriving DecidableEq

private def Phase.physicalPrior : Phase → Bool
  | .prior => true
  | _ => false

def Phase.rows (phase : Phase) (cell : Cell) : List Plane :=
  (cell.fitRows ++ (if phase = .withheld then cell.withheldRows else [])).map Prod.snd

def ArchiveStudy.projection (study : ArchiveStudy) (phase : Phase) (cell : Cell) : Projection :=
  ChronologyAffineCells.cellProjection study.physical study.calibration study.deposition (phase.rows cell)

def ArchiveStudy.reference (study : ArchiveStudy) (phase : Phase) (cell : Cell) (target : ℝ) : Prop :=
  referencePossible phase.physicalPrior target (some
    (ChronologyAffineCells.restrict study.physical study.calibration study.deposition (phase.rows cell)))

def targetPossible (study : Reconstruction) (phase : Phase) (target : ℝ) : Prop :=
  ∃ a ∈ study.archives, ∃ c ∈ a.cells, a.reference phase c target

def projectedTarget (study : Reconstruction) (phase : Phase) (target : ℝ) : Prop :=
  ∃ a ∈ study.archives, ∃ c ∈ a.cells,
    projectedPossible (n := a.axes.length) phase.physicalPrior target (some (a.projection phase c))

def Reconstruction.allExact (study : Reconstruction) : Bool :=
  study.archives.all fun a => a.physical.allExact

theorem target_projection_encloses (study : Reconstruction) (phase : Phase) (target : ℝ) :
    targetPossible study phase target → projectedTarget study phase target := by
  rintro ⟨a, ha, c, hc, fit⟩
  exact ⟨a, ha, c, hc, ChronologyAffineCells.cell_enclosure a.physical a.calibration a.deposition
    (phase.rows c) phase.physicalPrior target fit⟩

theorem exact_target_projection_iff (study : Reconstruction) (phase : Phase) (target : ℝ)
    (h : study.allExact = true) :
    targetPossible study phase target ↔ projectedTarget study phase target := by
  refine ⟨target_projection_encloses study phase target, ?_⟩
  rintro ⟨a, ha, c, hc, projected⟩
  have hArchive : a.physical.allExact = true := List.all_eq_true.mp h a ha
  exact ⟨a, ha, c, hc, (ChronologyAffineCells.exact_cell_iff a.physical a.calibration a.deposition
    (phase.rows c) phase.physicalPrior target hArchive).mpr projected⟩

/-- A common format for endpoint and contradiction certificates across modes
whose physical nuisance domains have different dimensions. -/
structure System where
  dimension : Nat
  objective : ℚ × List ℚ
  rows : List AffineFeasibility.Row
  deriving DecidableEq

def System.attains (system : System) (target : ℝ) : Prop :=
  ContinuousForwardOriginals.worldAttains (n := system.dimension) target (system.objective, system.rows)

private def worldsFor (prior : Bool) (projection : Projection) : List ProjectedWorld :=
  if prior then projection.2.map (fun w => (w.1, projection.1)) else projection.2

private theorem worlds_for_iff {n : Nat} (prior : Bool) (projection : Projection) (target : ℝ) :
    projectedPossible (n := n) prior target (some projection) ↔
      ∃ w ∈ worldsFor prior projection, ContinuousForwardOriginals.worldAttains (n := n + 1) target w := by
  rcases projection with ⟨rows, worlds⟩
  cases prior <;> simp [projectedPossible, worldsFor, ContinuousForwardOriginals.attained_iff]

def ArchiveStudy.systems (study : ArchiveStudy) (phase : Phase) : List System :=
  study.cells.flatMap fun cell =>
    (worldsFor phase.physicalPrior (study.projection phase cell)).map fun w =>
      ⟨study.axes.length + 1, w.1, w.2⟩

def Reconstruction.systems (study : Reconstruction) (phase : Phase) : List System :=
  study.archives.flatMap (fun a => a.systems phase)

def Reconstruction.archiveSystems (study : Reconstruction) (phase : Phase) : List (String × List System) :=
  study.archives.map (fun a => (a.name, a.systems phase))

def Reconstruction.modeDependencies (study : Reconstruction) :
    List (String × List (ContinuousForwardOriginals.Response × List ContinuousForwardOriginals.Response)) :=
  study.archives.map (fun a => (a.name, a.physical.summary.details))

theorem projected_target_iff_systems (study : Reconstruction) (phase : Phase) (target : ℝ) :
    projectedTarget study phase target ↔ ∃ system ∈ study.systems phase, system.attains target := by
  constructor
  · rintro ⟨a, ha, cell, hc, fit⟩
    obtain ⟨w, hw, hFit⟩ := (worlds_for_iff phase.physicalPrior (a.projection phase cell) target).mp fit
    refine ⟨⟨a.axes.length + 1, w.1, w.2⟩, ?_, hFit⟩
    simp only [Reconstruction.systems, ArchiveStudy.systems, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, cell, hc, w, hw, rfl⟩
  · rintro ⟨system, member, fit⟩
    simp only [Reconstruction.systems, ArchiveStudy.systems, List.mem_flatMap, List.mem_map] at member
    obtain ⟨a, ha, cell, hc, w, hw, identity⟩ := member
    subst system
    exact ⟨a, ha, cell, hc, (worlds_for_iff phase.physicalPrior (a.projection phase cell) target).mpr ⟨w, hw, fit⟩⟩

def systemsCover (target : ℝ) : List System → Prop
  | [] => False
  | s :: rest => s.attains target ∨ systemsCover target rest

private theorem systems_cover_iff (target : ℝ) (systems : List System) :
    systemsCover target systems ↔ ∃ s ∈ systems, s.attains target := by
  induction systems with
  | nil => simp [systemsCover]
  | cons s ss ih => simp [systemsCover, ih]

def possible (study : Option Reconstruction) (phase : Phase) (target : ℝ) : Prop :=
  match study with
  | none => False
  | some s => targetPossible s phase target

theorem possible_enclosed (study : Option Reconstruction) (phase : Phase) (target : ℝ) :
    possible study phase target → systemsCover target ((study.map (·.systems phase)).getD []) := by
  cases study with
  | none => exact False.elim
  | some s =>
    intro fit
    exact (systems_cover_iff target (s.systems phase)).mpr
      ((projected_target_iff_systems s phase target).mp (target_projection_encloses s phase target fit))

theorem exact_possible_iff (study : Option Reconstruction) (phase : Phase) (target : ℝ)
    (h : study.map Reconstruction.allExact = some true) :
    possible study phase target ↔ systemsCover target ((study.map (·.systems phase)).getD []) := by
  cases study with
  | none => simp [possible, systemsCover]
  | some s =>
    have hExact : s.allExact = true := Option.some.inj h
    exact (exact_target_projection_iff s phase target hExact).trans
      ((projected_target_iff_systems s phase target).trans (systems_cover_iff target (s.systems phase)).symm)

structure CellRows where
  index : Nat
  labels : List ChronologyOriginals.LabelledPlane
  deriving DecidableEq

structure ArchiveRows where
  name : String
  cells : List CellRows
  deriving DecidableEq

def Reconstruction.labelledCells (study : Reconstruction) (phase : Phase) : List ArchiveRows :=
  study.archives.map fun a => ⟨a.name, a.cells.map fun c =>
    ⟨c.index, c.fitRows ++ (if phase = .withheld then c.withheldRows else [])⟩⟩

def Reconstruction.modeKinds (study : Reconstruction) : List (String × Bool) :=
  study.archives.map (fun a => (a.name, a.physical.allExact))

def reconstruct (request chronology : List UInt8) (dating physics : List (String × List UInt8))
    (chronologyPin : String) (supports : List (String × String))
    (released : Option (String × String)) : Option Reconstruction := do
  reconstructValues (← read request) (← read chronology) (← readFiles dating) (← readFiles physics)
    chronologyPin supports released

private theorem document_of_read {bytes value} (h : read bytes = some value) : Document bytes value := by
  obtain ⟨parsed, doc, adm, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc, adm⟩

theorem reconstruct_sound {request chronology dating physics pin supports released result}
    (h : reconstruct request chronology dating physics pin supports released = some result) :
    ∃ r c ds ps, Document request r ∧ Document chronology c ∧
      List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) => b.1 = v.1 ∧ Document b.2 v.2) dating ds ∧
      List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) => b.1 = v.1 ∧ Document b.2 v.2) physics ps ∧
      reconstructValues r c ds ps pin supports released = some result := by
  cases hr : read request <;> simp [reconstruct, hr] at h
  rename_i r
  cases hc : read chronology <;> simp [hc] at h
  rename_i c
  cases hd : readFiles dating <;> simp [hd] at h
  rename_i ds
  cases hp : readFiles physics <;> simp [hp] at h
  rename_i ps
  exact ⟨r, c, ds, ps, document_of_read hr, document_of_read hc, readFiles_sound hd, readFiles_sound hp, h⟩

#print axioms reconstruct_sound
#print axioms target_projection_encloses
#print axioms exact_target_projection_iff
#print axioms projected_target_iff_systems
#print axioms possible_enclosed
#print axioms exact_possible_iff
end SciCert.Statistics.StratigraphicOriginals
