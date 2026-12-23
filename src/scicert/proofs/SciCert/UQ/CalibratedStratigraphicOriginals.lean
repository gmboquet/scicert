import SciCert.Statistics.StratigraphicOriginals
import SciCert.UQ.CalibratedHistoryOriginals
import SciCert.UQ.CalibratedWorldUnion

/-! Compose calibrated trajectories with the inequalities of each original
dated cell. The archive clock, physical response, calibration input and reading
all use a single assignment to the named physical coordinates. -/
namespace SciCert.UQ.CalibratedStratigraphicOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (Fields)
open AffineFeasibility (Fits Row)
open AffineProjection (Interval)
open ChronologyOriginals (History Cell)
open ChronologyAffineCells (Plane)
open StratigraphicOriginals (ModelBinding StudyScope Phase Coordinate pins? originals bindModel)
open CalibratedHistoryOriginals (World boxPrior)

structure Archive where
  name : String
  binding : ModelBinding
  worlds : List (String × World binding.axes.length)
  cells : List Cell
  events : List ChronologyOriginals.EventAge

private def archive? (files : Fields) (scope : StudyScope) (supports : List (String × String))
    (history : History) (wrapperPin reduction : String) : Option Archive := do
  let wrapper ← files.lookup wrapperPin
  let wrapped ← object? ["format","physical_model","calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? wrapped "format")
  let modelPin ← pins? (← field? wrapped "physical_model")
  let model ← files.lookup modelPin
  let binding ← bindModel model supports scope.calibration scope.deposition scope.targetEvent scope.channelEvents history
  let curves ← object? binding.channels (← field? wrapped "calibrations")
  let curvePins ← binding.channels.mapM fun name => do pins? (← field? curves name)
  let readings ← originals files binding.readings
  let curves ← originals files curvePins.eraseDups
  let request : Value := .object [
    ("format", .string "scicert-calibrated-history-set-request/1"), ("model_digest", .string wrapperPin),
    ("target_id", .string scope.target), ("trajectory_reduction", .string reduction)]
  let worlds ← binding.simulations.mapM fun (name, pin) => do
    let law ← files.lookup pin
    let world ← CalibratedHistoryOriginals.reconstruct wrapper model law request curves readings
      wrapperPin modelPin pin scope.target name binding.axes binding.constraints binding.channels
    return (name, world)
  guard (2 ≤ worlds.length)
  return ⟨history.name, binding, worlds, history.cells, history.events⟩

structure Reconstruction where
  archives : List Archive
  heldout : List String

def reconstructValues (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option Reconstruction := do
  let scope ← StratigraphicOriginals.scope? request chronology dating physics chronologyPin supports released true
  let reduction ← scope.reduction
  let archives ← scope.roster.mapM fun (history, wrapper) => archive? physics scope supports history wrapper reduction
  let first ← archives.head?
  guard (archives.all fun a => decide (a.binding.coordinate = first.binding.coordinate ∧
    a.binding.readings.Perm first.binding.readings))
  return ⟨archives, scope.heldout⟩

def restrict {n} (world : World n) (calibration deposition : Fin n) (rows : List Plane) : World n :=
  { world with restrictions := world.restrictions ++ rows.map (fun r => r.lift calibration deposition) }

theorem fits_rows {n} (rows : List Row) (x : Fin n → ℝ) :
    Fits n rows x ↔ ∀ r ∈ rows, ContinuousForwardOriginals.Satisfies x r := by
  constructor
  · intro h row hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact h i
  · intro h i
    exact h _ (List.get_mem _ _)

theorem restrict_fits_iff {n} (world : World n) (calibration deposition : Fin n)
    (rows : List Plane) (x : Fin n → ℝ) :
    Fits n (restrict world calibration deposition rows).prior x ↔
      Fits n world.prior x ∧ (∀ r ∈ rows, r.Holds (x calibration) (x deposition)) := by
  have append : (restrict world calibration deposition rows).prior =
      world.prior ++ rows.map (fun r => r.lift calibration deposition) := by
    simp [restrict, CalibratedHistoryOriginals.World.prior, boxPrior, List.append_assoc]
  simp only [append, fits_rows, List.forall_mem_append, List.forall_mem_map, ChronologyAffineCells.lifted_plane_iff]

structure CaseKey where
  archive : String
  cell : Nat
  world : String
  deriving DecidableEq

structure CellWorld where
  key : CaseKey
  dimension : Nat
  world : World dimension

def Archive.orderedCases (archive : Archive) (phase : Phase) : List CellWorld :=
  archive.cells.flatMap fun cell => archive.worlds.map fun (name, world) =>
    ⟨⟨archive.name, cell.index, name⟩, archive.binding.axes.length,
      restrict world archive.binding.calibration archive.binding.deposition (phase.rows cell)⟩

def Reconstruction.orderedCases (study : Reconstruction) (phase : Phase) : List CellWorld :=
  study.archives.flatMap (fun archive => archive.orderedCases phase)

def Reconstruction.labelledCells (study : Reconstruction) (phase : Phase) : List StratigraphicOriginals.ArchiveRows :=
  study.archives.map fun archive => ⟨archive.name, archive.cells.map fun c =>
    ⟨c.index, c.fitRows ++ (if phase = .withheld then c.withheldRows else [])⟩⟩

def Reconstruction.modeKinds (study : Reconstruction) : List (String × Bool) :=
  study.archives.map fun archive => (archive.name, archive.worlds.all (fun w => w.2.exact))

private def profile (r : ContinuousForwardOriginals.Response) : List ℚ :=
  [r.ageLower,r.ageUpper,r.reduction,r.structural]

abbrev Dependency := List ℚ × List (String × List ℚ)

private def worldDependencies {n} (world : World n) : Dependency :=
  (profile world.target, (world.channels.map fun c =>
    (c.name, profile c.response ++ [c.calibration.ageBand.1,c.calibration.ageBand.2,
      c.calibration.readingBand.1,c.calibration.readingBand.2,c.calibration.discrepancy])).mergeSort
        (fun a b => a.1 ≤ b.1))

def Reconstruction.dependencies (study : Reconstruction) : List (String × List (String × Dependency)) :=
  study.archives.map fun a => (a.name, a.worlds.map fun (name, world) => (name, worldDependencies world))

def orderedCases (study : Option Reconstruction) (phase : Phase) : List CellWorld :=
  (study.map (·.orderedCases phase)).getD []

def atIndex (study : Option Reconstruction) (phase : Phase) (index : Nat) : Option CellWorld :=
  (orderedCases study phase)[index]?

def PhaseConditioned : Phase → Bool
  | .prior => false
  | _ => true

def CellWorld.realizable (entry : CellWorld) (phase : Phase) (target : ℝ) : Prop :=
  entry.world.realizable (PhaseConditioned phase) target

def candidate (entry : Option CellWorld) (phase : Phase) (target : ℝ) : Prop :=
  ∃ w, entry = some w ∧ w.realizable phase target

def possible (study : Option Reconstruction) (phase : Phase) (target : ℝ) : Prop :=
  ∃ w ∈ orderedCases study phase, w.realizable phase target

/-- The names and ranges are subsequently checked against the ordered original
registry and each case's independently checked projection. -/
def indexedPlan {α : Type} (cases : List α) (fits : α → ℝ → Prop) (entries : List (String × List Interval)) :
    List CalibratedWorldUnion.World :=
  List.ofFn fun i : Fin entries.length =>
    ⟨entries[i.val].1, fun y => ∃ w, cases[i.val]? = some w ∧ fits w y, entries[i.val].2⟩

theorem indexed_plan_complete {α : Type} (cases : List α) (fits : α → ℝ → Prop) (entries : List (String × List Interval))
    (h : cases.length = entries.length) (target : ℝ) :
    CalibratedWorldUnion.possible (indexedPlan cases fits entries) target ↔ ∃ w ∈ cases, fits w target := by
  constructor
  · rintro ⟨entry, member, hw⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    obtain ⟨w, lookup, sees⟩ := hw
    obtain ⟨j, same⟩ := List.getElem?_eq_some_iff.mp lookup
    exact ⟨w, same ▸ List.get_mem cases ⟨i.val, j⟩, sees⟩
  · rintro ⟨w, member, goal⟩
    obtain ⟨i, same⟩ := List.mem_iff_get.mp member
    let j : Fin entries.length := ⟨i.val, h ▸ i.isLt⟩
    refine ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, w, ?_, goal⟩
    change cases[i.val]? = some w
    exact List.getElem?_eq_some_iff.mpr ⟨i.isLt, same⟩

def plan (study : Option Reconstruction) (phase : Phase) (entries : List (String × List Interval)) :=
  indexedPlan (orderedCases study phase) (fun w => w.realizable phase) entries

theorem plan_complete (study : Option Reconstruction) (phase : Phase) (entries : List (String × List Interval))
    (h : (orderedCases study phase).length = entries.length) (target : ℝ) :
    CalibratedWorldUnion.possible (plan study phase entries) target ↔ possible study phase target :=
  indexed_plan_complete _ _ _ h target

#print axioms restrict_fits_iff
#print axioms plan_complete
end SciCert.UQ.CalibratedStratigraphicOriginals
