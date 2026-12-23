import SciCert.UQ.CalibratedStratigraphicOriginals
import SciCert.UQ.CoupledHistoryOriginals

/-! Condition an original coupled ODE history on its archive's dating controls.
Dating and proxy readings use the same nuisance assignment, and all physical
probes use the same solution of the original vector equation. -/
namespace SciCert.UQ.CoupledStratigraphicOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (Fields)
open AffineFeasibility (Fits)
open AffineProjection (Interval covers)
open ChronologyOriginals (History Cell)
open ChronologyAffineCells (Plane)
open StratigraphicOriginals (ModelBinding StudyScope Phase pins? originals bindModel)
open CoupledHistoryOriginals (World)

abbrev CaseKey := CalibratedStratigraphicOriginals.CaseKey
abbrev PhaseConditioned := CalibratedStratigraphicOriginals.PhaseConditioned
abbrev Dependency := CalibratedStratigraphicOriginals.Dependency

structure Archive where
  name : String
  binding : ModelBinding
  worlds : List (String × World binding.axes.length)
  cells : List Cell
  events : List ChronologyOriginals.EventAge

private def archive? (files : Fields) (scope : StudyScope) (supports : List (String × String))
    (history : History) (wrapperPin : String) (steps : Nat) : Option Archive := do
  let wrapper ← files.lookup wrapperPin
  let wrapped ← object? ["format","physical_model","calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? wrapped "format")
  let modelPin ← pins? (← field? wrapped "physical_model")
  let model ← files.lookup modelPin
  let binding ← bindModel model supports scope.calibration scope.deposition scope.targetEvent scope.channelEvents history
  let curveRoster ← object? binding.channels (← field? wrapped "calibrations")
  let pins ← binding.channels.mapM fun name => do pins? (← field? curveRoster name)
  let curves ← originals files pins.eraseDups
  let readings ← originals files binding.readings
  let request := Value.object [("format",.string "scicert-coupled-history-set-request/1"),
    ("model_digest",.string wrapperPin),("target_id",.string scope.target),("steps",.integer (steps : Int))]
  let worlds ← binding.simulations.mapM fun (name,pin) => do
    let law ← files.lookup pin
    let world ← CoupledHistoryOriginals.reconstruct wrapper model law request curves readings
      wrapperPin modelPin pin scope.target name binding.axes binding.constraints binding.channels
    return (name,world)
  guard (2 ≤ worlds.length)
  return ⟨history.name,binding,worlds,history.cells,history.events⟩

structure Reconstruction where
  archives : List Archive
  heldout : List String
  steps : Nat

def reconstructValues (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) : Option Reconstruction := do
  let scope ← StratigraphicOriginals.scope? request chronology dating physics chronologyPin supports released true true
  let .object fields := request | none
  let steps ← natural? 4096 (← field? fields "steps")
  let archives ← scope.roster.mapM fun (history,pin) => archive? physics scope supports history pin steps
  let first ← archives.head?
  guard (archives.all fun a => decide (a.binding.coordinate = first.binding.coordinate ∧
    a.binding.readings.Perm first.binding.readings))
  return ⟨archives,scope.heldout,steps⟩

def restrict {n} (world : World n) (calibration deposition : Fin n) (rows : List Plane) : World n :=
  { world with restrictions := world.restrictions ++ rows.map (fun r => r.lift calibration deposition) }

theorem restrict_fits_iff {n} (world : World n) (calibration deposition : Fin n)
    (rows : List Plane) (z : Fin n → ℝ) :
    Fits n (restrict world calibration deposition rows).prior z ↔
      Fits n world.prior z ∧ ∀ r ∈ rows, r.Holds (z calibration) (z deposition) := by
  have append : (restrict world calibration deposition rows).prior =
      world.prior ++ rows.map (fun r => r.lift calibration deposition) := by
    simp [restrict,World.prior,CalibratedHistoryOriginals.boxPrior,List.append_assoc]
  simp only [append,CalibratedStratigraphicOriginals.fits_rows,List.forall_mem_append,
    List.forall_mem_map,ChronologyAffineCells.lifted_plane_iff]

theorem restrict_realizableAt_iff {n} (world : World n) (calibration deposition : Fin n)
    (rows : List Plane) (conditioned : Bool) (z : Fin n → ℝ) (Y : ℝ → Fin world.states.length → ℝ) (y : ℝ) :
    (restrict world calibration deposition rows).realizableAt conditioned z Y y ↔
      world.realizableAt conditioned z Y y ∧ ∀ r ∈ rows, r.Holds (z calibration) (z deposition) := by
  constructor
  · rintro ⟨prior,flow,channels,target⟩
    obtain ⟨old,dates⟩ := (restrict_fits_iff world calibration deposition rows z).mp prior
    exact ⟨⟨old,flow,channels,target⟩,dates⟩
  · rintro ⟨⟨old,flow,channels,target⟩,dates⟩
    exact ⟨(restrict_fits_iff world calibration deposition rows z).mpr ⟨old,dates⟩,flow,channels,target⟩

/-- Realizability retains both the original physical target evaluation and every
original dated row at the very coordinates used by the trajectory and probes. -/
def datedPossible {n} (world : World n) (calibration deposition : Fin n) (phase : Phase) (cell : Cell) (y : ℝ) : Prop :=
  ∃ z Y, world.realizableAt (PhaseConditioned phase) z Y y ∧
    ∀ r ∈ phase.rows cell, r.Holds (z calibration) (z deposition)

theorem fitted_heldout_rows_iff (phase : Phase) (cell : Cell) (x y : ℝ) :
    (∀ r ∈ phase.rows cell, r.Holds x y) ↔
      (∀ p ∈ cell.fitRows, p.2.Holds x y) ∧
        (phase = .withheld → ∀ p ∈ cell.withheldRows, p.2.Holds x y) := by
  cases phase <;> simp only [Phase.rows,List.forall_mem_append,List.forall_mem_map] <;> simp

theorem original_date_band {phase : Phase} {cell : Cell} (date : ChronologyAffineCells.DateBand)
    (original : ∀ r ∈ date.rows, r ∈ phase.rows cell) (x y : ℝ)
    (fits : ∀ r ∈ phase.rows cell, r.Holds x y) :
    (date.lower : ℝ) ≤ date.reading x y ∧ date.reading x y ≤ (date.upper : ℝ) :=
  (ChronologyAffineCells.date_rows_iff date x y).mp (fun r hr => fits r (original r hr))

theorem cell_iff {n} (world : World n) (calibration deposition : Fin n)
    (phase : Phase) (cell : Cell) (y : ℝ) :
    (restrict world calibration deposition (phase.rows cell)).realizable (PhaseConditioned phase) y ↔
      datedPossible world calibration deposition phase cell y := by
  constructor
  · rintro ⟨z,Y,h⟩
    exact ⟨z,Y,(restrict_realizableAt_iff world calibration deposition _ _ z Y y).mp h⟩
  · rintro ⟨z,Y,h⟩
    exact ⟨z,Y,(restrict_realizableAt_iff world calibration deposition _ _ z Y y).mpr h⟩

theorem cell_encloses {n} (world : World n) (calibration deposition : Fin n)
    (phase : Phase) (cell : Cell) (tree : CalibratedProjection.Tree) (bands : List Interval)
    (checked : (restrict world calibration deposition (phase.rows cell)).project (PhaseConditioned phase) tree = some bands)
    (y : ℝ) : datedPossible world calibration deposition phase cell y → covers y bands := by
  intro h
  exact (restrict world calibration deposition (phase.rows cell)).enclosed (PhaseConditioned phase) tree bands checked y
    ((cell_iff world calibration deposition phase cell y).mpr h)

theorem cell_exact {n} (world : World n) (calibration deposition : Fin n)
    (phase : Phase) (cell : Cell) (tree : CalibratedProjection.Tree) (bands : List Interval)
    (checked : (restrict world calibration deposition (phase.rows cell)).project (PhaseConditioned phase) tree = some bands)
    (exactWorld : world.exact = true) (y : ℝ) :
    datedPossible world calibration deposition phase cell y ↔ covers y bands :=
  (cell_iff world calibration deposition phase cell y).symm.trans
    ((restrict world calibration deposition (phase.rows cell)).exact_range (PhaseConditioned phase) tree bands checked exactWorld y)

structure CellWorld where
  key : CaseKey
  dimension : Nat
  world : World dimension

def Archive.orderedCases (archive : Archive) (phase : Phase) : List CellWorld :=
  archive.cells.flatMap fun cell => archive.worlds.map fun (name,world) =>
    ⟨⟨archive.name,cell.index,name⟩,archive.binding.axes.length,
      restrict world archive.binding.calibration archive.binding.deposition (phase.rows cell)⟩

def Reconstruction.orderedCases (s : Reconstruction) (phase : Phase) : List CellWorld :=
  s.archives.flatMap (fun a => a.orderedCases phase)

def Reconstruction.labelledCells (s : Reconstruction) (phase : Phase) : List StratigraphicOriginals.ArchiveRows :=
  s.archives.map fun a => ⟨a.name,a.cells.map fun c =>
    ⟨c.index,c.fitRows ++ (if phase = .withheld then c.withheldRows else [])⟩⟩

def Reconstruction.modeKinds (s : Reconstruction) : List (String × Bool) :=
  s.archives.map fun a => (a.name,a.worlds.all (fun w => w.2.exact))

private def profile (r : ContinuousForwardOriginals.Response) : List ℚ :=
  [r.ageLower,r.ageUpper,r.reduction,r.structural]

private def worldDependencies {n} (world : World n) : Dependency :=
  (profile world.target,(world.channels.map fun c =>
    (c.name,profile c.response ++ [c.calibration.ageBand.1,c.calibration.ageBand.2,
      c.calibration.readingBand.1,c.calibration.readingBand.2,c.calibration.discrepancy])).mergeSort
        (fun a b => a.1 ≤ b.1))

def Reconstruction.dependencies (s : Reconstruction) : List (String × List (String × Dependency)) :=
  s.archives.map fun a => (a.name,a.worlds.map fun (name,w) => (name,worldDependencies w))

def orderedCases (study : Option Reconstruction) (phase : Phase) : List CellWorld :=
  (study.map (·.orderedCases phase)).getD []

def atIndex (study : Option Reconstruction) (phase : Phase) (index : Nat) : Option CellWorld :=
  (orderedCases study phase)[index]?

def CellWorld.realizable (entry : CellWorld) (phase : Phase) (y : ℝ) : Prop :=
  entry.world.realizable (PhaseConditioned phase) y

def candidate (entry : Option CellWorld) (phase : Phase) (y : ℝ) : Prop :=
  ∃ w, entry = some w ∧ w.realizable phase y

def possible (study : Option Reconstruction) (phase : Phase) (y : ℝ) : Prop :=
  ∃ w ∈ orderedCases study phase, w.realizable phase y

def originalPossible (study : Option Reconstruction) (phase : Phase) (y : ℝ) : Prop :=
  ∃ s, study = some s ∧ ∃ archive ∈ s.archives, ∃ cell ∈ archive.cells,
    ∃ named ∈ archive.worlds, datedPossible named.2 archive.binding.calibration archive.binding.deposition phase cell y

theorem possible_original_iff (study : Option Reconstruction) (phase : Phase) (y : ℝ) :
    possible study phase y ↔ originalPossible study phase y := by
  cases study with
  | none => simp [possible,orderedCases,originalPossible]
  | some s =>
    constructor
    · rintro ⟨entry,member,fit⟩
      change entry ∈ s.archives.flatMap (fun a => a.orderedCases phase) at member
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp member
      obtain ⟨cell,hc,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨⟨name,w⟩,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨s,rfl,a,ha,cell,hc,(name,w),hw,(cell_iff w _ _ phase cell y).mp fit⟩
    · rintro ⟨s',eq,a,ha,cell,hc,⟨name,w⟩,hw,fit⟩
      cases Option.some.inj eq
      refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨cell,hc,List.mem_map.mpr ⟨(name,w),hw,rfl⟩⟩⟩,?_⟩
      exact (cell_iff w _ _ phase cell y).mpr fit

theorem withheld_implies_fitted (study : Option Reconstruction) (y : ℝ) :
    originalPossible study .withheld y → originalPossible study .conditioned y := by
  rintro ⟨s,hs,a,ha,cell,hc,named,hw,z,Y,h,rows⟩
  refine ⟨s,hs,a,ha,cell,hc,named,hw,z,Y,h,?_⟩
  intro r hr
  apply rows
  have append : Phase.rows .withheld cell = Phase.rows .conditioned cell ++ cell.withheldRows.map Prod.snd := by
    simp [Phase.rows]
  rw [append]
  exact List.mem_append_left _ hr

def plan (study : Option Reconstruction) (phase : Phase) (entries : List (String × List Interval)) :=
  CalibratedStratigraphicOriginals.indexedPlan (orderedCases study phase) (fun w => w.realizable phase) entries

theorem plan_complete (study : Option Reconstruction) (phase : Phase) (entries : List (String × List Interval))
    (h : (orderedCases study phase).length = entries.length) (y : ℝ) :
    CalibratedWorldUnion.possible (plan study phase entries) y ↔ possible study phase y :=
  CalibratedStratigraphicOriginals.indexed_plan_complete _ _ _ h y

#print axioms restrict_fits_iff
#print axioms restrict_realizableAt_iff
#print axioms fitted_heldout_rows_iff
#print axioms original_date_band
#print axioms cell_iff
#print axioms cell_encloses
#print axioms cell_exact
#print axioms possible_original_iff
#print axioms withheld_implies_fitted
#print axioms plan_complete
end SciCert.UQ.CoupledStratigraphicOriginals
