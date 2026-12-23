import SciCert.Statistics.StagedContinuousForecast
import SciCert.Statistics.StagedContinuousPublicDetails

/-! Replay the prospective age and forcing witnesses over the original
fitted cells, keeping the instrument and its forecast separate from fit. -/
namespace SciCert.Statistics.StagedContinuousForecastReplay

open SciCert.Wire SciCert.Wire.Fields
open AffineFeasibility (entry)
open StagedContinuousOriginals (Stage Trajectory)
open StagedContinuousStudy (Band NamedRow PlannedProbe Roster World)
open StagedContinuousCell (Support ageRows)
open StagedContinuousCoordinates (RowIndependent value_with_remainder)
open StagedContinuousPhases (FitsNamed choices choices_cover fits_named_iff leaf_covers)
open StagedContinuousProjection (Attains Projection projection_iff readProjection readSupport)
open StagedContinuousPhysical (FitsReading)
open StagedContinuousAttainment (fitted_coordinates)
open StagedContinuousForecast (Branch CanRead branch_encloses)
open StagedContinuousPublicDetails (band?)
open StagedContinuousTrace (CheckedLeaf WorldTrace)

private def requireProof (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

def admissible (t : Trajectory) (instrument : PlannedProbe) (age : Band) : Band :=
  (max (max age.1 instrument.age.1) t.start, min (min age.2 instrument.age.2) t.finish)

def phaseWindow (window : Band) (stage : Stage) : Band :=
  (max window.1 stage.start, min window.2 stage.finish)

def eligible (t : Trajectory) (window : Band) : List Stage :=
  if window.1 ≤ window.2 then choices t window else []

private theorem admitted_covers (t : Trajectory) (instrument : PlannedProbe) (fitted : Band)
    {x : Fin t.dimension → ℝ} {y : ℝ} (reading : CanRead t instrument x y)
    (fittedAge : (fitted.1 : ℝ) ≤ instrument.probe.age.value x ∧
      instrument.probe.age.value x ≤ (fitted.2 : ℝ)) :
    ∃ stage ∈ eligible t (admissible t instrument fitted),
      ((phaseWindow (admissible t instrument fitted) stage).1 : ℝ) ≤ instrument.probe.age.value x ∧
      instrument.probe.age.value x ≤ ((phaseWindow (admissible t instrument fitted) stage).2 : ℝ) := by
  obtain ⟨_, ⟨_, atAge, _⟩, _⟩ := reading.2
  obtain ⟨stage, selected, _, _, within, _⟩ := atAge
  have clock := t.within_clock selected within
  let age := instrument.probe.age.value x
  let window := admissible t instrument fitted
  have inDesign : (instrument.age.1 : ℝ) ≤ age ∧ age ≤ (instrument.age.2 : ℝ) := reading.1
  have inside : (window.1 : ℝ) ≤ age ∧ age ≤ (window.2 : ℝ) := by
    simp only [window, admissible, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
    exact ⟨⟨⟨fittedAge.1, inDesign.1⟩, clock.1⟩, ⟨⟨fittedAge.2, inDesign.2⟩, clock.2⟩⟩
  have nonempty : window.1 ≤ window.2 := by exact_mod_cast inside.1.trans inside.2
  have horizon : t.start ≤ window.1 ∧ window.2 ≤ t.finish := ⟨le_max_right _ _, min_le_right _ _⟩
  obtain ⟨phase, member, lo, hi⟩ := choices_cover t window age inside horizon
  refine ⟨phase, ?_, ?_⟩
  · simpa only [eligible, if_pos nonempty] using member
  · simpa only [phaseWindow, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff] using
      And.intro (And.intro inside.1 lo) (And.intro inside.2 hi)

structure CheckedStage (t : Trajectory) (instrument : PlannedProbe) (fitted : List NamedRow)
    (window : Band) (phase : Stage) where
  branch : Branch
  checked : branch.Checked t instrument fitted
  age : branch.window = phaseWindow window phase

private def readStage (axes : List String) (t : Trajectory) (instrument : PlannedProbe)
    (fitted : List NamedRow) (window : Band) (phase : Stage) (support raw : Value) :
    Option (CheckedStage t instrument fitted window phase) := do
  let s ← object? ["stage", "forcing_extrema"] support
  let p ← object? ["stage", "age_seconds", "forcing_rate_bounds", "quadratic_reduction_error",
    "forcing_age_product_error", "structural_error", "instrument_error", "reading_extrema"] raw
  literal? phase.name (← field? s "stage")
  literal? phase.name (← field? p "stage")
  let segment ← phase.segments.lookup instrument.probe.state
  let age := phaseWindow window phase
  let supplied ← band? (← field? p "age_seconds")
  guard (supplied = age)
  let rows := fitted ++ ageRows (t.dimension + 1) ["forecast", phase.name] instrument.probe age
  let rate ← readSupport axes rows (← field? s "forcing_extrema")
  let rateBand ← band? (← field? p "forcing_rate_bounds")
  guard (rateBand = rate.band segment.rate)
  let projected ← readProjection axes rows (← field? p "reading_extrema") .null
  let branch : Branch := ⟨phase, segment, age, rate, projected⟩
  let reduction := branch.enclosure t instrument
  let quadratic ← rational? 32768 (← field? p "quadratic_reduction_error")
  let interaction ← rational? 32768 (← field? p "forcing_age_product_error")
  let structural ← rational? 32768 (← field? p "structural_error")
  let error ← rational? 32768 (← field? p "instrument_error")
  guard (quadratic = reduction.quadratic ∧ interaction = reduction.interaction ∧
    structural = reduction.structural ∧ error = instrument.instrumentError)
  let enrolled ← requireProof (phase ∈ t.stages)
  let law ← requireProof (phase.segments.lookup instrument.probe.state = some segment)
  let within ← requireProof (phase.start ≤ age.1 ∧ age.2 ≤ phase.finish)
  let ageFree ← requireProof (entry instrument.probe.age.coefficients t.dimension = 0)
  let calibrationFree ← requireProof (entry instrument.probe.calibration.coefficients t.dimension = 0)
  let initialFree ← requireProof (entry segment.incoming.initial.coefficients t.dimension = 0)
  let rateFree ← requireProof (entry segment.rate.coefficients t.dimension = 0)
  let free ← requireProof (rows.all (fun r => decide (RowIndependent t.dimension r.row)) = true)
  let forcing ← requireProof (rate.Checked (t.dimension + 1) (rows.map NamedRow.row) segment.rate)
  let image ← requireProof (projected.Checked (t.dimension + 1) rows (branch.objective t instrument))
  return ⟨branch, ⟨enrolled.down, law.down, within.down, ageFree.down, calibrationFree.down,
    initialFree.down, rateFree.down,
    (fun row used => of_decide_eq_true (List.all_eq_true.mp free.down row used)),
    forcing.down, image.down⟩, rfl⟩

inductive Stages (t : Trajectory) (instrument : PlannedProbe) (fitted : List NamedRow)
    (window : Band) : List Stage → Type
  | nil : Stages t instrument fitted window []
  | cons {phase rest} : CheckedStage t instrument fitted window phase →
      Stages t instrument fitted window rest → Stages t instrument fitted window (phase :: rest)

def Stages.intervals {t : Trajectory} {instrument : PlannedProbe} {fitted : List NamedRow} {window : Band}
    {phases : List Stage} : Stages t instrument fitted window phases → List Band
  | .nil => []
  | .cons first rest => first.branch.projection.intervals ++ rest.intervals

private theorem one_of_two {y : ℝ} {as bs : List Band}
    (covered : AffineProjection.covers y as ∨ AffineProjection.covers y bs) :
    AffineProjection.covers y (as ++ bs) := by
  apply (AffineProjection.covers_iff_member _ _).mpr
  rcases covered with left | right
  · obtain ⟨band, member, inside⟩ := (AffineProjection.covers_iff_member _ _).mp left
    exact ⟨band, List.mem_append.mpr (Or.inl member), inside⟩
  · obtain ⟨band, member, inside⟩ := (AffineProjection.covers_iff_member _ _).mp right
    exact ⟨band, List.mem_append.mpr (Or.inr member), inside⟩

theorem Stages.encloses {t : Trajectory} {instrument : PlannedProbe} {fitted : List NamedRow}
    {window : Band} {phases : List Stage} (stages : Stages t instrument fitted window phases)
    {phase : Stage} (member : phase ∈ phases) {x : Fin t.dimension → ℝ} {y : ℝ}
    (fits : FitsNamed fitted (Fin.snoc x 0)) (reading : CanRead t instrument x y)
    (stageAge : ((phaseWindow window phase).1 : ℝ) ≤ instrument.probe.age.value x ∧
      instrument.probe.age.value x ≤ ((phaseWindow window phase).2 : ℝ)) :
    AffineProjection.covers y stages.intervals := by
  induction stages with
  | nil => cases member
  | cons first rest ih =>
    apply one_of_two
    rcases List.mem_cons.mp member with rfl | later
    · exact Or.inl (branch_encloses first.checked fits (by simpa only [first.age] using stageAge) reading)
    · exact Or.inr (ih later)

private def readStages (axes : List String) (t : Trajectory) (instrument : PlannedProbe)
    (fitted : List NamedRow) (window : Band) :
    (phases : List Stage) → List Value → List Value → Option (Stages t instrument fitted window phases × List Value)
  | [], [], public => some (.nil, public)
  | phase :: rest, support :: supports, row :: public => do
    let head ← readStage axes t instrument fitted window phase support row
    let (tail, remaining) ← readStages axes t instrument fitted window rest supports public
    return (.cons head tail, remaining)
  | _, _, _ => none

structure Fitted (t : Trajectory) (instrument : PlannedProbe) (rows : List NamedRow) where
  age : Support
  ageChecked : age.Checked (t.dimension + 1) (rows.map NamedRow.row) instrument.probe.age
  ageIndependent : entry instrument.probe.age.coefficients t.dimension = 0
  stages : Stages t instrument rows (admissible t instrument (age.band instrument.probe.age))
    (eligible t (admissible t instrument (age.band instrument.probe.age)))

def Fitted.hasFullAge {t : Trajectory} {instrument : PlannedProbe} {rows : List NamedRow}
    (fit : Fitted t instrument rows) : Bool :=
  decide (admissible t instrument (fit.age.band instrument.probe.age) = fit.age.band instrument.probe.age)

theorem Fitted.encloses {t : Trajectory} {instrument : PlannedProbe} {rows : List NamedRow}
    (fit : Fitted t instrument rows) {x : Fin t.dimension → ℝ} {y : ℝ}
    (feasible : FitsNamed rows (Fin.snoc x 0)) (reading : CanRead t instrument x y) :
    AffineProjection.covers y fit.stages.intervals := by
  have within := Support.bounds fit.ageChecked ((fits_named_iff _ _).mpr feasible)
  rw [value_with_remainder instrument.probe.age x 0 fit.ageIndependent] at within
  obtain ⟨phase, member, age⟩ := admitted_covers t instrument (fit.age.band instrument.probe.age) reading within
  exact fit.stages.encloses member feasible reading age

private def readFitted (axes : List String) (t : Trajectory) (instrument : PlannedProbe)
    (rows : List NamedRow) (index : Nat) (raw : Value) (public : List Value) :
    Option (Fitted t instrument rows × List Value) := do
  let f ← object? ["fitted_cell", "fitted_age_seconds", "fitted_age_extrema", "stages"] raw
  let .integer selected ← field? f "fitted_cell" | none
  guard (selected = Int.ofNat index)
  let age ← readSupport axes rows (← field? f "fitted_age_extrema")
  let supplied ← band? (← field? f "fitted_age_seconds")
  guard (supplied = age.band instrument.probe.age)
  let checked ← requireProof (age.Checked (t.dimension + 1) (rows.map NamedRow.row) instrument.probe.age)
  let free ← requireProof (entry instrument.probe.age.coefficients t.dimension = 0)
  let .array records ← field? f "stages" | none
  let window := admissible t instrument (age.band instrument.probe.age)
  let (branches, remaining) ← readStages axes t instrument rows window (eligible t window) records public
  return (⟨age, checked.down, free.down, branches⟩, remaining)

inductive Cells (world : World) (instrument : PlannedProbe) : List (CheckedLeaf world) → Type
  | nil : Cells world instrument []
  | excluded {cell : CheckedLeaf world} {rest : List (CheckedLeaf world)} :
      cell.report.conditionedProjection.intervals = [] →
      Cells world instrument rest → Cells world instrument (cell :: rest)
  | fitted {cell : CheckedLeaf world} {rest : List (CheckedLeaf world)} :
      Fitted world.trajectory instrument cell.report.conditioned →
      Cells world instrument rest → Cells world instrument (cell :: rest)

def Cells.intervals {world : World} {instrument : PlannedProbe} {cells : List (CheckedLeaf world)} :
    Cells world instrument cells → List Band
  | .nil => []
  | .excluded _ rest => rest.intervals
  | .fitted fit rest => fit.stages.intervals ++ rest.intervals

def Cells.hasFullAge {world : World} {instrument : PlannedProbe} {cells : List (CheckedLeaf world)} :
    Cells world instrument cells → Bool
  | .nil => true
  | .excluded _ rest => rest.hasFullAge
  | .fitted fit rest => fit.hasFullAge && rest.hasFullAge

theorem Cells.encloses {world : World} {instrument : PlannedProbe} {cells : List (CheckedLeaf world)}
    (checked : Cells world instrument cells) {cell : CheckedLeaf world}
    (member : cell ∈ cells) {x : Fin world.trajectory.dimension → ℝ} {y : ℝ}
    (feasible : FitsNamed cell.report.conditioned (Fin.snoc x 0)) (reading : CanRead world.trajectory instrument x y) :
    AffineProjection.covers y checked.intervals := by
  induction checked with
  | nil => cases member
  | excluded empty rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · have projected := (projection_iff cell.cell.verified.checked.2.2.2 _).mp
        ⟨Fin.snoc x 0, feasible, rfl⟩
      rw [empty] at projected
      exact False.elim projected
    · exact ih later
  | fitted fit rest ih =>
    apply one_of_two
    rcases List.mem_cons.mp member with rfl | later
    · exact Or.inl (fit.encloses feasible reading)
    · exact Or.inr (ih later)

private def readCells (axes : List String) (world : World) (instrument : PlannedProbe) :
    (cells : List (CheckedLeaf world)) → Nat → List Value → List Value → Option (Cells world instrument cells)
  | [], _, [], [] => some .nil
  | cell :: rest, index, raw, public => do
    if excluded : cell.report.conditionedProjection.intervals = [] then
      return .excluded excluded (← readCells axes world instrument rest (index + 1) raw public)
    else
      let first :: later := raw | none
      let (fit, pending) ← readFitted axes world.trajectory instrument cell.report.conditioned index first public
      return .fitted fit (← readCells axes world instrument rest (index + 1) later pending)
  | [], _, _, _ => none

structure Forecast {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) (instrument : PlannedProbe) where
  cells : Cells world instrument trace.checked

def Forecast.bands {roster : Roster} {world : World} {prior : List NamedRow}
    {trace : WorldTrace roster world prior} {instrument : PlannedProbe} (forecast : Forecast trace instrument) :
    List Band :=
  AffineProjection.normalize forecast.cells.intervals

def Forecast.status {roster : Roster} {world : World} {prior : List NamedRow}
    {trace : WorldTrace roster world prior} {instrument : PlannedProbe} (forecast : Forecast trace instrument) : String :=
  if forecast.bands.isEmpty then "NO_ADMITTED_FORECAST_SUPPORT"
  else if forecast.cells.hasFullAge then "OUTER_ENCLOSURE" else "PARTIAL_AGE_SUPPORT"

def ForecastPossible (world : World) (prior : List NamedRow) (instrument : PlannedProbe) (reading : ℝ) : Prop :=
  ∃ x : Fin world.trajectory.dimension → ℝ, FitsNamed prior (Fin.snoc x 0) ∧
    (∀ channel ∈ world.fitted, FitsReading world.trajectory channel.2 x) ∧
    CanRead world.trajectory instrument x reading

theorem Forecast.encloses {roster : Roster} {world : World} {prior : List NamedRow}
    {trace : WorldTrace roster world prior} {instrument : PlannedProbe} (forecast : Forecast trace instrument)
    (reading : ℝ) :
    ForecastPossible world prior instrument reading → AffineProjection.covers reading forecast.bands := by
  rintro ⟨x, available, fitted, prospective⟩
  obtain ⟨leaf, member, leafFits⟩ := leaf_covers trace.coverage available
  rw [← trace.rosterMatches] at member
  obtain ⟨cell, covered, rfl⟩ := List.mem_map.mp member
  apply (AffineProjection.covers_normalize _ _).mpr
  exact forecast.cells.encloses covered (fitted_coordinates cell.cell x leafFits fitted) prospective

def readInstrument {roster : Roster} {world : World} {prior : List NamedRow}
    (trace : WorldTrace roster world prior) (instrument : PlannedProbe) (witness public : Value) :
    Option (Forecast trace instrument) := do
  let fields ← object? ["status", "reading_enclosure", "stage_projections"] public
  let .array records ← field? fields "stage_projections" | none
  let .array supports := witness | none
  let cells ← readCells roster.projectionAxes world instrument trace.checked 0 supports records
  let forecast : Forecast trace instrument := ⟨cells⟩
  literal? forecast.status (← field? fields "status")
  let reported ← array? band? (← field? fields "reading_enclosure")
  guard (reported = forecast.bands)
  return forecast

#print axioms Stages.encloses
#print axioms Fitted.encloses
#print axioms Forecast.encloses
end SciCert.Statistics.StagedContinuousForecastReplay
