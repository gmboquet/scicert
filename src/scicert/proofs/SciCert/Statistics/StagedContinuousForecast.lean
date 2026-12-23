import SciCert.Statistics.StagedContinuousAttainment

/-! A planned reading uses the fitted physical coordinates, its own original
acquisition window, and a separate instrument error. No prospective reading
appears in the fitted rows. -/
namespace SciCert.Statistics.StagedContinuousForecast

open AffineFeasibility (entry)
open ContinuousForwardOriginals (target_remainder_exists)
open StagedContinuousOriginals (Segment Stage Trajectory)
open StagedContinuousStudy (Band NamedRow PlannedProbe)
open StagedContinuousCell (Reduction Support ageRows originalResponse reduce
  response_enclosed_on_bands targetObjective target_objective_value)
open StagedContinuousPhases (FitsNamed fits_named_iff satisfies_age_rows)
open StagedContinuousProjection (Attains Projection projection_iff)
open StagedContinuousCoordinates (RowIndependent fits_append replace_remainder_rows value_with_remainder)
open StagedContinuousPhysical (Acquires)

def CanRead (t : Trajectory) (instrument : PlannedProbe) (x : Fin t.dimension → ℝ) (reading : ℝ) : Prop :=
  ((instrument.age.1 : ℝ) ≤ instrument.probe.age.value x ∧ instrument.probe.age.value x ≤
    (instrument.age.2 : ℝ)) ∧
  ∃ reference, Acquires t instrument.probe x reference ∧ |reading - reference| ≤ (instrument.instrumentError : ℝ)

structure Branch where
  stage : Stage
  segment : Segment
  window : Band
  forcing : Support
  projection : Projection

def Branch.rows (branch : Branch) (t : Trajectory) (instrument : PlannedProbe) (fitted : List NamedRow) :
    List NamedRow :=
  fitted ++ ageRows (t.dimension + 1) ["forecast", branch.stage.name] instrument.probe branch.window

def Branch.enclosure (branch : Branch) (t : Trajectory) (instrument : PlannedProbe) : Reduction :=
  reduce (t.dimension + 1) instrument.probe branch.segment branch.stage.start branch.window
    (branch.forcing.band branch.segment.rate)

def Branch.issued (branch : Branch) (t : Trajectory) (instrument : PlannedProbe) : Reduction :=
  let response := branch.enclosure t instrument
  { response with structural := response.structural + instrument.instrumentError }

def Branch.objective (branch : Branch) (t : Trajectory) (instrument : PlannedProbe) :=
  targetObjective t.dimension (branch.issued t instrument)

structure Branch.Checked (branch : Branch) (t : Trajectory) (instrument : PlannedProbe)
    (fitted : List NamedRow) : Prop where
  stage_enrolled : branch.stage ∈ t.stages
  segment_bound : branch.stage.segments.lookup instrument.probe.state = some branch.segment
  window_enrolled : branch.stage.start ≤ branch.window.1 ∧ branch.window.2 ≤ branch.stage.finish
  age_independent : entry instrument.probe.age.coefficients t.dimension = 0
  calibration_independent : entry instrument.probe.calibration.coefficients t.dimension = 0
  initial_independent : entry branch.segment.incoming.initial.coefficients t.dimension = 0
  rate_independent : entry branch.segment.rate.coefficients t.dimension = 0
  rows_independent : ∀ row ∈ branch.rows t instrument fitted, RowIndependent t.dimension row.row
  forcing_checked : branch.forcing.Checked (t.dimension + 1)
    ((branch.rows t instrument fitted).map NamedRow.row) branch.segment.rate
  projection_checked : branch.projection.Checked (t.dimension + 1)
    (branch.rows t instrument fitted) (branch.objective t instrument)

private theorem instrument_radius (branch : Branch) (t : Trajectory) (instrument : PlannedProbe) :
    (branch.issued t instrument).radius = (branch.enclosure t instrument).radius + instrument.instrumentError := by
  simp only [Branch.issued, Reduction.radius]
  ring

theorem branch_encloses {branch : Branch} {t : Trajectory} {instrument : PlannedProbe}
    {fitted : List NamedRow} (checked : branch.Checked t instrument fitted)
    {x : Fin t.dimension → ℝ} {y : ℝ} (fits : FitsNamed fitted (Fin.snoc x 0))
    (inWindow : (branch.window.1 : ℝ) ≤ instrument.probe.age.value x ∧
      instrument.probe.age.value x ≤ (branch.window.2 : ℝ))
    (reading : CanRead t instrument x y) :
    AffineProjection.covers y branch.projection.intervals := by
  let probe := instrument.probe
  let point := Fin.snoc x (0 : ℝ)
  have ageFree := value_with_remainder probe.age x 0 checked.age_independent
  have age : (branch.window.1 : ℝ) ≤ probe.age.value point ∧ probe.age.value point ≤ (branch.window.2 : ℝ) := by
    change _ ≤ probe.age.value (Fin.snoc x 0) ∧ probe.age.value (Fin.snoc x 0) ≤ _
    rw [ageFree]
    exact inWindow
  have branchFits : FitsNamed (branch.rows t instrument fitted) point := by
    unfold Branch.rows
    rw [fits_append, satisfies_age_rows]
    exact ⟨fits, age⟩
  have left : (branch.stage.start : ℝ) ≤ (branch.window.1 : ℝ) := by
    exact_mod_cast checked.window_enrolled.1
  have right : (branch.window.2 : ℝ) ≤ (branch.stage.finish : ℝ) := by
    exact_mod_cast checked.window_enrolled.2
  have selected : t.ValueAt probe.state x (probe.age.value x)
      (branch.stage.sample branch.segment x (probe.age.value x)) :=
    ⟨branch.stage, checked.stage_enrolled, branch.segment, checked.segment_bound,
      ⟨left.trans inWindow.1, inWindow.2.trans right⟩, rfl⟩
  obtain ⟨reference, ⟨state, actual, residual, physical, referenceValue⟩, instrumentError⟩ := reading.2
  rw [t.value_unique actual selected] at referenceValue
  have rate := Support.bounds checked.forcing_checked ((fits_named_iff _ point).mpr branchFits)
  have stateError := response_enclosed_on_bands (probe := probe) (s := branch.segment)
    (start := branch.stage.start) age rate physical
  have referenceBound : |reference - (branch.enclosure t instrument).nominal.value point| ≤
      ((branch.enclosure t instrument).radius : ℝ) := by
    rw [← referenceValue]
    simpa only [originalResponse, StagedContinuousOriginals.Stage.sample, Branch.enclosure, point,
      ageFree, value_with_remainder probe.calibration x 0 checked.calibration_independent,
      value_with_remainder branch.segment.incoming.initial x 0 checked.initial_independent,
      value_with_remainder branch.segment.rate x 0 checked.rate_independent] using stateError
  let issued := branch.issued t instrument
  have bounded : |y - issued.nominal.value point| ≤ (issued.radius : ℝ) := by
    change |y - (branch.enclosure t instrument).nominal.value point| ≤ (issued.radius : ℝ)
    rw [show issued.radius = _ by exact instrument_radius branch t instrument, Rat.cast_add]
    rw [show y - (branch.enclosure t instrument).nominal.value point =
      (y - reference) + (reference - (branch.enclosure t instrument).nominal.value point) by ring]
    exact (abs_add_le _ _).trans (by linarith only [add_le_add instrumentError referenceBound])
  obtain ⟨u, lo, hi, value⟩ := target_remainder_exists _ _ _ bounded
  apply (projection_iff checked.projection_checked y).mp
  refine ⟨Fin.snoc x u, replace_remainder_rows _ checked.rows_independent branchFits (abs_le.mpr ⟨lo, hi⟩), ?_⟩
  rw [Branch.objective, target_objective_value]
  exact value

#print axioms branch_encloses
end SciCert.Statistics.StagedContinuousForecast
