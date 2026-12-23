import SciCert.Statistics.StagedContinuousCandidate
import SciCert.Statistics.StagedContinuousCoordinates
import SciCert.Statistics.StagedContinuousHistory

/-! Connect a checked affine branch to the original trajectory, calibrated
acquisition age, bounded reading and structural discrepancy at one point. -/
namespace SciCert.Statistics.StagedContinuousPhysical

open AffineFeasibility (entry)
open StagedContinuousOriginals (Probe Segment Stage Trajectory)
open StagedContinuousStudy (FittedProbe NamedRow World)
open StagedContinuousCell (Reduction Support)
open StagedContinuousPhases (FitsNamed Leaf fits_named_iff satisfies_age_rows)
open StagedContinuousCandidate (Cell FittedReduction ProbeReduction ValidatedCell)
open StagedContinuousCoordinates (RowIndependent value_with_remainder satisfies_reading_rows
  fits_append fits_flatMap replace_remainder_rows)

def Acquires (t : Trajectory) (probe : Probe) (x : Fin t.dimension → ℝ) (reading : ℝ) : Prop :=
  ∃ state, t.ValueAt probe.state x (probe.age.value x) state ∧
    ∃ residual, |residual| ≤ (probe.structuralError : ℝ) ∧
      state + probe.calibration.value x + residual = reading

def FitsReading (t : Trajectory) (probe : FittedProbe) (x : Fin t.dimension → ℝ) : Prop :=
  ((probe.age.1 : ℝ) ≤ probe.probe.age.value x ∧ probe.probe.age.value x ≤ (probe.age.2 : ℝ)) ∧
    ∃ reading, (probe.reading.1 : ℝ) ≤ reading ∧ reading ≤ (probe.reading.2 : ℝ) ∧
      Acquires t probe.probe x reading

def Represents (r : ProbeReduction) (t : Trajectory) (probe : Probe) : Prop :=
  r.probe = probe ∧ r.stage ∈ t.stages ∧ r.stage.segments.lookup r.probe.state = some r.segment ∧
    r.stage.start ≤ (r.age.band r.probe.age).1 ∧ (r.age.band r.probe.age).2 ≤ r.stage.finish ∧
    entry r.probe.age.coefficients t.dimension = 0 ∧
    entry r.probe.calibration.coefficients t.dimension = 0 ∧
    entry r.segment.incoming.initial.coefficients t.dimension = 0 ∧
    entry r.segment.rate.coefficients t.dimension = 0

instance (r : ProbeReduction) (t : Trajectory) (probe : Probe) : Decidable (Represents r t probe) := by
  unfold Represents
  infer_instance

structure Links (world : World) (leaf : Leaf) (cell : Cell) : Prop where
  target : Represents cell.target world.trajectory world.target
  roster : cell.fitted.map (fun r => (r.name, r.original)) = world.fitted
  channels : ∀ r ∈ cell.fitted, Represents r.response world.trajectory r.original.probe
  prior : cell.report.prior = leaf.rows
  conditioned :
    cell.report.conditioned =
      cell.report.prior ++ cell.fitted.flatMap (fun r => r.rows (world.trajectory.dimension + 1))
  objective :
    cell.report.objective =
      StagedContinuousCell.targetObjective world.trajectory.dimension
        (cell.target.enclosure (world.trajectory.dimension + 1))
  priorIndependent : ∀ row ∈ cell.report.prior, RowIndependent world.trajectory.dimension row.row
  conditionedIndependent : ∀ row ∈ cell.report.conditioned, RowIndependent world.trajectory.dimension row.row

structure LinkedCell (world : World) (leaf : Leaf) where
  verified : ValidatedCell (world.trajectory.dimension + 1)
  links : Links world leaf verified.cell

private def proof? (p : Prop) [Decidable p] : Option (PLift p) :=
  if accepted : p then some ⟨accepted⟩ else none

def linkCell (world : World) (leaf : Leaf) (candidate : Cell) : Option (LinkedCell world leaf) := do
  let t := world.trajectory
  let verified ← candidate.validate (t.dimension + 1)
  let cell := verified.cell
  let target ← proof? (Represents cell.target t world.target)
  let roster ← proof? (cell.fitted.map (fun r => (r.name, r.original)) = world.fitted)
  let channels ← proof? (cell.fitted.all (fun r => decide (Represents r.response t r.original.probe)) = true)
  let prior ← proof? (cell.report.prior = leaf.rows)
  let conditioned ← proof? (cell.report.conditioned =
    cell.report.prior ++ cell.fitted.flatMap (fun r => r.rows (t.dimension + 1)))
  let objective ← proof? (cell.report.objective =
    StagedContinuousCell.targetObjective t.dimension (cell.target.enclosure (t.dimension + 1)))
  let freePrior ← proof? (cell.report.prior.all (fun row => decide (RowIndependent t.dimension row.row)) = true)
  let freeFit ← proof? (cell.report.conditioned.all (fun row => decide (RowIndependent t.dimension row.row)) = true)
  return ⟨verified, ⟨target.down, roster.down,
    (fun row used => of_decide_eq_true (List.all_eq_true.mp channels.down row used)),
    prior.down, conditioned.down, objective.down,
    (fun row used => of_decide_eq_true (List.all_eq_true.mp freePrior.down row used)),
    (fun row used => of_decide_eq_true (List.all_eq_true.mp freeFit.down row used))⟩⟩

noncomputable def sample {t : Trajectory} (r : ProbeReduction) (x : Fin t.dimension → ℝ)
    (residual : ℝ) : ℝ :=
  r.stage.sample r.segment x (r.probe.age.value x) + r.probe.calibration.value x + residual

private theorem contains {t : Trajectory} {probe : Probe} {r : ProbeReduction} {rows : List NamedRow}
    {x : Fin t.dimension → ℝ} (link : Represents r t probe) (checked : r.Checked (t.dimension + 1) rows)
    (prior : FitsNamed rows (Fin.snoc x 0)) : r.stage.Contains (r.probe.age.value x) := by
  obtain ⟨_, _, _, start, finish, ageFree, _, _, _⟩ := link
  have age := Support.bounds checked.1 ((fits_named_iff rows (Fin.snoc x 0)).mpr prior)
  rw [value_with_remainder r.probe.age x 0 ageFree] at age
  have lo : (r.stage.start : ℝ) ≤ ((r.age.band r.probe.age).1 : ℝ) := by exact_mod_cast start
  exact ⟨lo.trans age.1, age.2.trans (by exact_mod_cast finish)⟩

theorem acquires_iff {t : Trajectory} {probe : Probe} {r : ProbeReduction} {rows : List NamedRow}
    {x : Fin t.dimension → ℝ} (link : Represents r t probe) (checked : r.Checked (t.dimension + 1) rows)
    (prior : FitsNamed rows (Fin.snoc x 0)) (reading : ℝ) :
    Acquires t probe x reading ↔
      ∃ residual, |residual| ≤ (r.probe.structuralError : ℝ) ∧ sample (t := t) r x residual = reading := by
  have state : t.ValueAt r.probe.state x (r.probe.age.value x)
      (r.stage.sample r.segment x (r.probe.age.value x)) :=
    ⟨r.stage, link.2.1, r.segment, link.2.2.1, contains link checked prior, rfl⟩
  have original := link.1
  subst probe
  constructor
  · rintro ⟨other, measured, residual, radius, value⟩
    rw [t.value_unique measured state] at value
    exact ⟨residual, radius, value⟩
  · rintro ⟨residual, radius, value⟩
    exact ⟨_, state, residual, radius, value⟩

theorem response_error {t : Trajectory} {probe : Probe} {r : ProbeReduction} {rows : List NamedRow}
    {x : Fin t.dimension → ℝ} {residual : ℝ} (link : Represents r t probe)
    (checked : r.Checked (t.dimension + 1) rows) (prior : FitsNamed rows (Fin.snoc x 0))
    (discrepancy : |residual| ≤ (r.probe.structuralError : ℝ)) :
    |sample (t := t) r x residual - (r.enclosure (t.dimension + 1)).nominal.value (Fin.snoc x 0)| ≤
      ((r.enclosure (t.dimension + 1)).radius : ℝ) := by
  obtain ⟨_, _, _, _, _, ageFree, calibrationFree, initialFree, rateFree⟩ := link
  have h := ProbeReduction.encloses (r := r) checked prior discrepancy
  simpa only [sample, Stage.sample, StagedContinuousCell.originalResponse,
    value_with_remainder r.probe.age x 0 ageFree, value_with_remainder r.probe.calibration x 0 calibrationFree,
    value_with_remainder r.segment.incoming.initial x 0 initialFree,
    value_with_remainder r.segment.rate x 0 rateFree] using h

#print axioms acquires_iff
#print axioms response_error
end SciCert.Statistics.StagedContinuousPhysical
