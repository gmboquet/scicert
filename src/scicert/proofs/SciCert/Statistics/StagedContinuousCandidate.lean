import SciCert.Statistics.StagedContinuousProjection

/-! Rebuild a published branch's affine data from its admitted stage
assignment, original probes and authenticated observation bands. -/
namespace SciCert.Statistics.StagedContinuousCandidate

open SciCert.Wire SciCert.Wire.Fields
open AffineMeasurementOriginals (label?)
open AffineFeasibility (Row)
open ContinuousForwardOriginals (Form)
open StagedContinuousOriginals (Probe Stage Segment Trajectory)
open StagedContinuousStudy (Band FittedProbe Roster NamedRow World)
open StagedContinuousCell (Reduction Support reduce ageRows readingRows targetObjective)
open StagedContinuousPhases (Leaf)
open StagedContinuousProjection (CellReport Projection readPoint readSupport readProjection)

structure ProbeReduction where
  probe : Probe
  stage : Stage
  segment : Segment
  age : Support
  forcing : Support

def ProbeReduction.enclosure (r : ProbeReduction) (d : Nat) : Reduction :=
  reduce d r.probe r.segment r.stage.start (r.age.band r.probe.age) (r.forcing.band r.segment.rate)

def ProbeReduction.Checked (r : ProbeReduction) (d : Nat) (rows : List NamedRow) : Prop :=
  r.age.Checked d (rows.map NamedRow.row) r.probe.age ∧
  r.forcing.Checked d (rows.map NamedRow.row) r.segment.rate

instance (r : ProbeReduction) (d : Nat) (rows : List NamedRow) : Decidable (r.Checked d rows) := by
  unfold ProbeReduction.Checked
  infer_instance

private def readResponse (axes : List String) (rows : List NamedRow) (trajectory : Trajectory)
    (probe : Probe) (name : String) (raw : Value) : Option ProbeReduction := do
  let fields ← object? ["age", "forcing"] raw
  let stage ← trajectory.stages.find? (fun stage => stage.name == name)
  let segment ← stage.segments.lookup probe.state
  let age ← readSupport axes rows (← field? fields "age")
  let rate ← readSupport axes rows (← field? fields "forcing")
  let band := age.band probe.age
  guard (stage.start ≤ band.1 ∧ band.1 ≤ band.2 ∧ band.2 ≤ stage.finish)
  return ⟨probe, stage, segment, age, rate⟩

structure FittedReduction where
  name : String
  original : FittedProbe
  response : ProbeReduction

def FittedReduction.rows (r : FittedReduction) (d : Nat) : List NamedRow :=
  ageRows d ["channel", r.name] r.original.probe r.original.age ++
    readingRows r.name (r.response.enclosure d) r.original.reading

structure Cell where
  target : ProbeReduction
  fitted : List FittedReduction
  report : CellReport

def Cell.Checked (c : Cell) (d : Nat) : Prop :=
  c.target.Checked d c.report.prior ∧
    (∀ r ∈ c.fitted, r.response.Checked d c.report.prior) ∧
    c.report.priorProjection.Checked d c.report.prior c.report.objective ∧
    c.report.conditionedProjection.Checked d c.report.conditioned c.report.objective

structure ValidatedCell (d : Nat) where
  cell : Cell
  checked : cell.Checked d

def Cell.validate (c : Cell) (d : Nat) : Option (ValidatedCell d) :=
  if valid : c.target.Checked d c.report.prior ∧
      c.fitted.all (fun r => decide (r.response.Checked d c.report.prior)) = true ∧
      c.report.priorProjection.Checked d c.report.prior c.report.objective ∧
      c.report.conditionedProjection.Checked d c.report.conditioned c.report.objective then
    some ⟨c, valid.1, (fun r member => of_decide_eq_true (List.all_eq_true.mp valid.2.1 r member)),
      valid.2.2.1, valid.2.2.2⟩
  else none

private def readForm (axes : List String) (raw : Value) : Option Form := do
  let f ← object? ["constant", "coefficients"] raw
  let base ← rational? 32768 (← field? f "constant")
  let coeffs ← readPoint axes (← field? f "coefficients")
  return ⟨base, coeffs⟩

private def readRows (axes : List String) (raw : Value) : Option (List NamedRow) :=
  array? (fun value => do
    let row ← object? ["role", "coefficients", "upper"] value
    let role ← array? label? (← field? row "role")
    let coeffs ← readPoint axes (← field? row "coefficients")
    let bound ← rational? 32768 (← field? row "upper")
    return ⟨role, ⟨coeffs, bound⟩⟩) raw

def noError (response : Reduction) : Bool :=
  response.quadratic == 0 && response.interaction == 0 && response.structural == 0

theorem noError_zero (response : Reduction) (h : noError response = true) :
    response.radius = 0 ∧ response.structural = 0 := by
  simp [noError, and_assoc] at h
  obtain ⟨quadratic, interaction, structural⟩ := h
  simp [Reduction.radius, quadratic, interaction, structural]

def Cell.exact (c : Cell) (d : Nat) : Bool :=
  noError (c.target.enclosure d) && c.fitted.all (fun row => noError (row.response.enclosure d))

def readCell (roster : Roster) (world : World) (leaf : Leaf) (raw : Value) : Option Cell := do
  let fields ← object? ["target_stage", "channel_stages", "response_scope", "prior_target_extrema",
    "target_extrema", "contradiction", "axes", "objective", "prior_rows", "conditioned_rows",
    "response_domain_extrema"] raw
  let axes := roster.projectionAxes
  let wireAxes ← array? label? (← field? fields "axes")
  guard (wireAxes = axes)
  let stages ← object? (world.fitted.map Prod.fst) (← field? fields "channel_stages")
  let targetStage ← label? (← field? fields "target_stage")
  let domains ← object? ["target", "channels"] (← field? fields "response_domain_extrema")
  let channelDomains ← object? (world.fitted.map Prod.fst) (← field? domains "channels")
  let target ← readResponse axes leaf.rows world.trajectory world.target targetStage (← field? domains "target")
  let channels ← world.fitted.mapM fun (name, original) => do
    let stage ← label? (← field? stages name)
    let reduction ← readResponse axes leaf.rows world.trajectory original.probe stage (← field? channelDomains name)
    return FittedReduction.mk name original reduction
  guard (target.stage.name :: channels.map (fun row => row.response.stage.name) = leaf.stages)
  let targetResponse := target.enclosure axes.length
  let conditioned := leaf.rows ++ channels.flatMap (fun row => row.rows axes.length)
  let objective := targetObjective roster.axes.length targetResponse
  let suppliedPrior ← readRows axes (← field? fields "prior_rows")
  let suppliedConditioned ← readRows axes (← field? fields "conditioned_rows")
  let suppliedObjective ← readForm axes (← field? fields "objective")
  guard (suppliedPrior.Perm leaf.rows ∧ suppliedConditioned.Perm conditioned ∧ suppliedObjective = objective)
  let priorProjection ← readProjection axes leaf.rows (← field? fields "prior_target_extrema") .null
  let fittedProjection ← readProjection axes conditioned (← field? fields "target_extrema")
    (← field? fields "contradiction")
  let cell : Cell := ⟨target, channels, ⟨leaf.rows, conditioned, objective, priorProjection, fittedProjection⟩⟩
  literal? (if cell.exact axes.length then "exact" else "outer-enclosure") (← field? fields "response_scope")
  return cell

theorem ProbeReduction.encloses {d : Nat} {rows : List NamedRow} {r : ProbeReduction} {x : Fin d → ℝ}
    {residual : ℝ} (checked : r.Checked d rows) (feasible : StagedContinuousPhases.FitsNamed rows x)
    (discrepancy : |residual| ≤ (r.probe.structuralError : ℝ)) :
    |StagedContinuousCell.originalResponse r.probe r.segment r.stage.start x residual -
      (r.enclosure d).nominal.value x| ≤ ((r.enclosure d).radius : ℝ) := by
  exact StagedContinuousCell.response_enclosed checked.1 checked.2
    ((StagedContinuousPhases.fits_named_iff rows x).mpr feasible) discrepancy

#print axioms ProbeReduction.encloses
end SciCert.Statistics.StagedContinuousCandidate
