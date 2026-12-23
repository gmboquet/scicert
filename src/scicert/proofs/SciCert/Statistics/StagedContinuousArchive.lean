import SciCert.Statistics.StagedContinuousPublicDetails

/-! Reconstruct the archived prior and fitted target sets and relate them to
the original staged reference histories. Original byte digests are verified
by the host. Prospective instrument forecasts are a separate obligation. -/
namespace SciCert.Statistics.StagedContinuousArchive

open SciCert.Wire SciCert.Wire.Fields
open AffineMeasurementOriginals (label? read)
open AffineFeasibility (PointOK)
open StagedContinuousStudy (Band NamedRow Roster Study World)
open StagedContinuousProjection (Attains CellReport intervals intervals_iff readPoint)
open StagedContinuousTrace (AffineAttains CheckedLeaf WorldTrace readWorld world_encloses world_attains_exactly)
open StagedContinuousAttainment (PhysicalAttains)
open StagedContinuousPublicDetails (band?)

structure VerifiedWorld (study : Study) where
  name : String
  world : World
  trace : WorldTrace study.roster world study.prior

private def readAllWorlds (study : Study)
    (compile : (entry : String × World) → Option (WorldTrace study.roster entry.2 study.prior)) :
    (entries : List (String × World)) →
      Option { worlds : List (VerifiedWorld study) // worlds.map (fun w => (w.name, w.world)) = entries }
  | [] => some ⟨[], rfl⟩
  | entry :: entries => do
    let trace ← compile entry
    let rest ← readAllWorlds study compile entries
    return ⟨⟨entry.1, entry.2, trace⟩ :: rest.val, by simp only [List.map_cons, rest.property, Prod.eta]⟩

structure Readout (study : Study) where
  worlds : List (VerifiedWorld study)
  rosterMatches : worlds.map (fun w => (w.name, w.world)) = study.worlds

def Readout.reports {study : Study} (r : Readout study) : List CellReport :=
  r.worlds.flatMap fun world => world.trace.checked.map CheckedLeaf.report

def Readout.exact {study : Study} (r : Readout study) : Bool :=
  r.worlds.all (fun world => world.trace.checked.all CheckedLeaf.exact)

def Readout.bands {study : Study} (r : Readout study) (conditioned : Bool) : List Band :=
  intervals r.reports conditioned

def readWitnesses (study : Study) (modelPin requestPin : String) (finding witness : Value) :
    Option (Readout study) := do
  let .object entries := witness | none
  let .string format ← field? entries "format" | none
  let keys := ["format", "model_sha256", "joint_identification_request_sha256", "worlds", "result_kind"]
  guard (format = "scicert-staged-history-affine-witnesses/1" ∨ format = "scicert-staged-history-affine-witnesses/2")
  let f ← object? (if format = "scicert-staged-history-affine-witnesses/2" then "forecast_worlds" :: keys else keys) witness
  literal? modelPin (← field? f "model_sha256")
  literal? requestPin (← field? f "joint_identification_request_sha256")
  let .object result := finding | none
  literal? "scicert-joint-identification-result/1" (← field? result "format")
  literal? "scicert-finite-world-measurement-model/5" (← field? result "model_format")
  literal? modelPin (← field? result "model_digest")
  literal? study.targetId (← field? result "target_id")
  let axes := study.roster.projectionAxes
  let priorPoint ← readPoint axes (← field? result "prior_feasible_point")
  guard (PointOK axes.length (study.prior.map NamedRow.row) priorPoint)
  let names := study.worlds.map Prod.fst
  let records ← object? names (← field? f "worlds")
  let simulated ← object? names (← field? result "simulated_channels")
  let uncertainty ← object? names (← field? result "uncertainty_dependencies")
  let kind ← label? (← field? f "result_kind")
  literal? kind (← field? result "result_kind")
  guard (kind = "exact-attainable-set" ∨ kind = "outer-enclosure")
  let publicWitnesses ← object? names (← field? result
    (if kind = "exact-attainable-set" then "measurement_witnesses" else "relaxation_witnesses"))
  let compiled ← readAllWorlds study (fun (name, world) => do
    let .object publicRecord ← field? publicWitnesses name | none
    literal? world.source (← field? publicRecord "dynamics")
    let raw ← field? records name
    let pruned ← field? publicRecord "pruned_stage_prefixes"
    let trace ← readWorld study.roster world study.prior raw pruned
    StagedContinuousPublicDetails.check axes trace.checked (← field? simulated name) (← field? uncertainty name)
    return trace) study.worlds
  let readout := Readout.mk compiled.val compiled.property
  let exact := readout.exact
  guard (exact = (kind == "exact-attainable-set"))
  let priorBands ← array? band? (← field? result
    (if exact then "prior_target_intervals" else "prior_target_enclosure_intervals"))
  let fittedBands ← array? band? (← field? result
    (if exact then "identified_target_intervals" else "target_enclosure_intervals"))
  guard (priorBands = readout.bands false ∧ fittedBands = readout.bands true)
  return readout

def reconstruct (roster : Roster) (modelPin requestPin target : String)
    (model request finding witness : List UInt8) (observations dynamics : List (String × List UInt8)) :
    Option (Sigma Readout) := do
  let study ← StagedContinuousStudy.reconstruct model request observations dynamics modelPin target roster
  let result ← readWitnesses study modelPin requestPin (← read finding) (← read witness)
  return ⟨study, result⟩

theorem Readout.affine_image {study : Study} (r : Readout study) (conditioned : Bool) (y : ℝ) :
    (∃ cell ∈ r.reports, Attains (d := study.roster.projectionAxes.length)
      (cell.rows conditioned) cell.objective y) ↔
      AffineProjection.covers y (r.bands conditioned) := by
  apply intervals_iff
  intro report selected
  unfold Readout.reports at selected
  obtain ⟨world, _, used⟩ := List.mem_flatMap.mp selected
  obtain ⟨certified, _, rfl⟩ := List.mem_map.mp used
  rw [← world.trace.projectionDimension]
  cases conditioned
  · exact certified.cell.verified.checked.2.2.1
  · exact certified.cell.verified.checked.2.2.2

def PhysicalPossible (study : Study) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ world ∈ study.worlds, PhysicalAttains world.2 study.prior conditioned y

theorem Readout.physical_enclosed {study : Study} (r : Readout study) (conditioned : Bool) (y : ℝ) :
    PhysicalPossible study conditioned y → AffineProjection.covers y (r.bands conditioned) := by
  rintro ⟨entry, member, physical⟩
  rw [← r.rosterMatches] at member
  obtain ⟨world, enrolled, rfl⟩ := List.mem_map.mp member
  obtain ⟨leaf, checked, projected⟩ := world_encloses world.trace conditioned y physical
  apply (r.affine_image conditioned y).mp
  refine ⟨leaf.report, ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨world, enrolled, List.mem_map.mpr ⟨leaf, checked, rfl⟩⟩
  · rw [← world.trace.projectionDimension]
    exact projected

theorem Readout.physical_exact {study : Study} (r : Readout study) (conditioned : Bool) (y : ℝ)
    (exactReadout : r.exact = true) :
    AffineProjection.covers y (r.bands conditioned) ↔ PhysicalPossible study conditioned y := by
  refine ⟨?_, r.physical_enclosed conditioned y⟩
  intro covered
  obtain ⟨report, selected, projected⟩ := (r.affine_image conditioned y).mpr covered
  unfold Readout.reports at selected
  obtain ⟨world, enrolled, inWorld⟩ := List.mem_flatMap.mp selected
  obtain ⟨leaf, checked, rfl⟩ := List.mem_map.mp inWorld
  have exactWorld : ∀ leaf ∈ world.trace.checked, leaf.exact = true :=
    List.all_eq_true.mp (List.all_eq_true.mp exactReadout world enrolled)
  have affine : AffineAttains world.trace conditioned y := by
    refine ⟨leaf, checked, ?_⟩
    rw [world.trace.projectionDimension]
    exact projected
  refine ⟨(world.name, world.world), ?_, (world_attains_exactly world.trace conditioned y exactWorld).mp affine⟩
  rw [← r.rosterMatches]
  exact List.mem_map.mpr ⟨world, enrolled, rfl⟩

structure TargetReport where
  exact : Bool
  prior : List Band
  fitted : List Band
  deriving DecidableEq

def TargetReport.bands (r : TargetReport) : Bool → List Band
  | false => r.prior
  | true => r.fitted

def Readout.targetReport {study : Study} (r : Readout study) : TargetReport :=
  ⟨r.exact, r.bands false, r.bands true⟩

def targets (decoded : Option (Sigma Readout)) : Option TargetReport :=
  decoded.map fun r => r.2.targetReport

private theorem accepted_targets {decoded : Option (Sigma Readout)} {report : TargetReport}
    (same : targets decoded = some report) :
    ∃ study (r : Readout study), decoded = some ⟨study, r⟩ ∧ r.targetReport = report := by
  cases decoded with
  | none => simp [targets] at same
  | some checked => exact ⟨checked.1, checked.2, rfl, Option.some.inj same⟩

theorem exact_targets {decoded : Option (Sigma Readout)} {report : TargetReport}
    (same : targets decoded = some report) (exact : report.exact = true) :
    ∃ study (r : Readout study), decoded = some ⟨study, r⟩ ∧
      ∀ conditioned y, AffineProjection.covers y (report.bands conditioned) ↔
        PhysicalPossible study conditioned y := by
  obtain ⟨study, r, recovered, reported⟩ := accepted_targets same
  have zero : r.exact = true := (congrArg TargetReport.exact reported).trans exact
  refine ⟨study, r, recovered, fun conditioned y => ?_⟩
  rw [← reported]
  cases conditioned
  · exact r.physical_exact false y zero
  · exact r.physical_exact true y zero

theorem enclosed_targets {decoded : Option (Sigma Readout)} {report : TargetReport}
    (same : targets decoded = some report) :
    ∃ study (r : Readout study), decoded = some ⟨study, r⟩ ∧
      ∀ conditioned y, PhysicalPossible study conditioned y →
        AffineProjection.covers y (report.bands conditioned) := by
  obtain ⟨study, r, recovered, reported⟩ := accepted_targets same
  refine ⟨study, r, recovered, fun conditioned y => ?_⟩
  rw [← reported]
  cases conditioned
  · exact r.physical_enclosed false y
  · exact r.physical_enclosed true y

#print axioms Readout.affine_image
#print axioms Readout.physical_enclosed
#print axioms Readout.physical_exact
#print axioms exact_targets
#print axioms enclosed_targets
end SciCert.Statistics.StagedContinuousArchive
