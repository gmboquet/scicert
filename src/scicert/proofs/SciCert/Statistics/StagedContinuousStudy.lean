import SciCert.Statistics.StagedContinuousOriginals

/-! Original inputs to the staged identified-set checker. Declared future
instruments are retained separately from the evidence used to condition it. -/
namespace SciCert.Statistics.StagedContinuousStudy

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineMeasurementOriginals (Document Fields inventory label? named priorRows read readFiles)
open AffineFeasibility (Row)
open StagedContinuousOriginals (Probe Trajectory readProbe readTrajectory)

abbrev Band := ℚ × ℚ

private def band? (raw : Value) : Option Band := do
  let .array [lower, upper] := raw | none
  let lo ← rational? 256 lower
  let hi ← rational? 256 upper
  guard (lo ≤ hi)
  return (lo, hi)

structure FittedProbe where
  source : String
  probe : Probe
  age : Band
  reading : Band
  deriving DecidableEq

structure PlannedProbe where
  source : String
  probe : Probe
  age : Band
  instrumentError : ℚ

structure World where
  source : String
  trajectory : Trajectory
  target : Probe
  fitted : List (String × FittedProbe)
  planned : List (String × PlannedProbe)

structure Roster where
  axes : List String
  constraints : List String
  channels : List String
  worlds : List String

structure NamedRow where
  role : List String
  row : Row
  deriving DecidableEq

structure Study where
  roster : Roster
  targetId : String
  targetChart : Measures.Unit
  prior : List NamedRow
  worlds : List (String × World)

def remainderAxis := "~target-remainder"

def Roster.projectionAxes (r : Roster) : List String := r.axes ++ [remainderAxis]

private def namedPrior (r : Roster) (bounds constraints : Fields) : Option (List NamedRow) := do
  let rows ← priorRows r.axes r.constraints bounds constraints
  let n := 2 * r.axes.length
  let a := List.replicate r.axes.length (0 : ℚ)
  let pad := fun (s : Row) => Row.mk (s.coeffs ++ [0]) s.bound
  let boundRoles := r.axes.flatMap fun axis => [["bound", axis, "upper"], ["bound", axis, "lower"]]
  let constraintRoles := r.constraints.map fun name => ["prior", name, "upper"]
  let boxes := List.zipWith NamedRow.mk boundRoles ((rows.take n).map pad)
  let restrictions := List.zipWith NamedRow.mk constraintRoles ((rows.drop n).map pad)
  return boxes ++ [⟨["bound", remainderAxis, "upper"], ⟨a ++ [1], 1⟩⟩,
    ⟨["bound", remainderAxis, "lower"], ⟨a ++ [-1], 1⟩⟩] ++ restrictions

private inductive Datum where
  | fitted (reading : Band)
  | planned (instrumentError : ℚ)

private structure Channel where
  name : String
  source : String
  type : Measures.Ty
  rawProbe : Value
  age : Band
  data : Datum

private def channel? (documents : List (String × Value)) (channels probes : Fields)
    (planned : List String) (name : String) : Option Channel := do
  let row ← object? ["quantity", "support", "unit", "source"] (← field? channels name)
  let quantity ← label? (← field? row "quantity")
  let support ← label? (← field? row "support")
  let chart ← MeasureSource.unit? 256 (← field? row "unit")
  let .string pin ← field? row "source" | none
  guard (Measures.digestSyntax pin)
  let probe ← field? probes name
  let p ← object? ["state", "support", "time_datum", "age", "structural_error", "calibration"] probe
  literal? support (← field? p "support")
  let .string datum ← field? p "time_datum" | none
  guard (Measures.digestSyntax datum)
  let keys := ["format", "channel", "quantity", "support", "unit", "time_datum", "time_unit",
    "age", "absolute_error"]
  let future := planned.contains name
  let raw ← object? (if future then keys else "value" :: keys) (← documents.lookup pin)
  let format := if future then "scicert-planned-channel-instrument/1"
    else "scicert-bounded-channel-observation/4"
  literal? format (← field? raw "format")
  literal? name (← field? raw "channel")
  literal? quantity (← field? raw "quantity")
  literal? support (← field? raw "support")
  literal? datum (← field? raw "time_datum")
  literal? "s" (← field? raw "time_unit")
  let age ← band? (← field? raw "age")
  let unit ← MeasureSource.unit? 256 (← field? raw "unit")
  guard (unit.type = chart.type)
  let absoluteError ← rational? 256 (← field? raw "absolute_error")
  let error := absoluteError * unit.scale
  let data ← if future then do
    guard (0 < error)
    pure (Datum.planned error)
  else do
    guard (0 ≤ error)
    let value ← rational? 256 (← field? raw "value")
    let center := value * unit.scale + unit.offset
    pure (Datum.fitted (center - error, center + error))
  return ⟨name, pin, chart.type, probe, age, data⟩

private def buildWorld (axes : List String) (targetType : Measures.Ty) (target : Value)
    (channels : List Channel) (pin : String) (trajectory : Trajectory) : Option World := do
  let target ← readProbe axes trajectory targetType false target
  let mut fitted := []
  let mut planned := []
  for c in channels do
    let probe ← readProbe axes trajectory c.type true c.rawProbe
    match c.data with
    | .fitted band => fitted := (c.name, FittedProbe.mk c.source probe c.age band) :: fitted
    | .planned error => planned := (c.name, PlannedProbe.mk c.source probe c.age error) :: planned
  return ⟨pin, trajectory, target, fitted.reverse, planned.reverse⟩

def readStudy (model request : Value) (observations dynamics : List (String × Value))
    (modelDigest target : String) (r : Roster) : Option Study := do
  let requestFields ← object? ["format", "model_digest", "target_id"] request
  literal? "scicert-joint-identification-request/1" (← field? requestFields "format")
  guard (Measures.digestSyntax modelDigest ∧ named target)
  literal? modelDigest (← field? requestFields "model_digest")
  literal? target (← field? requestFields "target_id")
  let keys := ["format", "model_id", "target_id", "target_coordinate", "nuisance_bounds",
    "nuisance_constraints", "channels", "worlds", "probes"]
  let .object fields := model | none
  let forecast := field? fields "forecast_channels"
  let m ← object? (if forecast.isSome then "forecast_channels" :: keys else keys) model
  literal? "scicert-finite-world-measurement-model/5" (← field? m "format")
  let _ ← label? (← field? m "model_id")
  literal? target (← field? m "target_id")
  let coord ← object? ["canonical_meaning", "display_unit", "chart"] (← field? m "target_coordinate")
  let _ ← label? (← field? coord "canonical_meaning")
  let _ ← label? (← field? coord "display_unit")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  guard (!r.axes.contains remainderAxis)
  let bounds ← inventory (← field? m "nuisance_bounds") r.axes 1
  let constraints ← inventory (← field? m "nuisance_constraints") r.constraints 0
  let prior ← namedPrior r bounds constraints
  let channels ← inventory (← field? m "channels") r.channels 1
  let probes ← object? ["target", "channels"] (← field? m "probes")
  let perChannel ← object? r.channels (← field? probes "channels")
  let targetProbe ← field? probes "target"
  let planned ← match forecast with
    | none => some []
    | some raw => array? label? raw
  guard (planned.Pairwise (· < ·) ∧ planned.all r.channels.contains)
  let enrolled ← r.channels.mapM (channel? observations channels perChannel planned)
  let obsPins := enrolled.map Channel.source
  guard (obsPins.Nodup ∧ (observations.map Prod.fst).Perm obsPins ∧ !obsPins.contains modelDigest)
  let worlds ← inventory (← field? m "worlds") r.worlds 2
  let selections ← r.worlds.mapM fun name => do
    let selection ← object? ["dynamics"] (← field? worlds name)
    let .string pin ← field? selection "dynamics" | none
    guard (Measures.digestSyntax pin ∧ !obsPins.contains pin ∧ pin ≠ modelDigest)
    return (name, pin)
  let suppliedPins := dynamics.map Prod.fst
  let selectedPins := selections.map Prod.snd
  guard (suppliedPins.Nodup ∧ suppliedPins.all selectedPins.contains)
  let laws ← dynamics.mapM fun (pin, raw) => do
    let trajectory ← readTrajectory r.axes raw
    return (pin, ← buildWorld r.axes chart.type targetProbe enrolled pin trajectory)
  let selected ← selections.mapM fun (name, pin) => do return (name, ← laws.lookup pin)
  return ⟨r, target, chart, prior, selected⟩

def reconstruct (model request : List UInt8) (observations dynamics : List (String × List UInt8))
    (modelDigest target : String) (roster : Roster) : Option Study := do
  readStudy (← read model) (← read request) (← readFiles observations) (← readFiles dynamics)
    modelDigest target roster

private theorem document_of_read {raw v} (h : read raw = some v) : Document raw v := by
  obtain ⟨parsed, doc, admissible, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc, admissible⟩

theorem reconstruct_sound {model request observations dynamics pin target roster result}
    (h : reconstruct model request observations dynamics pin target roster = some result) :
    ∃ m r os ds, Document model m ∧ Document request r ∧
      List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
        observations os ∧
      List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
        dynamics ds ∧
      readStudy m r os ds pin target roster = some result := by
  cases hm : read model <;> simp [reconstruct, hm] at h
  rename_i m
  cases hr : read request <;> simp [hr] at h
  rename_i r
  cases ho : readFiles observations <;> simp [ho] at h
  rename_i os
  cases hd : readFiles dynamics <;> simp [hd] at h
  rename_i ds
  exact ⟨m, r, os, ds, document_of_read hm, document_of_read hr,
    AffineMeasurementOriginals.readFiles_sound ho, AffineMeasurementOriginals.readFiles_sound hd, h⟩

#print axioms reconstruct_sound
end SciCert.Statistics.StagedContinuousStudy
