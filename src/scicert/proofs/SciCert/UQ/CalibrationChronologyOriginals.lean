import SciCert.Wire.StableSort
import SciCert.Wire.ValueEquality
import SciCert.UQ.CalibrationChronologyMixture
import SciCert.UQ.CoupledChronologyOriginals
import SciCert.UQ.CalibratedSensitivityOriginals

/-! Recover the joint prior and derive the ordinary chronology child from the
same registered physical model and the complete original association table. -/
namespace SciCert.UQ.CalibrationChronologyOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffinePolygonMoments (Band)
open AffineMeasurementOriginals (Fields label? named)
open CalibrationChronologyMixture (Key Prior Query Roster)
open CalibratedSensitivityOriginals (Materials)

/-- Canonicalize object field order while retaining each original array and value. -/
def orderedValue : Nat → Value → Value
  | 0, v => v
  | d+1, .array xs => .array (xs.map (orderedValue d))
  | d+1, .object xs => .object ((xs.map fun (k,v) => (k,orderedValue d v)).stableSort (fun a b => a.1 ≤ b.1))
  | _+1, v => v

structure Registration where
  target : String
  physical : String
  calibrations : List (String × String)
  laws : List (String × String)
  modes : List (String × Band)
  first : String
  second : String
  event : Band
  withheld : List String
  steps : Nat
  future : Option Value
  ordered : Bool
  family : Bool
  probabilityQuery : Option Query
  priors : List (String × Prior)

def Registration.roster (r : Registration) : Roster :=
  ⟨r.calibrations.map Prod.fst,r.laws.map Prod.fst,r.modes.map Prod.fst,r.future.isSome,r.ordered⟩

private def sorted (v : Value) (minimum : Nat) : Option Fields := do
  let .object fs := v | none
  let ids := fs.map Prod.fst
  guard (minimum ≤ ids.length ∧ ids.length ≤ 64 ∧ ids.Nodup ∧ ids.all named)
  return fs.stableSort (fun a b => a.1 ≤ b.1)

private def readTable (roster : Roster) (value : Value) : Option Prior := do
  let blocks ← object? roster.calibrations value
  let weights ← roster.calibrations.mapM fun c => do
    let worlds ← object? roster.worlds (← field? blocks c)
    roster.worlds.mapM fun w => do
      let modes ← object? roster.modes (← field? worlds w)
      roster.modes.mapM fun m => do
        let weight ← rational? 256 (← field? modes m)
        guard (0 ≤ weight ∧ weight ≤ 1)
        return ((⟨c,w,m⟩ : Key),weight)
  let table := weights.flatten.flatten
  guard ((table.map Prod.snd).sum = 1)
  return table

private def readBand (v : Value) : Option Band := do
  let .array [a,b] := v | none
  let lo ← rational? 256 a
  let hi ← rational? 256 b
  guard (lo ≤ hi)
  return (lo,hi)

private def forecast? (value : Value) : Option Value := do
  let raw ← object? ["channel","unit","lower","upper","noise_law"] value
  let unit ← object? ["offset","scale","type"] (← field? raw "unit")
  let kindValue ← field? unit "type"
  let .object kind := kindValue | none
  let .string name ← field? kind "kind" | none
  guard (name = "difference" ∨ name = "point")
  let fields ← object? (if name = "point" then ["dimension","kind","origin"] else ["dimension","kind"]) kindValue
  let offset ← field? unit "offset"
  let scale ← field? unit "scale"
  let chart := Value.object [("offset",offset),("scale",scale),("type",.object (fields.stableSort (fun a b => a.1 ≤ b.1)))]
  return .object [("channel",← field? raw "channel"),("lower",← field? raw "lower"),("noise_law",← field? raw "noise_law"),
    ("unit",chart),("upper",← field? raw "upper")]

private def rangeQuery (value : Value) : Option Query := do
  let .object fs := value | none
  let .string quantity ← field? fs "quantity" | none
  let read := fun keys => object? ("quantity" :: keys) value
  match quantity with
  | "target_event" =>
    let _ ← read []
    return .target
  | "calibration" =>
    let f ← read ["calibration"]
    return .calibration (← label? (← field? f "calibration"))
  | "world" =>
    let f ← read ["world"]
    return .world (← label? (← field? f "world"))
  | "chronology_mode" =>
    let f ← read ["component"]
    return .mode (← label? (← field? f "component"))
  | "joint" =>
    let f ← read ["calibration","world"]
    return .pair (← label? (← field? f "calibration")) (← label? (← field? f "world"))
  | "joint_chronology" =>
    let f ← read ["calibration","world","component"]
    return .triple ⟨← label? (← field? f "calibration"),← label? (← field? f "world"),
      ← label? (← field? f "component")⟩
  | "future_reading" =>
    let _ ← read []
    return .forecast
  | "temporal_order" =>
    let f ← read ["direction"]
    let .string direction ← field? f "direction" | none
    match direction with
    | "first_before_second" => return .order .before
    | "second_before_first" => return .order .after
    | "simultaneous_readings" => return .order .tie
    | _ => none
  | _ => none

def registration (request : Value) (docs : Materials) (pin target : String) : Option Registration := do
  let .object wire := request | none
  let futureWire := wire.lookup "future_reading"
  let orderWire := wire.lookup "report_temporal_order"
  let familyWire := wire.lookup "prior_family"
  let queryWire := wire.lookup "probability_range_query"
  let req ← object? (["format","protocol_digest","target_id","steps","law","joint_priors","event",
    "withheld_channels","chronology"] ++ (if futureWire.isSome then ["future_reading"] else []) ++
    (if orderWire.isSome then ["report_temporal_order"] else []) ++
    (if familyWire.isSome then ["prior_family"] else []) ++
    (if queryWire.isSome then ["probability_range_query"] else [])) request
  let validOrder : Bool := match orderWire with
    | none | some (.bool true) => true
    | _ => false
  let validFamily : Bool := match familyWire with
    | none | some (.string "convex-hull-of-joint-priors/v1") => true
    | _ => false
  guard (validOrder && validFamily)
  literal? "scicert-coupled-calibration-mixture-posterior-request/4" (← field? req "format")
  literal? "joint-calibration-world-chronology-prior/conditionally-independent-triangular-readings/v1" (← field? req "law")
  literal? pin (← field? req "protocol_digest")
  literal? target (← field? req "target_id")
  guard (Measures.digestSyntax pin && named target)
  let protocol ← object? ["format","target_id","physical_model","calibrations"] (← docs.lookup pin)
  literal? "scicert-coupled-calibration-mixture/1" (← field? protocol "format")
  literal? target (← field? protocol "target_id")
  let .string physical ← field? protocol "physical_model" | none
  guard (Measures.digestSyntax physical)
  let physicalDoc ← docs.lookup physical
  let laws ← CalibratedPosteriorStudy.lawRoster physicalDoc target
  let .object fields := physicalDoc | none
  let channels ← sorted (← field? fields "channels") 1
  let calibrations ← (← sorted (← field? protocol "calibrations") 2).mapM fun (id,val) => do
    let .string wrapper := val | none
    guard (Measures.digestSyntax wrapper)
    let original ← CalibratedSensitivityOriginals.inputsForRequest docs target wrapper request (some physical)
    let .object wrapperFields := original.wrapper | none
    let _ ← object? (channels.map Prod.fst) (← field? wrapperFields "calibrations")
    return (id,wrapper)
  guard ((calibrations.map Prod.snd).Nodup)
  let spec ← object? ["first","second","windows"] (← field? req "chronology")
  let first ← label? (← field? spec "first")
  let second ← label? (← field? spec "second")
  let windows ← sorted (← field? spec "windows") 1
  let modes ← windows.mapM fun (name,v) => return (name,← readBand v)
  let event ← object? ["lower","upper"] (← field? req "event")
  let event ← readBand (.array [← field? event "lower",← field? event "upper"])
  let held ← CalibratedPosteriorStudy.withheld? (← field? req "withheld_channels")
  let steps ← natural? 4096 (← field? req "steps")
  guard (0 < steps)
  let future ← match futureWire with
    | none => pure none
    | some v => some <$> forecast? v
  let query ← match queryWire with
    | none => pure none
    | some v => some <$> rangeQuery v
  let base : Registration := ⟨target,physical,calibrations,laws,modes,first,second,event,held,steps,future,
    orderWire.isSome,familyWire.isSome,query,[]⟩
  if let some selected := query then
    guard (base.family ∧ selected ∈ base.roster.queries)
  let priors ← (← sorted (← field? req "joint_priors") 1).mapM fun (name,v) =>
    return (name,← readTable base.roster v)
  return {base with priors := priors}

/-- Equal auxiliary weights compute the unweighted cells. The scientific
weights remain the original three-way prior applied by the final aggregation. -/
def activeModes (r : Registration) : List String :=
  r.roster.modes.filter fun mode =>
    r.priors.any fun (_,p) => p.any fun (cell,w) => cell.mode == mode && decide (0 < w)

def childRequest (r : Registration) (request : Value) (calibration : String) : Option Value := do
  let wrapper ← r.calibrations.lookup calibration
  let .object fields := request | none
  let raw ← object? ["first","second","windows"] (← field? fields "chronology")
  let windows ← sorted (← field? raw "windows") 1
  let event ← object? ["lower","upper"] (← field? fields "event")
  let lo ← field? event "lower"
  let hi ← field? event "upper"
  let event := Value.object [("lower",lo),("upper",hi)]
  let active := activeModes r
  guard (active ≠ [])
  let modeWeights := Value.object (r.roster.modes.map fun mode =>
    (mode,.string (if active.contains mode then "1/" ++ toString active.length else "0/1")))
  let worldWeights := Value.object (r.laws.map fun (world,_) => (world,modeWeights))
  let historyWeights := Value.object (r.laws.map fun (world,_) => (world,.string ("1/" ++ toString r.laws.length)))
  let chronology := Value.object [("first",.string r.first),("second",.string r.second),("windows",.object windows),
    ("world_weights",worldWeights)]
  let format :=
    if r.ordered then
      if r.future.isSome then "scicert-coupled-history-posterior-request/15" else "scicert-coupled-history-posterior-request/14"
    else if r.future.isSome then "scicert-coupled-history-posterior-request/8" else "scicert-coupled-history-posterior-request/6"
  return .object ([("chronology_prior",chronology),("event",event),("format",.string format)] ++
    (r.future.toList.map (fun v => ("future_reading",v))) ++
    [("history_priors",.object [("integration",historyWeights)]),
    ("law",.string "world-conditional-lag-mixture/conditionally-independent-triangular-readings/v1"),
    ("model_digest",.string wrapper),("steps",.integer (Int.ofNat r.steps)),("target_id",.string r.target),
    ("withheld_channels",← field? fields "withheld_channels")])

end SciCert.UQ.CalibrationChronologyOriginals
