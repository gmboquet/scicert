import SciCert.Wire.Fields

/-! Reconstruct the geological and present-day images of each selected fit
vertex from the original event, age–depth, material and transport documents.
The selected fit vertices and measurement of original byte digests are host
premises. The ordinary request has a closed schema. Version one checks the
arithmetic only. Version two also compares the registered receiver imports
with the recomputed images. This checker does not infer geological or field
correspondence or establish provenance of the selected fit. -/
namespace SciCert.Scientific.TimeGeologyTransfer

open SciCert.Wire

abbrev Point := Rat × Rat

structure SupportCell where
  index : Nat
  points : List Point
  deriving DecidableEq

structure Material where
  burial : Rat
  carbon : Rat
  sediment : Rat
  deriving DecidableEq

structure Continuation where
  targetAge : Rat
  duration : Rat
  quantities : Material
  deriving DecidableEq

structure Vertex where
  point : Point
  olderAge : Rat
  youngerAge : Rat
  duration : Rat
  quantities : Material
  present : Option Continuation
  deriving DecidableEq

structure Cell where
  index : Nat
  vertices : List Vertex
  deriving DecidableEq

structure History where
  id : String
  facies : String
  cells : List Cell
  deriving DecidableEq

structure Original where
  pin : String
  bytes : List UInt8

structure Arm where
  chronology : Original
  model : Original
  support : List (String × List SupportCell)

structure RegimeImport where
  caseId : String
  regime : String
  baseline : Original
  changed : Original

structure MappedInputs where
  mapPin : String
  calibration : Original
  registration : Original
  regimes : List RegimeImport

private def objectFields? : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def number? := Fields.rational? 96

private def pairOf? (read : Value → Option Rat) : Value → Option Point
  | .array [a, b] => do
    return (← read a, ← read b)
  | _ => none

private def pair? := pairOf? number?

private def valueAt (affine : Point) (coordinate : Rat) : Rat := affine.1 + affine.2 * coordinate

private def nonnegative (value : Material) : Bool :=
  decide (0 ≤ value.burial ∧ 0 ≤ value.carbon ∧ 0 ≤ value.sediment)

private def materialAt (opening rate : Material) (duration : Rat) : Material :=
  ⟨opening.burial + rate.burial * duration, opening.carbon + rate.carbon * duration,
    opening.sediment + rate.sediment * duration⟩

private def axis? : String → Option Point
  | "calendar-year-BP1950" => some (0, 1)
  | "calendar-kyr-BP1950" => some (0, 1000)
  | "calendar-Myr-BP1950" => some (0, 1000000)
  | "year-CE" => some (1950, -1)
  | _ => none

private def ageOnAxis (axis age : Point) : Point := (axis.1 + axis.2 * age.1, axis.2 * age.2)

private structure Event where
  depth : Rat
  side : String

private def event? (section id : String) (events : List Value) : Option Event := do
  let rows ← events.mapM (Fields.object? ["id", "section", "depth", "side", "family"])
  let [row] := rows.filter (fun row => (Fields.field? row "id" >>= text?) == some id) | none
  let get := Fields.field? row
  get "section" >>= Fields.literal? section
  let depth ← get "depth" >>= number?
  let side ← get "side" >>= text?
  guard (side ∈ ["unique", "shallower", "deeper"])
  return ⟨depth, side⟩

private structure Segment where
  bounds : Point
  startAge : Point
  endAge : Point
  contact : String

private def segment? (axis : Point) (value : Value) : Option Segment := do
  let fields ← Fields.object? ["depth", "start_age", "end_age", "contact"] value
  let get := Fields.field? fields
  let depth ← get "depth" >>= pair?
  guard (depth.1 < depth.2)
  let startAge ← get "start_age" >>= pair?
  let endAge ← get "end_age" >>= pair?
  let contact ← get "contact" >>= text?
  return ⟨depth, ageOnAxis axis startAge, ageOnAxis axis endAge, contact⟩

private def eventAffine? (event : Event) (profile : List Segment) : Option Point := do
  let depth := event.depth
  let adjacent := profile.filter fun s => decide (s.bounds.1 ≤ depth ∧ depth ≤ s.bounds.2)
  if let [_, deeper] := adjacent then
    guard (event.side ≠ "unique" ∨ deeper.contact ≠ "hiatus")
  let eligible := adjacent.filter fun s =>
    if event.side == "shallower" then decide (s.bounds.1 < depth)
    else if event.side == "deeper" then decide (depth < s.bounds.2)
    else true
  let s ← eligible.head?
  let t := (depth - s.bounds.1) / (s.bounds.2 - s.bounds.1)
  return (s.startAge.1 + t * (s.endAge.1 - s.startAge.1),
    s.startAge.2 + t * (s.endAge.2 - s.startAge.2))

private def material? (fields : List (String × Value)) (burial carbon sediment : String) : Option Material := do
  let get := Fields.field? fields
  return ⟨← get burial >>= number?, ← get carbon >>= number?, ← get sediment >>= number?⟩

private def laws? (value : Value) : Option (String × Material × Material) := do
  let fields ← Fields.object? ["facies_id", "opening_burial_m", "opening_carbon_kg", "opening_dry_sediment_kg",
    "burial_m_per_bp_year", "retained_carbon_kg_per_bp_year", "retained_dry_sediment_kg_per_bp_year"] value
  let facies ← Fields.field? fields "facies_id" >>= text?
  let opening ← material? fields "opening_burial_m" "opening_carbon_kg" "opening_dry_sediment_kg"
  let rate ← material? fields "burial_m_per_bp_year" "retained_carbon_kg_per_bp_year" "retained_dry_sediment_kg_per_bp_year"
  guard (nonnegative opening && nonnegative rate)
  return (facies, opening, rate)

private structure Policy where
  target : Rat
  rates : List (String × Value)
  regimes : List (String × String)

private def policy? (mapped : Bool) (frame section younger : String) (value : Value) : Option Policy := do
  let fields ← Fields.object? ["format", "frame", "section", "younger_event", "target_reference_id",
    "target_age_bp_years", "receivers", "assumptions_sha256", "rates_by_history"] value
  let get := Fields.field? fields
  get "format" >>= Fields.literal? (if mapped then "scicert-time-geology-present-transport/2"
    else "scicert-time-geology-present-transport/1")
  get "frame" >>= Fields.literal? frame
  get "section" >>= Fields.literal? section
  get "younger_event" >>= Fields.literal? younger
  let age ← get "target_age_bp_years" >>= number?
  guard (age ≤ 0)
  let rates ← get "rates_by_history" >>= objectFields?
  let regimes ← if mapped then
      get "receivers" >>= Fields.array? (fun value => do
        let row ← Fields.object? ["case_id", "regime_cell"] value
        return (← Fields.field? row "case_id" >>= text?, ← Fields.field? row "regime_cell" >>= text?))
    else do
      let _ ← get "receivers" >>= Fields.array? text?
      pure []
  return ⟨age, rates, regimes⟩

private def presentRate? (policy : Policy) (id : String) : Option (Rat × Material) := do
  let row ← policy.rates.lookup id >>= Fields.object?
    ["burial_change_m_per_bp_year", "carbon_change_kg_per_bp_year", "dry_sediment_change_kg_per_bp_year"]
  let rate ← material? row "burial_change_m_per_bp_year" "carbon_change_kg_per_bp_year"
    "dry_sediment_change_kg_per_bp_year"
  return (policy.target, rate)

private def vertex? (older younger : Point) (opening rate : Material)
    (present : Option (Rat × Material)) (point : Point) : Option Vertex := do
  let olderAge := valueAt older point.2
  let youngerAge := valueAt younger point.2
  let duration := olderAge - youngerAge
  guard (0 ≤ duration)
  let quantities := materialAt opening rate duration
  let continuation ← present.mapM fun (target, currentRate) => do
    let continuationDuration := youngerAge - target
    let current := materialAt quantities currentRate continuationDuration
    guard (0 ≤ continuationDuration ∧ nonnegative current)
    pure ({ targetAge := target, duration := continuationDuration, quantities := current } : Continuation)
  return ⟨point, olderAge, youngerAge, duration, quantities, continuation⟩

private def history? (section : String) (axis : Point) (older younger : Event)
    (materials : List (String × Value)) (present : Option Policy)
    (support : List (String × List SupportCell)) (row : List (String × Value)) : Option History := do
  let id ← Fields.field? row "id" >>= text?
  let selected ← support.lookup id
  guard (selected.length = (selected.map (·.index)).eraseDups.length)
  let sections ← Fields.field? row "sections" >>= objectFields?
  let profile ← sections.lookup section >>= Fields.array? (segment? axis)
  let olderAge ← eventAffine? older profile
  let youngerAge ← eventAffine? younger profile
  let (facies, opening, rate) ← materials.lookup id >>= laws?
  let continuation ← present.mapM (fun p => presentRate? p id)
  let cells ← selected.mapM fun cell => do
    guard (!cell.points.isEmpty)
    let vertices ← cell.points.mapM (vertex? olderAge youngerAge opening rate continuation)
    return ({ index := cell.index, vertices := vertices } : Cell)
  guard (cells.isEmpty || cells.any (fun cell => cell.vertices.any (fun vertex => decide (0 < vertex.duration))))
  return ⟨id, facies, cells⟩

private def arm? (section older younger : String) (materials : List (String × Value))
    (present : Option Policy) (limits : Limits) (arm : Arm) : Option (List History) := do
  let chronology ← Fields.decodeBytes (Fields.object?
    ["format", "request_id", "model", "calibration", "controls", "events", "contrasts"]) arm.chronology.bytes limits
  let get := Fields.field? chronology
  get "format" >>= Fields.literal? "scicert-joint-chronology-request/1"
  get "model" >>= Fields.literal? arm.model.pin
  let events ← get "events" >>= Fields.array? some
  let oldEvent ← event? section older events
  let youngEvent ← event? section younger events
  let model ← Fields.decodeBytes (Fields.object?
    ["format", "time_axis", "depth_axis", "deposition_parameter", "parameter_range", "histories"]) arm.model.bytes limits
  let modelField := Fields.field? model
  modelField "format" >>= Fields.literal? "scicert-joint-age-depth-histories/1"
  modelField "depth_axis" >>= Fields.literal? "metre-positive-down"
  let axis ← modelField "time_axis" >>= text? >>= axis?
  let historyRows ← modelField "histories" >>= Fields.array? (Fields.object? ["id", "sections"])
  let histories ← historyRows.mapM (history? section axis oldEvent youngEvent materials present arm.support)
  guard (List.Perm (arm.support.map Prod.fst) (histories.map (·.id)))
  return histories

/-- Derived material and time coordinates use the arithmetic wire limit. -/
private def importedVertex? (modern : Bool) (value : Value) : Option Vertex := do
  let keys := ["parameters", "older_age_bp_years", "younger_age_bp_years", "duration_bp_years", "burial_m",
    "retained_carbon_kg", "retained_dry_sediment_kg"]
  let fields ← Fields.object? (if modern then keys ++ ["target_age_bp_years", "extrapolation_duration_bp_years",
    "transported_burial_m", "transported_retained_carbon_kg", "transported_retained_dry_sediment_kg"]
    else keys) value
  let get := Fields.field? fields
  let read := Fields.rational? 8192
  let point ← get "parameters" >>= pairOf? read
  let olderAge ← get "older_age_bp_years" >>= read
  let youngerAge ← get "younger_age_bp_years" >>= read
  let duration ← get "duration_bp_years" >>= read
  let quantities : Material ← do
    return ⟨← get "burial_m" >>= read, ← get "retained_carbon_kg" >>= read, ← get "retained_dry_sediment_kg" >>= read⟩
  let present ← if modern then do
      let target ← get "target_age_bp_years" >>= read
      let elapsed ← get "extrapolation_duration_bp_years" >>= read
      let moved : Material ← do
        return ⟨← get "transported_burial_m" >>= read, ← get "transported_retained_carbon_kg" >>= read,
          ← get "transported_retained_dry_sediment_kg" >>= read⟩
      pure (some ({ targetAge := target, duration := elapsed, quantities := moved } : Continuation))
    else pure none
  return ⟨point, olderAge, youngerAge, duration, quantities, present⟩

private def importedCell? (modern : Bool) (value : Value) : Option Cell := do
  let row ← Fields.object? ["calibration_cell", "vertices"] value
  let index ← Fields.field? row "calibration_cell" >>= Fields.natural? 65535
  let vertices ← Fields.field? row "vertices" >>= Fields.array? (importedVertex? modern)
  return ⟨index, vertices⟩

private def checkImportedHistory (modern : Bool) (histories : List (String × Value))
    (expected : History) : Option Unit := do
  let row ← histories.lookup expected.id >>= Fields.object? ["facies_id", "cells"]
  Fields.field? row "facies_id" >>= Fields.literal? expected.facies
  let imported ← Fields.field? row "cells" >>= Fields.array? (importedCell? modern)
  let projected := if modern then expected.cells else expected.cells.map fun cell =>
    { cell with vertices := cell.vertices.map fun vertex => { vertex with present := none } }
  guard (imported = projected)

private def checkImport (limits : Limits) (plan : List (String × Value)) (slot : RegimeImport)
    (receiverId role chronology : String) (modern : Bool) (parameters : List String)
    (expected : List History) (input : Original) : Option Unit := do
  let planField := Fields.field? plan
  let record ← Fields.decodeBytes objectFields? input.bytes limits
  let get := Fields.field? record
  let keys := ["format", "case_id", "regime_cell", "receiver_id", "role", "chronology_sha256", "axis",
    "frame", "section", "older_event", "younger_event", "materials_sha256", "present_transport_sha256",
    "parameter_order", "histories"]
  guard (List.Perm (record.map Prod.fst) keys)
  get "format" >>= Fields.literal? "scicert-time-geology-receiver-input/2"
  get "case_id" >>= Fields.literal? slot.caseId
  get "regime_cell" >>= Fields.literal? slot.regime
  get "receiver_id" >>= Fields.literal? receiverId
  get "role" >>= Fields.literal? role
  get "chronology_sha256" >>= Fields.literal? chronology
  get "axis" >>= Fields.literal? "calendar-year-BP1950"
  let order ← get "parameter_order" >>= Fields.array? text?
  guard (order = parameters)
  for key in ["frame", "section", "older_event", "younger_event", "materials_sha256"] do
    let selected ← planField key >>= text?
    get key >>= Fields.literal? selected
  if modern then
    let selected ← planField "present_transport_sha256" >>= text?
    get "present_transport_sha256" >>= Fields.literal? selected
  else
    let .null ← get "present_transport_sha256" | none
    pure ()
  let histories ← get "histories" >>= objectFields?
  guard (List.Perm (histories.map Prod.fst) (expected.map (·.id)))
  for row in expected do
    checkImportedHistory modern histories row

private def parameterOrder? (limits : Limits) (calibration : Original) (arm : Arm) : Option (List String) := do
  let request ← Fields.decodeBytes objectFields? arm.chronology.bytes limits
  Fields.field? request "calibration" >>= Fields.literal? calibration.pin
  let curve ← Fields.decodeBytes objectFields? calibration.bytes limits
  Fields.field? curve "format" >>= Fields.literal? "scicert-shared-calibration-curve/1"
  let first ← Fields.field? curve "calibration_parameter" >>= text?
  let model ← Fields.decodeBytes objectFields? arm.model.bytes limits
  let second ← Fields.field? model "deposition_parameter" >>= text?
  return [first, second]

private def checkMappedInputs (limits : Limits) (plan : List (String × Value)) (mapped : MappedInputs)
    (policy : Option Policy) (baseline changed : Arm) (base change : List History) : Option Unit := do
  let get := Fields.field? plan
  get "link_map_sha256" >>= Fields.literal? mapped.mapPin
  get "receivers_sha256" >>= Fields.literal? mapped.registration.pin
  let frame ← get "frame" >>= text?
  let section ← get "section" >>= text?
  let registration ← Fields.decodeBytes (Fields.object? ["format", "frame", "section", "link_map_sha256", "receivers"])
    mapped.registration.bytes limits
  let register := Fields.field? registration
  register "format" >>= Fields.literal? "scicert-time-geology-receiver-registration/2"
  register "link_map_sha256" >>= Fields.literal? mapped.mapPin
  register "frame" >>= Fields.literal? frame
  register "section" >>= Fields.literal? section
  let cases ← register "receivers" >>= objectFields?
  guard (List.Perm (cases.map Prod.fst) (mapped.regimes.map (·.caseId)).eraseDups)
  let baseParameters ← parameterOrder? limits mapped.calibration baseline
  let changeParameters ← parameterOrder? limits mapped.calibration changed
  let mut modernSlots : List (String × String) := []
  for (caseId, value) in cases do
    let regimes ← objectFields? value
    let slots := mapped.regimes.filter (fun row => row.caseId == caseId)
    guard (List.Perm (regimes.map Prod.fst) (slots.map (·.regime)))
    for slot in slots do
      let row ← regimes.lookup slot.regime >>= Fields.object? ["receiver_id", "target", "inputs"]
      let receiverId ← Fields.field? row "receiver_id" >>= text?
      let target ← Fields.field? row "target" >>= text?
      guard (target ∈ ["geological", "present"])
      let modern := target == "present"
      if modern then
        modernSlots := (slot.caseId, slot.regime) :: modernSlots
      let inputs ← Fields.field? row "inputs" >>= Fields.object? ["baseline", "changed"]
      Fields.field? inputs "baseline" >>= Fields.literal? slot.baseline.pin
      Fields.field? inputs "changed" >>= Fields.literal? slot.changed.pin
      checkImport limits plan slot receiverId "baseline" baseline.chronology.pin modern baseParameters base slot.baseline
      checkImport limits plan slot receiverId "changed" changed.chronology.pin modern changeParameters change slot.changed
  match policy with
  | none => guard (modernSlots.isEmpty)
  | some selected => guard (!modernSlots.isEmpty ∧ List.Perm modernSlots selected.regimes)

/-- Check both arms from original model and policy bytes, at host-selected fit vertices. -/
def evaluateOriginals (request : List UInt8) (materials : Original) (present : Option Original)
    (baseline changed : Arm) (mapped : Option MappedInputs) (limits : Limits) : Option (List History × List History × Bool) := do
  let keys := ["format", "chronologies", "materials_sha256", "receivers_sha256", "present_transport_sha256",
    "frame", "section", "older_event", "younger_event"]
  let fields := if mapped.isSome then "link_map_sha256" :: keys else keys
  let request ← Fields.decodeBytes (Fields.object? fields) request limits
  let get := Fields.field? request
  let _ ← get "receivers_sha256" >>= text?
  get "format" >>= Fields.literal? (if mapped.isSome then "scicert-time-geology-transfer-request/2"
    else "scicert-time-geology-transfer-request/1")
  get "materials_sha256" >>= Fields.literal? materials.pin
  let frame ← get "frame" >>= text?
  let section ← get "section" >>= text?
  let older ← get "older_event" >>= text?
  let younger ← get "younger_event" >>= text?
  guard (older ≠ younger)
  let chronologies ← get "chronologies" >>= Fields.object? ["baseline", "changed"]
  Fields.field? chronologies "baseline" >>= Fields.literal? baseline.chronology.pin
  Fields.field? chronologies "changed" >>= Fields.literal? changed.chronology.pin
  let selectedPolicy ← get "present_transport_sha256"
  let policy ← match present with
    | none => do
      let .null := selectedPolicy | none
      pure none
    | some original => do
      Fields.literal? original.pin selectedPolicy
      some <$> Fields.decodeBytes (policy? mapped.isSome frame section younger) original.bytes limits
  let ledger ← Fields.decodeBytes (Fields.object? ["format", "frame", "section", "histories"]) materials.bytes limits
  let field := Fields.field? ledger
  field "format" >>= Fields.literal? "scicert-time-geology-materials/1"
  field "frame" >>= Fields.literal? frame
  field "section" >>= Fields.literal? section
  let laws ← field "histories" >>= objectFields?
  let base ← arm? section older younger laws policy limits baseline
  let change ← arm? section older younger laws policy limits changed
  let roster := ((base ++ change).map (·.id)).eraseDups
  guard (List.Perm (laws.map Prod.fst) roster)
  if let some p := policy then
    guard (List.Perm (p.rates.map Prod.fst) roster)
  if let some receivers := mapped then
    checkMappedInputs limits request receivers policy baseline changed base change
  let feasible := fun (rows : List History) => rows.any (fun history => !history.cells.isEmpty)
  return (base, change, feasible base && feasible change)

#print axioms evaluateOriginals
end SciCert.Scientific.TimeGeologyTransfer
