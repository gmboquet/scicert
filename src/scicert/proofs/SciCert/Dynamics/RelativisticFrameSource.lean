import SciCert.Wire.Fields

/-! Byte-bound arithmetic for the independently selected, normalized flat chart
pair. Reopening the original packet checks its numeric and coordinate claims
under that selected model. -/
namespace SciCert.Dynamics.RelativisticFrameSource

open SciCert.Wire SciCert.Wire.Fields

abbrev Fields := List (String × Value)
abbrev Vector := List ℚ
abbrev Matrix := List Vector

private def limits : Limits := ⟨250000, 32, 30000, 8192⟩

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def boolean? : Value → Option Bool
  | .bool b => some b
  | _ => none

private def entries? : Value → Option Fields
  | .object fields => some fields
  | _ => none

private def number? (bits : Nat) (fields : Fields) (name : String) : Option ℚ :=
  (field? fields name).bind (rational? bits)

private def vector? (n bits : Nat) (value : Value) : Option Vector := do
  let row ← array? (rational? bits) value
  guard (row.length = n)
  return row

private def matrix? (n bits : Nat) (value : Value) : Option Matrix := do
  let rows ← array? (vector? n bits) value
  guard (rows.length = n)
  return rows

private def fieldVector? (n bits : Nat) (fields : Fields) (name : String) : Option Vector :=
  (field? fields name).bind (vector? n bits)

private def dot (a b : Vector) : ℚ :=
  (List.zipWith (· * ·) a b).sum

private def act (matrix : Matrix) (v : Vector) : Vector :=
  matrix.map (fun row => dot row v)

private def transpose (matrix : Matrix) : Matrix :=
  (List.range matrix.length).map fun column => matrix.map fun row => row[column]?.getD 0

private def mul (a b : Matrix) : Matrix :=
  let columns := transpose b
  a.map (fun row => columns.map (dot row))

private def lower : Vector → Vector
  | [] => []
  | time :: spatial => -time :: spatial

private def delta (a b : Vector) : Vector :=
  List.zipWith (fun first second => second - first) a b

private def interval (v : Vector) : ℚ := dot v (lower v)

private def metric (n : Nat) : Matrix :=
  (List.range n).map fun row => lower ((List.range n).map fun column => if row = column then 1 else 0)

private def det : Nat → Matrix → ℚ
  | 0, _ => 1
  | n + 1, first :: rest =>
      (first.zipIdx.map fun (coefficient, column) =>
        let minor := rest.map fun row => row.take column ++ row.drop (column + 1)
        (if column % 2 = 0 then coefficient else -coefficient) * det n minor).sum
  | _n + 1, [] => 0

private def relation (v : Vector) : String :=
  let squared := interval v
  if squared > 0 then "spacelike"
  else if v.all (· == 0) then "coincident"
  else
    let direction := if v.headD 0 > 0 then "future" else "past"
    direction ++ (if squared < 0 then "-timelike" else "-null")

private def roles? (reference : String) : Option (List String) :=
  if reference == "flat-1+1-c-equals-1" then some ["coordinate-time", "position"]
  else if reference == "flat-3+1-c-equals-1" then some ["coordinate-time", "position-x", "position-y", "position-z"]
  else none

private def coordinateTable? (n : Nat) (v : Value) : Option (List (String × Vector)) := do
  let rows ← entries? v
  guard (0 < rows.length && rows.length ≤ 64)
  rows.mapM fun (name, value) => do return (name, ← vector? n 256 value)

private def checkedCoordinates (n : Nat) (transform : Matrix) (source : List (String × Vector))
    (reported : Value) : Option (List (String × Vector)) := do
  let rows ← object? (source.map Prod.fst) reported
  source.mapM fun (name, a) => do
    let fields ← object? ["A", "B"] (← field? rows name)
    let b := act transform a
    guard ((← fieldVector? n 256 fields "A") = a && (← fieldVector? n 4096 fields "B") = b)
    return (name, b)

structure Pair where
  name : String
  first : String
  second : String
  relation : String

private def pair? (value : Value) : Option Pair := do
  let fields ← object? ["id", "first", "second", "causal_relation"] value
  return ⟨← text? (← field? fields "id"), ← text? (← field? fields "first"),
    ← text? (← field? fields "second"), ← text? (← field? fields "causal_relation")⟩

structure CheckedPair where
  pair : Pair
  displacement : Vector

private def checkedPairs (n : Nat) (source destination : List (String × Vector))
    (declared reported : Value) : Option (List (String × CheckedPair)) := do
  let pairs ← array? pair? declared
  guard (0 < pairs.length && pairs.length ≤ 32)
  let rows ← object? (pairs.map Pair.name) reported
  pairs.mapM fun pair => do
    let a := delta (← source.lookup pair.first) (← source.lookup pair.second)
    let b := delta (← destination.lookup pair.first) (← destination.lookup pair.second)
    let squared := interval a
    let kind := relation a
    guard (squared = interval b && kind = relation b && kind = pair.relation)
    let fields ← object? ["first", "second", "delta_A", "delta_B", "interval", "causal_relation",
      "coordinate_order_reverses"] (← field? rows pair.name)
    literal? pair.first (← field? fields "first")
    literal? pair.second (← field? fields "second")
    literal? kind (← field? fields "causal_relation")
    let reversed ← boolean? (← field? fields "coordinate_order_reverses")
    guard (reversed = decide (a.headD 0 * b.headD 0 < 0) &&
      (← fieldVector? n 4096 fields "delta_A") = a &&
      (← fieldVector? n 4096 fields "delta_B") = b &&
      (← number? 4096 fields "interval") = squared)
    return (pair.name, ⟨pair, b⟩)

private def energy (stress : Matrix) (velocity : Vector) : ℚ :=
  dot (lower velocity) (act stress (lower velocity))

private def checkStressAndObservers (n : Nat) (transform : Matrix) (request report : Fields) : Option Unit := do
  let stressA ← matrix? n 256 (← field? request "stress_energy_A")
  guard (transpose stressA = stressA)
  let stressB := mul (mul transform stressA) (transpose transform)
  guard ((← matrix? n 4096 (← field? report "stress_energy_B")) = stressB)
  let observers ← entries? (← field? request "observer_velocities_A")
  guard (0 < observers.length && observers.length ≤ 16)
  let readings ← object? (observers.map Prod.fst) (← field? report "observer_energies_in_either_chart")
  for (name, value) in observers do
    let u ← vector? n 256 value
    guard (0 < u.headD 0 && interval u = -1)
    let e := energy stressA u
    guard (e = energy stressB (act transform u) && e = (← number? 4096 readings name))
  return ()

private def checkClock (destinationChart : String) (pairs : List (String × CheckedPair))
    (declared reported : Value) : Option Unit := do
  match declared with
  | .null =>
    match reported with
    | .null => some ()
    | _ => none
  | _ =>
    let keys := ["format", "id", "worldline", "observer_frame", "chart", "causal_relation"]
    let clock ← object? keys declared
    let result ← object? ("elapsed" :: keys) reported
    for field in keys do
      literal? (← text? (← field? clock field)) (← field? result field)
    literal? "scicert-proper-time-model/0.1" (← field? clock "format")
    literal? "B" (← field? clock "observer_frame")
    literal? destinationChart (← field? clock "chart")
    literal? "future-timelike" (← field? clock "causal_relation")
    let worldline ← text? (← field? clock "worldline")
    let edge ← pairs.lookup worldline
    guard (edge.pair.relation = "future-timelike" && edge.displacement.tail.all (· == 0)
      && (← number? 4096 result "elapsed") = edge.displacement.headD 0)

private def request? (value : Value) : Option Fields := do
  let fields ← object? ["format", "reference", "metric", "adopted_transform", "pairs",
    "event_coordinates_A", "proper_time", "stress_energy_A", "observer_velocities_A"] value
  literal? "scicert-relativity-causal-graph/1" (← field? fields "format")
  return fields

private def report? (requestIdentity : String) (value : Value) : Option Fields := do
  let packet ← object? ["format", "request_digest", "report"] value
  literal? "scicert-relativity-causal-graph-report/1" (← field? packet "format")
  literal? requestIdentity (← field? packet "request_digest")
  object? ["source_chart", "destination_chart", "events", "event_coordinates", "proper_time",
    "stress_energy_B", "observer_energies_in_either_chart"] (← field? packet "report")

/-- Reopen the selected graph request and packet and check the complete flat
chart result. The fixed dimensions and signs are part of the wire profile. -/
def replay (requestIdentity : String) (requestBytes packetBytes : List UInt8) : Option Unit := do
  let request ← decodeBytes request? requestBytes limits
  let report ← decodeBytes (report? requestIdentity) packetBytes limits
  let roles ← roles? (← text? (← field? request "reference"))
  let n := roles.length
  let g := metric n
  guard ((← matrix? n 256 (← field? request "metric")) = g)
  let adopted ← object? ["source_frame", "source_chart", "destination_frame", "destination_chart",
    "coordinate_roles", "matrix", "time_orientation"] (← field? request "adopted_transform")
  literal? "A" (← field? adopted "source_frame")
  literal? "B" (← field? adopted "destination_frame")
  literal? "future" (← field? adopted "time_orientation")
  let sourceChart ← text? (← field? adopted "source_chart")
  let destinationChart ← text? (← field? adopted "destination_chart")
  guard (sourceChart ≠ destinationChart && (← array? text? (← field? adopted "coordinate_roles")) = roles)
  literal? sourceChart (← field? report "source_chart")
  literal? destinationChart (← field? report "destination_chart")
  let transform ← matrix? n 256 (← field? adopted "matrix")
  guard (mul (mul (transpose transform) g) transform = g && det n transform = 1 &&
    0 < (transform.headD []).headD 0)
  let coordsA ← coordinateTable? n (← field? request "event_coordinates_A")
  let coordsB ← checkedCoordinates n transform coordsA (← field? report "event_coordinates")
  let pairs ← checkedPairs n coordsA coordsB (← field? request "pairs") (← field? report "events")
  checkStressAndObservers n transform request report
  checkClock destinationChart pairs (← field? request "proper_time") (← field? report "proper_time")

#print axioms replay
end SciCert.Dynamics.RelativisticFrameSource
