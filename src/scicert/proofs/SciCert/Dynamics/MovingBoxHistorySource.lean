import SciCert.Dynamics.MovingBoxHistory
import SciCert.Geometry.MovingGridSource

/-! Original-wire relation for a two-box strip on a nested exchange clock.
The common outer rectangle is fixed. Both interior dividers may move
independently. Each grid knot and divider crossing is an exchange boundary. -/
namespace SciCert.Dynamics.MovingBoxHistory.Source

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Geometry.MovingGrid (Bytes Fields Grid grid? qs txt wireLimits)
open SciCert.Geometry.MovingGrid.Source (ascii validNames)

private def number := rational? 256
abbrev Pair := ℚ × ℚ

structure Identity where
  request : String
  packet : String
  schedule : String
  model : String
  donor : String
  receiver : String

structure Originals where
  declaration : Bytes
  request : Bytes
  packet : Bytes
  schedule : Bytes
  model : Bytes
  donor : Bytes
  receiver : Bytes

structure Target where
  time : ℚ
  box : String
  maximum : ℚ
  deriving DecidableEq, Repr

structure Schedule where
  macroKnots : List ℚ
  exchanges : List ℚ

structure Impulse where
  time : ℚ
  signed : ℚ
  error : ℚ

structure Model where
  opening : Pair
  openingRadii : Pair
  exchangeError : ℚ
  events : List Impulse

structure Observation where
  interval : Pair
  directed : Pair
  event : Option ℚ
  closing : Pair

structure Radii where
  opening : Pair
  exchange : Pair
  event : Pair
  deriving DecidableEq, Repr

structure Row where
  interval : Pair
  weights : Pair
  directed : Pair
  event : Option ℚ
  prescribedImpulse : ℚ
  realizedImpulse : ℚ
  localBound : ℚ
  closing : Pair
  radii : Radii
  deriving DecidableEq, Repr

structure Result where
  opening : Pair
  openingRadii : Pair
  rows : List Row
  inventory : ℚ
  closing : Pair
  radii : Pair
  target : Target
  withinTolerance : Bool
  deriving DecidableEq, Repr

noncomputable def realPair (p : Pair) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

def StepConditions (row : Row) : Prop :=
  (0 ≤ row.weights.1 ∧ row.weights.1 ≤ 1) ∧ (0 ≤ row.weights.2 ∧ row.weights.2 ≤ 1) ∧
    |row.prescribedImpulse - row.realizedImpulse| ≤ row.localBound

instance (row : Row) : Decidable (StepConditions row) := by
  unfold StepConditions
  infer_instance

noncomputable def liftStep (row : Row) (eligible : StepConditions row) : Step where
  weights := realPair row.weights
  prescribed := (row.prescribedImpulse : ℝ)
  realized := (row.realizedImpulse : ℝ)
  bound := (row.localBound : ℝ)
  forward := by
    change (0 : ℝ) ≤ (row.weights.1 : ℝ) ∧ (row.weights.1 : ℝ) ≤ 1
    exact ⟨by exact_mod_cast eligible.1.1, by exact_mod_cast eligible.1.2⟩
  reverse := by
    change (0 : ℝ) ≤ (row.weights.2 : ℝ) ∧ (row.weights.2 : ℝ) ≤ 1
    exact ⟨by exact_mod_cast eligible.2.1.1, by exact_mod_cast eligible.2.1.2⟩
  compatible := by
    change |(row.prescribedImpulse : ℝ) - (row.realizedImpulse : ℝ)| ≤ (row.localBound : ℝ)
    simpa only [Rat.cast_abs, Rat.cast_sub] using
      (Rat.cast_le.mpr eligible.2.2 : ((|row.prescribedImpulse - row.realizedImpulse| : ℚ) : ℝ) ≤ _)

def canonicalDeclaration (moduleName version binding : String) (id : Identity) : Bytes :=
  ascii ("language \"1.0\";\nmodule " ++ moduleName ++ " version \"" ++ version ++ "\";\n" ++
    "import scicert.packages.dynamics version \"1.0\" as dyn;\n" ++
    "let result = \"Conservative closure on the original moving exchange schedule\";\n" ++
    "inference " ++ binding ++ " {\n    definition = dyn.moving_box_history(\n" ++
    "        request_digest = \"" ++ id.request ++ "\",\n" ++
    "        packet_digest = \"" ++ id.packet ++ "\",\n" ++
    "        geometry_request_digest = \"" ++ id.schedule ++ "\",\n" ++
    "        model_digest = \"" ++ id.model ++ "\"\n    );\n}\n")

private def pair? (left right : String) (v : Value) : Option Pair := do
  let f ← object? [left, right] v
  return (← number (← field? f left), ← number (← field? f right))

private def target? (id : Identity) (v : Value) : Option Target := do
  let f ← object? ["format", "geometry_request_digest", "model_digest", "target"] v
  literal? "scicert-moving-box-history-request/1" (← field? f "format")
  literal? id.schedule (← field? f "geometry_request_digest")
  literal? id.model (← field? f "model_digest")
  let t ← object? ["time_s", "box", "maximum_absolute_error_kg"] (← field? f "target")
  let box ← txt (← field? t "box")
  let limit ← number (← field? t "maximum_absolute_error_kg")
  guard ((box == "left" || box == "right") && 0 ≤ limit)
  return ⟨← number (← field? t "time_s"), box, limit⟩

private def schedule? (id : Identity) (v : Value) : Option Schedule := do
  let f ← object? ["format", "source_grid", "destination_grid", "macro_knots_s", "exchange_knots_s"] v
  literal? "scicert-moving-box-exchange-schedule-request/1" (← field? f "format")
  literal? id.donor (← field? f "source_grid")
  literal? id.receiver (← field? f "destination_grid")
  let macroKnots ← qs (← field? f "macro_knots_s")
  let exchanges ← qs (← field? f "exchange_knots_s")
  guard (2 ≤ macroKnots.length && 2 ≤ exchanges.length && exchanges.length ≤ 65 &&
    macroKnots.Pairwise (· < ·) && exchanges.Pairwise (· < ·) &&
    macroKnots.head? == exchanges.head? && macroKnots.getLast? == exchanges.getLast? &&
    macroKnots.all (fun time => exchanges.contains time))
  return ⟨macroKnots, exchanges⟩

private def impulse? (v : Value) : Option Impulse := do
  let f ← object? ["time_s", "signed_left_to_right_kg", "error_radius_kg"] v
  let error ← number (← field? f "error_radius_kg")
  guard (0 ≤ error)
  return ⟨← number (← field? f "time_s"), ← number (← field? f "signed_left_to_right_kg"), error⟩

private def model? (v : Value) : Option Model := do
  let f ← object? ["format", "opening_stocks_kg", "opening_error_radii_kg", "exchange_error_radius_kg", "events"] v
  literal? "scicert-moving-box-stock-model/1" (← field? f "format")
  let opening ← pair? "left" "right" (← field? f "opening_stocks_kg")
  let radii ← pair? "left" "right" (← field? f "opening_error_radii_kg")
  let defect ← number (← field? f "exchange_error_radius_kg")
  let events ← array? impulse? (← field? f "events")
  guard (0 ≤ radii.1 && 0 ≤ radii.2 && radii.1 ≤ opening.1 && radii.2 ≤ opening.2 && 0 ≤ defect &&
    (events.map Impulse.time).Pairwise (· < ·))
  return ⟨opening, radii, defect, events⟩

private def observation? (v : Value) : Option Observation := do
  let f ← object? ["interval_s", "directed_transfers_kg", "event_left_to_right_kg", "closing_stocks_kg"] v
  let [left, right] ← qs (← field? f "interval_s") | none
  let event ← match ← field? f "event_left_to_right_kg" with
    | .null => some none
    | value => some <$> number value
  return ⟨(left, right), ← pair? "left_to_right" "right_to_left" (← field? f "directed_transfers_kg"),
    event, ← pair? "left" "right" (← field? f "closing_stocks_kg")⟩

private def packet? (id : Identity) (v : Value) : Option (List Observation) := do
  let f ← object? ["format", "request_digest", "stages"] v
  literal? "scicert-moving-box-history-report/1" (← field? f "format")
  literal? id.request (← field? f "request_digest")
  array? observation? (← field? f "stages")

structure Strip where
  west : ℚ
  east : ℚ
  south : ℚ
  north : ℚ
  divider : List Pair

private def strip? (clock : List ℚ) (g : Grid) : Option Strip := do
  let [west, pivot, east] ← g.x.head? | none
  let [south, north] ← g.y.head? | none
  guard (0 < east - west && south < north && west < pivot && pivot < east &&
    g.x.length == g.times.length && g.y.length == g.times.length && g.times.length ≤ 32 &&
    g.times.Pairwise (· < ·) && g.times.head? == clock.head? && g.times.getLast? == clock.getLast? &&
    g.times.all (fun time => clock.contains time) && g.y.all (· == [south, north]) &&
    g.cells == [["left", "right"]])
  let pivots ← g.x.mapM fun row => do
    let [x0, x1, x2] := row | none
    guard (x0 == west && x2 == east && west < x1 && x1 < east)
    return x1
  return ⟨west, east, south, north, g.times.zip pivots⟩

private def dividerAt? (time : ℚ) : List Pair → Option ℚ
  | point :: next :: rest =>
    if point.1 ≤ time && time ≤ next.1 then
      some (point.2 + (next.2 - point.2) * (time - point.1) / (next.1 - point.1))
    else dividerAt? time (next :: rest)
  | _ => none

private def weights? (donor receiver : Strip) (interval : Pair) : Option Pair := do
  let a ← dividerAt? interval.1 donor.divider
  let b ← dividerAt? interval.2 donor.divider
  let c ← dividerAt? interval.1 receiver.divider
  let d ← dividerAt? interval.2 receiver.divider
  let l := a - c
  let r := b - d
  guard ((0 ≤ l && 0 ≤ r) || (l ≤ 0 && r ≤ 0))
  let donorLeft := (a + b) / 2 - donor.west
  let donorRight := donor.east - (a + b) / 2
  guard (0 < donorLeft && 0 < donorRight)
  let forward := ((max 0 l + max 0 r) / 2) / donorLeft
  let reverse := ((max 0 (-l) + max 0 (-r)) / 2) / donorRight
  guard (0 ≤ forward && forward ≤ 1 && 0 ≤ reverse && reverse ≤ 1)
  return (forward, reverse)

def combined (radii : Radii) : Pair :=
  (radii.opening.1 + radii.exchange.1 + radii.event.1, radii.opening.2 + radii.exchange.2 + radii.event.2)

private def enclosedNonnegative (stocks : Pair) (radii : Radii) : Bool :=
  (combined radii).1 ≤ stocks.1 && (combined radii).2 ≤ stocks.2

private def row? (model : Model) (donor receiver : Strip) (stocks : Pair) (radii : Radii)
    (interval : Pair) (observed : Observation) : Option Row := do
  guard (interval == observed.interval)
  let weights ← weights? donor receiver interval
  let actual := observed.directed
  let exactForward := stocks.1 * weights.1
  let exactReverse := stocks.2 * weights.2
  guard (0 ≤ actual.1 && actual.1 ≤ stocks.1 && 0 ≤ actual.2 && actual.2 ≤ stocks.2 &&
    |actual.1 - exactForward| + |actual.2 - exactReverse| ≤ model.exchangeError)
  let residual := (actual.1 - actual.2) - (exactForward - exactReverse)
  let transported := advance weights stocks residual
  let advanced : Radii := ⟨nextRadii weights radii.opening 0,
    nextRadii weights radii.exchange model.exchangeError, nextRadii weights radii.event 0⟩
  guard (enclosedNonnegative transported advanced)
  let (prescribed, measured, eventRadius) ←
    match model.events.find? (fun evt => evt.time == interval.2), observed.event with
    | none, none => some (0, 0, 0)
    | some event, some value => do
      guard (|value - event.signed| ≤ event.error)
      some (event.signed, value, event.error)
    | _, _ => none
  let closing := advance (0, 0) transported measured
  let widened : Radii := {advanced with event := nextRadii (0, 0) advanced.event eventRadius}
  guard (closing == observed.closing && enclosedNonnegative closing widened)
  return ⟨interval, weights, actual, observed.event, prescribed, residual + measured,
    model.exchangeError + eventRadius, closing, widened⟩

private def rows? (model : Model) (donor receiver : Strip) :
    List Pair → List Observation → Pair → Radii → Option (List Row × Pair × Radii)
  | [], [], stocks, radii => some ([], stocks, radii)
  | interval :: rest, observed :: tail, stocks, radii => do
    let row ← row? model donor receiver stocks radii interval observed
    let (later, closing, bound) ← rows? model donor receiver rest tail row.closing row.radii
    return (row :: later, closing, bound)
  | _, _, _, _ => none

/-- The host binds the cryptographic identities. The wire decoder and recurrence
recompute the result from all seven original byte strings in the kernel. -/
def evaluate (moduleName version binding : String) (id : Identity) (originals : Originals) : Option Result := do
  guard (validNames moduleName version binding &&
    originals.declaration == canonicalDeclaration moduleName version binding id)
  let target ← decodeBytes (target? id) originals.request wireLimits
  let clock ← decodeBytes (schedule? id) originals.schedule wireLimits
  let model ← decodeBytes model? originals.model wireLimits
  let observed ← decodeBytes (packet? id) originals.packet wireLimits
  let rawDonor ← decodeBytes grid? originals.donor wireLimits
  let rawReceiver ← decodeBytes grid? originals.receiver wireLimits
  guard (rawDonor.frame == rawReceiver.frame && rawDonor.datum == rawReceiver.datum && rawDonor.axes == rawReceiver.axes)
  let donor ← strip? clock.exchanges rawDonor
  let receiver ← strip? clock.exchanges rawReceiver
  guard (donor.west == receiver.west && donor.east == receiver.east && donor.south == receiver.south && donor.north == receiver.north)
  let finish ← clock.exchanges.getLast?
  guard (target.time == finish && model.events.all (fun event => clock.exchanges.tail.dropLast.contains event.time))
  let limits : Radii := ⟨model.openingRadii, (0, 0), (0, 0)⟩
  let (rows, closing, radii) ← rows? model donor receiver
    (clock.exchanges.zip clock.exchanges.tail) observed model.opening limits
  let bound := combined radii
  let selected := if target.box == "left" then bound.1 else bound.2
  return ⟨model.opening, model.openingRadii, rows, total model.opening, closing, bound, target, decide (selected ≤ target.maximum)⟩

structure EventReading where
  minimum : ℚ
  lower : ℚ
  upper : ℚ
  status : String
  deriving DecidableEq, Repr

private def ensembleCase? (v : Value) : Option (String × String × String) := do
  let row ← object? ["id", "history_request_digest", "history_report_digest"] v
  return (← txt (← field? row "id"), ← txt (← field? row "history_request_digest"),
    ← txt (← field? row "history_report_digest"))

private def eventMinimum? (id : Identity) (caseName : String) (target : Target)
    (v : Value) : Option ℚ := do
  let fields ← object? ["format", "sampling_request_digest", "cases", "event_target"] v
  literal? "scicert-moving-box-ensemble-request/1" (← field? fields "format")
  let rows ← array? ensembleCase? (← field? fields "cases")
  guard (rows.filter (fun row => row.1 == caseName) == [(caseName, id.request, id.packet)])
  let event ← object? ["receiver_grid_digest", "box", "time_s", "minimum_kg"] (← field? fields "event_target")
  literal? id.receiver (← field? event "receiver_grid_digest")
  literal? target.box (← field? event "box")
  let time ← number (← field? event "time_s")
  guard (time == target.time)
  number (← field? event "minimum_kg")

/-- The declared event uses the exact selected history, receiver and terminal clock. -/
def evaluateEvent (id : Identity) (caseName : String) (originalEnsemble : Bytes)
    (result : Result) : Option EventReading := do
  let minimum ← decodeBytes (eventMinimum? id caseName result.target) originalEnsemble wireLimits
  let (center, radius) := if result.target.box == "left" then (result.closing.1, result.radii.1)
    else (result.closing.2, result.radii.2)
  let lower := center - radius
  let upper := center + radius
  let status := if !result.withinTolerance then "UNRESOLVED_HISTORY" else
    if minimum ≤ lower then "CERTAIN_AT_OR_ABOVE" else
    if upper < minimum then "CERTAIN_BELOW" else "ENCLOSURE_STRADDLES_THRESHOLD"
  return ⟨minimum, lower, upper, status⟩

theorem stock_interval (actual center radius : ℝ) (bound : |actual - center| ≤ radius) :
    center - radius ≤ actual ∧ actual ≤ center + radius := by
  obtain ⟨lower, upper⟩ := abs_le.mp bound
  constructor <;> linarith

#print axioms liftStep
#print axioms stock_interval

end SciCert.Dynamics.MovingBoxHistory.Source
