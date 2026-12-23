import SciCert.Scientific.Measures
import SciCert.Wire.Fields
import SciCert.Wire.StableSort

/-! Original endpoint requests for the sparse polynomial multirate verifier.
Decode the exact physical units and shared original model, bind the original
component grid to each trajectory, and recover the merged affine segments. -/
namespace SciCert.Dynamics.NonlinearMultirateEndpointSource

open SciCert.Wire SciCert.Wire.Fields

abbrev Band := Rat × Rat
abbrev UnitVector := List Int

private def timeUnit : UnitVector := [0, 0, 1, 0, 0, 0, 0]
private def inputRat? := rational? 48
private def maxKnots : Nat := 257

structure State where
  name : String
  unit : UnitVector
  domain : Band
  scale : Rat
  deriving DecidableEq

structure Term where
  powers : List Nat
  coefficient : Rat
  deriving DecidableEq

structure Model where
  datum : String
  states : List State
  equations : List (List Term)

structure Request where
  horizon : Band
  initial : List Band
  grids : List (List Rat)
  mergedGrid : List Rat
  endpoint : String
  tolerance : Rat

structure Trajectory where
  values : List (List Rat)

def Trajectory.openingValues (trajectory : Trajectory) : List Rat :=
  trajectory.values.map fun values => values.head?.getD 0

private def name? : Value → Option String
  | .string name => do
    let first :: rest := name.toList | none
    guard (first.isAlpha && rest.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.') && name.length ≤ 80)
    return name
  | _ => none

private def digest? : Value → Option String
  | .string pin => if SciCert.Scientific.Measures.digestSyntax pin then some pin else none
  | _ => none

private def exponent? : Value → Option Int
  | .integer exponent => if -127 ≤ exponent ∧ exponent ≤ 127 then some exponent else none
  | _ => none

private def unit? (value : Value) : Option UnitVector := do
  let exponents ← array? exponent? value
  guard (exponents.length = 7)
  return exponents

def interval? (bits : Nat) : Value → Option Band
  | .array [lower, upper] => do
    let lo ← rational? bits lower
    let hi ← rational? bits upper
    guard (lo ≤ hi)
    return (lo, hi)
  | _ => none

private def state? (value : Value) : Option State := do
  let fields ← object? ["name", "unit", "domain", "error_scale"] value
  let name ← field? fields "name" >>= name?
  let unit ← field? fields "unit" >>= unit?
  let domain ← field? fields "domain" >>= interval? 48
  let scale ← field? fields "error_scale" >>= inputRat?
  guard (domain.1 < domain.2 ∧ 0 < scale)
  return ⟨name, unit, domain, scale⟩

private def coefficientUnit (target : State) (states : List State) (powers : List Nat) : UnitVector :=
  let derivativeUnit := List.zipWith (· - ·) target.unit timeUnit
  (states.zip powers).foldl (fun units (state, power) =>
    List.zipWith (fun axis basis => axis - (power : Int) * basis) units state.unit) derivativeUnit

private def term? (target : State) (states : List State) (value : Value) : Option Term := do
  let fields ← object? ["coefficient", "unit", "powers"] value
  let powers ← field? fields "powers" >>= array? (natural? 5)
  guard (powers.length = states.length ∧ powers.sum ≤ 5)
  let unit ← field? fields "unit" >>= unit?
  guard (unit = coefficientUnit target states powers)
  let coefficient ← field? fields "coefficient" >>= inputRat?
  guard (coefficient ≠ 0)
  return ⟨powers, coefficient⟩

private def equation? (states : List State) (target : State) (value : Value) : Option (List Term) := do
  let fields ← object? ["derivative_of", "terms"] value
  field? fields "derivative_of" >>= literal? target.name
  let terms ← field? fields "terms" >>= array? (term? target states)
  guard (terms.length ≤ 32 ∧ (terms.map Term.powers).Nodup)
  return terms

def model? (value : Value) : Option Model := do
  let fields ← object? ["format", "spatial_scope", "time_datum", "time_unit", "states", "rhs"] value
  field? fields "format" >>= literal? "scicert-nonlinear-coupled-ode/1"
  field? fields "spatial_scope" >>= literal? "lumped-no-spatial-discretization"
  field? fields "time_unit" >>= literal? "s"
  let datum ← field? fields "time_datum" >>= digest?
  let states ← field? fields "states" >>= array? state?
  guard (2 ≤ states.length ∧ states.length ≤ 6 ∧ (states.map State.name).Nodup)
  let .array equations ← field? fields "rhs" | none
  guard (equations.length = states.length)
  let polynomials ← (states.zip equations).mapM fun (state, equation) => equation? states state equation
  return ⟨datum, states, polynomials⟩

private def grid? (horizon : Band) (state : State) (value : Value) : Option (List Rat) := do
  let fields ← object? ["name", "knots"] value
  field? fields "name" >>= literal? state.name
  let grid ← field? fields "knots" >>= array? inputRat?
  guard (2 ≤ grid.length ∧ grid.length ≤ maxKnots ∧ grid.Pairwise (· < ·))
  guard (grid.head? = some horizon.1 ∧ grid.getLast? = some horizon.2)
  return grid

def request? (model : Model) (modelPin : String) (value : Value) : Option Request := do
  let fields ← object? ["format", "model_digest", "horizon", "initial_intervals", "component_grids", "endpoint"] value
  field? fields "format" >>= literal? "scicert-multirate-enclosure-request/1"
  field? fields "model_digest" >>= literal? modelPin
  let horizon ← field? fields "horizon" >>= interval? 48
  guard (horizon.1 < horizon.2)
  let names := model.states.map State.name
  let intervals ← field? fields "initial_intervals" >>= object? names
  let initial ← names.mapM fun name => field? intervals name >>= interval? 48
  let .array rows ← field? fields "component_grids" | none
  guard (rows.length = model.states.length)
  let grids ← (model.states.zip rows).mapM fun (state, grid) => grid? horizon state grid
  let mergedGrid := grids.flatten.eraseDups.stableSort (fun a b => decide (a ≤ b))
  let workPerStep := (model.equations.flatten.map fun term => (term.powers.sum + 1) ^ 2).sum
  guard (mergedGrid.length ≤ maxKnots ∧ (mergedGrid.length - 1) * workPerStep ≤ 300000)
  let target ← field? fields "endpoint" >>= object? ["name", "maximum_absolute_error"]
  let endpoint ← field? target "name" >>= name?
  let tolerance ← field? target "maximum_absolute_error" >>= inputRat?
  guard (names.contains endpoint ∧ 0 ≤ tolerance)
  return ⟨horizon, initial, grids, mergedGrid, endpoint, tolerance⟩

private def component? (state : State) (grid : List Rat) (value : Value) : Option (List Rat) := do
  let fields ← object? ["name", "unit", "knots", "values"] value
  field? fields "name" >>= literal? state.name
  let unit ← field? fields "unit" >>= unit?
  let knots ← field? fields "knots" >>= array? inputRat?
  let values ← field? fields "values" >>= array? inputRat?
  guard (unit = state.unit ∧ knots = grid ∧ values.length = grid.length)
  return values

def trajectory? (model : Model) (request : Request) (modelPin requestPin : String)
    (value : Value) : Option Trajectory := do
  let fields ← object? ["format", "model_digest", "request_digest", "interpolation", "components"] value
  field? fields "format" >>= literal? "scicert-multirate-linear-trajectory/1"
  field? fields "model_digest" >>= literal? modelPin
  field? fields "request_digest" >>= literal? requestPin
  field? fields "interpolation" >>= literal? "continuous-linear-per-component"
  let .array rows ← field? fields "components" | none
  guard (rows.length = model.states.length)
  let values ← ((model.states.zip request.grids).zip rows).mapM fun ((state, grid), row) => component? state grid row
  return ⟨values⟩

structure Segment where
  interval : Band
  left : List Rat
  right : List Rat
  deriving DecidableEq

def LinkedSegments : List Segment → Prop
  | [] => True
  | [_] => True
  | first :: next :: rest => first.interval.2 = next.interval.1 ∧ first.right = next.left ∧ LinkedSegments (next :: rest)

private def joinSamples (snapshots : List (Rat × List Rat)) : List Segment :=
  List.zipWith (fun left right => ⟨(left.1, right.1), left.2, right.2⟩) snapshots (snapshots.drop 1)

private theorem linked_joinSamples (snapshots : List (Rat × List Rat)) : LinkedSegments (joinSamples snapshots) := by
  induction snapshots with
  | nil => trivial
  | cons first tail ih =>
    cases tail with
    | nil => trivial
    | cons middle tail =>
      cases tail with
      | nil => trivial
      | cons last tail => exact ⟨rfl, rfl, ih⟩

private def interpolateFrom? (time : Rat) (left : Rat × Rat) : List (Rat × Rat) → Option Rat
  | [] => none
  | right :: remaining =>
    if time ≤ right.1 then do
      guard (left.1 ≤ time ∧ left.1 < right.1)
      return left.2 + (time - left.1) * (right.2 - left.2) / (right.1 - left.1)
    else interpolateFrom? time right remaining

def segments? (request : Request) (trajectory : Trajectory) : Option (List Segment) := do
  let samples := List.zipWith List.zip request.grids trajectory.values
  let values ← request.mergedGrid.mapM fun time => do
    let components ← samples.mapM fun sample => do
      let left :: rest := sample | none
      interpolateFrom? time left rest
    return (time, components)
  let segments := joinSamples values
  let initial ← segments.head?
  let terminal ← segments.getLast?
  guard (initial.interval.1 = request.horizon.1 ∧ terminal.interval.2 = request.horizon.2 ∧
    initial.left = trajectory.openingValues)
  return segments

theorem segments_cover {request : Request} {trajectory : Trajectory} {segments : List Segment}
    (accepted : segments? request trajectory = some segments) :
    LinkedSegments segments ∧ (segments.head?.map (fun row => row.interval.1)) = some request.horizon.1 ∧
      (segments.getLast?.map (fun row => row.interval.2)) = some request.horizon.2 ∧
      (segments.head?.map Segment.left) = some trajectory.openingValues := by
  unfold segments? at accepted
  obtain ⟨values, _, next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨initial, fromStart, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨terminal, fromEnd, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨checked, within, issued⟩ := Option.bind_eq_some_iff.mp next
  cases checked
  obtain ⟨start, finish, opening⟩ := (Option.guard_eq_some' ()).mp within
  rw [← Option.some.inj issued]
  refine ⟨linked_joinSamples values, ?_, ?_, ?_⟩
  · simpa only [fromStart, Option.map_some] using congrArg some start
  · simpa only [fromEnd, Option.map_some] using congrArg some finish
  · simpa only [fromStart, Option.map_some] using congrArg some opening

/-- A run of an already decoded original model. Attachment digests are
computed by the host and compared inside each original document. -/
structure OriginalRun (model : Model) (requestBytes trajectoryBytes : List UInt8) (limits : Limits)
    (modelPin requestPin : String) where
  request : Request
  trajectory : Trajectory
  decodedRequest : decodeBytes (request? model modelPin) requestBytes limits = some request
  decodedTrajectory : decodeBytes (trajectory? model request modelPin requestPin) trajectoryBytes limits = some trajectory

def checkedRun? (model : Model) (requestBytes trajectoryBytes : List UInt8) (limits : Limits)
    (modelPin requestPin : String) : Option (OriginalRun model requestBytes trajectoryBytes limits modelPin requestPin) :=
  match readRequest : decodeBytes (request? model modelPin) requestBytes limits with
  | none => none
  | some request =>
    match readTrajectory : decodeBytes (trajectory? model request modelPin requestPin) trajectoryBytes limits with
    | none => none
    | some trajectory => some ⟨request, trajectory, readRequest, readTrajectory⟩

structure OriginalInputs (modelBytes requestBytes trajectoryBytes : List UInt8) (limits : Limits)
    (modelPin requestPin : String) where
  model : Model
  decodedModel : decodeBytes model? modelBytes limits = some model
  run : OriginalRun model requestBytes trajectoryBytes limits modelPin requestPin

def checkedInputs? (modelBytes requestBytes trajectoryBytes : List UInt8) (limits : Limits)
    (modelPin requestPin : String) : Option (OriginalInputs modelBytes requestBytes trajectoryBytes limits modelPin requestPin) :=
  match readModel : decodeBytes model? modelBytes limits with
  | none => none
  | some model => (checkedRun? model requestBytes trajectoryBytes limits modelPin requestPin).map
    fun run => ⟨model, readModel, run⟩

#print axioms checkedRun?
#print axioms checkedInputs?
#print axioms segments?
#print axioms segments_cover

end SciCert.Dynamics.NonlinearMultirateEndpointSource
