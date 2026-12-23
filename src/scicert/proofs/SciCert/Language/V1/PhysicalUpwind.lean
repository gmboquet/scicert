import SciCert.Wire.Fields

/-! Decode the typed declaration and original upwind evidence independently
of the host's arithmetic. The host supplies the source-to-declaration
lowering and authenticates the byte identities. -/
namespace SciCert.Language.V1.PhysicalUpwind

open SciCert.Wire

abbrev Band := Rat × Rat

structure Step where
  interval : Band
  courant : Rat
  flux : List Rat
  residuals : List Rat
  boundaryChange : Rat
  inventoryChange : Rat
  deriving DecidableEq

structure Report where
  state : String
  velocity : Rat
  inflow : Rat
  inventoryDimension : List Int
  fluxDimension : List Int
  inventory : List Rat
  initialMatches : Bool
  nonnegative : Bool
  steps : List Step
  deriving DecidableEq

structure Pins where
  source : String
  model : String
  mesh : String
  witness : String

private structure Spec where
  id : String
  state : String
  dimension : List Int
  motion : Rat
  space : Band
  clock : Band
  initial : Rat
  inflow : Rat

private def axisX : List Int := [1, 0, 0, 0, 0, 0, 0]
private def axisT : List Int := [0, 0, 1, 0, 0, 0, 0]
private def speedUnit : List Int := [1, 0, -1, 0, 0, 0, 0]

private def object? : Value → Option (List (String × Value))
  | .object entries => some entries
  | _ => none

private def get? (raw : Value) (field : String) : Option Value :=
  object? raw >>= (Fields.field? · field)

private def text? : Value → Option String
  | .string value => some value
  | _ => none

private def exactText? (raw : Value) (field expected : String) : Option Unit :=
  get? raw field >>= Fields.literal? expected

private def dim? (field : Value) : Option (List Int) := do
  let values ← Fields.array? (fun raw => match raw with
    | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
    | _ => none) field
  guard (values.length = 7)
  return values

private def quantity? (dim : List Int) (raw : Value) : Option Rat := do
  let fields ← Fields.object? ["value", "dimension"] raw
  guard ((← Fields.field? fields "dimension" >>= dim?) = dim)
  Fields.field? fields "value" >>= Fields.rational? 1024

private def domain? (axis : String) (dim : List Int) (rows : List Value) : Option Band := do
  let [row] := rows.filter (fun item => get? item "variable" == some (.string axis)) | none
  guard ((← get? row "dimension" >>= dim?) = dim)
  let lower ← get? row "lower" >>= quantity? dim
  let upper ← get? row "upper" >>= quantity? dim
  guard (lower < upper)
  return (lower, upper)

private def derivative? (raw : Value) (state axis : String) : Option Unit := do
  let fields ← Fields.object? ["kind", "state", "variable", "order"] raw
  let field := Fields.field? fields
  field "kind" >>= Fields.literal? "derivative"
  field "state" >>= Fields.literal? state
  field "variable" >>= Fields.literal? axis
  guard (field "order" = some (.integer 1))

private def reference? (raw : Value) (name : String) : Option Unit := do
  let fields ← Fields.object? ["kind", "name"] raw
  Fields.field? fields "kind" >>= Fields.literal? "reference"
  Fields.field? fields "name" >>= Fields.literal? name

private def law? (equation : Value) (state parameter : String) : Option Unit := do
  exactText? equation "family" "pde"
  let difference ← get? equation "expression" >>= Fields.object? ["kind", "left", "right"]
  Fields.field? difference "kind" >>= Fields.literal? "subtract"
  let time ← Fields.field? difference "left"
  derivative? time state "t"
  let neg ← Fields.field? difference "right" >>= Fields.object? ["kind", "value"]
  Fields.field? neg "kind" >>= Fields.literal? "negate"
  let flux ← Fields.field? neg "value" >>= Fields.object? ["kind", "left", "right"]
  Fields.field? flux "kind" >>= Fields.literal? "multiply"
  let speed ← Fields.field? flux "left"
  reference? speed parameter
  let spatial ← Fields.field? flux "right"
  derivative? spatial state "x"

private def condition? (rows : List Value) (kind state axis : String) (location : Rat)
    (axisDimension valueDimension : List Int) : Option Rat := do
  let [row] := rows.filter (fun item => get? item "kind" == some (.string kind)) | none
  guard (get? row "tolerance" = some .null)
  let coordinate ← get? row "at" >>= Fields.object? [axis]
  guard ((← Fields.field? coordinate axis >>= quantity? axisDimension) = location)
  let difference ← get? row "expression" >>= Fields.object? ["kind", "left", "right"]
  Fields.field? difference "kind" >>= Fields.literal? "subtract"
  let quantity ← Fields.field? difference "left"
  reference? quantity state
  let constant ← Fields.field? difference "right" >>= Fields.object? ["kind", "value"]
  Fields.field? constant "kind" >>= Fields.literal? "constant"
  let number ← Fields.field? constant "value" >>= quantity? valueDimension
  guard (0 ≤ number)
  return number

private def model? (pins : Pins) (raw : Value) : Option Spec := do
  let fields ← Fields.object? ["format", "model_id", "source_sha256", "upwind_mesh_sha256",
    "states", "parameters", "domains", "residuals", "constraints", "couplings", "time_variable"] raw
  let field := Fields.field? fields
  field "format" >>= Fields.literal? "scicert-language-physical-model/1"
  field "source_sha256" >>= Fields.literal? pins.source
  field "upwind_mesh_sha256" >>= Fields.literal? pins.mesh
  field "time_variable" >>= Fields.literal? "t"
  guard (field "couplings" = some (.array []))
  let id ← field "model_id" >>= text?
  let [state] ← field "states" >>= Fields.array? (Fields.object? ["name", "dimension"]) | none
  let name ← Fields.field? state "name" >>= text?
  let dimension ← Fields.field? state "dimension" >>= dim?
  let [parameter] ← field "parameters" >>= Fields.array? (Fields.object? ["name", "dimension", "value"]) | none
  let speed ← Fields.field? parameter "name" >>= text?
  guard ((← Fields.field? parameter "dimension" >>= dim?) = speedUnit)
  let motion ← Fields.field? parameter "value" >>= quantity? speedUnit
  guard (motion ≠ 0)
  let [equation] ← field "residuals" >>= Fields.array? some | none
  law? equation name speed
  let domains ← field "domains" >>= Fields.array? some
  guard (domains.length = 2)
  let space ← domain? "x" axisX domains
  let clock ← domain? "t" axisT domains
  let constraints ← field "constraints" >>= Fields.array? some
  guard (constraints.length = 2)
  let initial ← condition? constraints "initial" name "t" clock.1 axisT dimension
  let inflow ← condition? constraints "boundary" name "x"
    (if motion > 0 then space.1 else space.2) axisX dimension
  return ⟨id, name, dimension, motion, space, clock, initial, inflow⟩

private def roster? (raw : Value) (allowed : Nat) (domain : Band) : Option (List Rat) := do
  let ordered ← Fields.array? (Fields.rational? 1024) raw
  guard (2 ≤ ordered.length ∧ ordered.length ≤ allowed)
  guard (ordered.head? = some domain.1 ∧ ordered.getLast? = some domain.2)
  guard ((List.zipWith (fun a b => decide (a < b)) ordered (ordered.drop 1)).all id)
  return ordered

private def total (widths row : List Rat) : Rat :=
  (List.zipWith (· * ·) widths row).sum

private def step? (spec : Spec) (widths : List Rat) (minimum : Rat)
    (time : Band) (rows : List Rat × List Rat) : Option Step := do
  let duration := time.2 - time.1
  let courant := abs spec.motion * duration / minimum
  guard (courant ≤ 1)
  let upwind := if spec.motion > 0 then spec.inflow :: rows.1 else rows.1 ++ [spec.inflow]
  let flux := upwind.map (spec.motion * ·)
  let physical := List.zipWith (fun into out => duration * (into - out)) flux (flux.drop 1)
  let changed := List.zipWith (· - ·) rows.2 rows.1
  let residuals := List.zipWith (· - ·) (List.zipWith (· * ·) widths changed) physical
  let first ← flux.head?
  let last ← flux.getLast?
  return ⟨time, courant, flux, residuals, duration * (first - last), total widths rows.2 - total widths rows.1⟩

/-- Independently check request, mesh and complete witness against the upwind declaration. -/
def replay (pins : Pins) (model request mesh witness : List UInt8) (limits : Limits) : Option Report := do
  let spec ← Fields.decodeBytes (model? pins) model limits
  let target ← Fields.decodeBytes (Fields.object? ["format", "model", "model_source_sha256", "model_digest",
    "mesh_sha256", "witness_sha256", "time_levels_s"]) request limits
  let field := Fields.field? target
  field "format" >>= Fields.literal? "scicert-physical-upwind-request/1"
  field "model" >>= Fields.literal? spec.id
  field "model_source_sha256" >>= Fields.literal? pins.source
  field "model_digest" >>= Fields.literal? pins.model
  field "mesh_sha256" >>= Fields.literal? pins.mesh
  field "witness_sha256" >>= Fields.literal? pins.witness
  guard (pins.mesh ≠ pins.witness)
  let times ← field "time_levels_s" >>= (roster? · 128 spec.clock)
  let grid ← Fields.decodeBytes (Fields.object? ["format", "faces_m"]) mesh limits
  Fields.field? grid "format" >>= Fields.literal? "scicert-physical-upwind-mesh/1"
  let coordinates ← Fields.field? grid "faces_m" >>= (roster? · 257 spec.space)
  let widths := List.zipWith (· - ·) (coordinates.drop 1) coordinates
  let first ← widths.head?
  let minimum := widths.foldl min first
  let candidate ← Fields.decodeBytes (Fields.object?
    ["format", "model_digest", "mesh_sha256", "state", "time_levels_s", "cell_averages_si"]) witness limits
  let supply := Fields.field? candidate
  supply "format" >>= Fields.literal? "scicert-physical-upwind-witness/1"
  supply "model_digest" >>= Fields.literal? pins.model
  supply "mesh_sha256" >>= Fields.literal? pins.mesh
  supply "state" >>= Fields.literal? spec.state
  guard (supply "time_levels_s" = field "time_levels_s")
  let states ← supply "cell_averages_si" >>= Fields.array? (Fields.array? (Fields.rational? 1024))
  guard (states.length = times.length ∧ states.all (fun row => row.length == widths.length))
  let opening ← states.head?
  let steps ← ((times.zip (times.drop 1)).zip (states.zip (states.drop 1))).mapM fun (time, pair) =>
    step? spec widths minimum time pair
  return ⟨spec.state, spec.motion, spec.inflow, List.zipWith (· + ·) spec.dimension axisX,
    List.zipWith (· + ·) spec.dimension speedUnit, states.map (total widths),
    opening.all (spec.initial == ·), states.all (fun row => row.all (fun q => decide (0 ≤ q))), steps⟩

/-- Exact stencil acceptance, with the observed boundary term kept distinct. -/
def accepted (report : Report) : Bool :=
  report.initialMatches && report.nonnegative && report.steps.all (fun step =>
    step.residuals.all (· == 0) && step.boundaryChange == step.inventoryChange)

#print axioms replay
#print axioms accepted

end SciCert.Language.V1.PhysicalUpwind
