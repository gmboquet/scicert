import SciCert.Wire.Fields

/-! Original-byte decoding for owned scientific chart declarations and requests. -/
namespace SciCert.General.ScientificTypeSource

open SciCert.Wire SciCert.Wire.Fields

def string? : Value → Option String
  | .string text => some text
  | _ => none

def asciiLetter (character : Char) : Bool :=
  ('A' ≤ character && character ≤ 'Z') || ('a' ≤ character && character ≤ 'z')

def identifierSyntax (text : String) : Bool :=
  match text.toList with
  | [] => false
  | first :: rest =>
    asciiLetter first && rest.length < 128 && rest.all (fun character =>
      asciiLetter character || ('0' ≤ character && character ≤ '9') ||
      character = '_' || character = '.' || character = ':' || character = '/' || character = '-')

def digestSyntax (text : String) : Bool :=
  let characters := text.toList
  characters.take 7 == ['s', 'h', 'a', '2', '5', '6', ':'] &&
    (characters.drop 7).length == 64 &&
    (characters.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

structure ChartDeclaration where
  identifier : String
  domain : String
  metersPerCoordinate : ℚ
  scale_positive : 0 < metersPerCoordinate
  deriving DecidableEq, Repr

/-- Decode the complete chart declaration, including exact field sets and a
positive rational scale. No producer JSON or Python value is trusted here. -/
def chart? (bits : Nat) (value : Value) : Option ChartDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "chart" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["domain", "meters_per_coordinate"] (← field? fields "payload")
  let domain ← string? (← field? payload "domain")
  if !identifierSyntax domain then none
  let scale ← rational? bits (← field? payload "meters_per_coordinate")
  if positive : 0 < scale then
    some ⟨identifier, domain, scale, positive⟩
  else none

/-- Decode exactly seven bounded integer SI exponents. This is deliberately
separate from the rational-valued dimension decoder used by unit scales. -/
def siExponents? (value : Value) : Option (List Int) := do
  let exponents ← array? (fun entry => match entry with
    | .integer exponent => if -127 ≤ exponent ∧ exponent ≤ 127 then some exponent else none
    | _ => none) value
  if exponents.length = 7 then some exponents else none

structure DimensionDeclaration where
  identifier : String
  exponents : List Int
  deriving DecidableEq, Repr

def dimension? (value : Value) : Option DimensionDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "dimension" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["exponents"] (← field? fields "payload")
  some ⟨identifier, ← siExponents? (← field? payload "exponents")⟩

structure AffineUnitDeclaration where
  identifier : String
  dimension : List Int
  scale : ℚ
  offset : ℚ
  scale_nonzero : scale ≠ 0
  deriving DecidableEq, Repr

def affineUnit? (bits : Nat) (value : Value) : Option AffineUnitDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "affine-unit" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["dimension", "scale", "offset"] (← field? fields "payload")
  let dimension ← siExponents? (← field? payload "dimension")
  let scale ← rational? bits (← field? payload "scale")
  let offset ← rational? bits (← field? payload "offset")
  if nonzero : scale ≠ 0 then some ⟨identifier, dimension, scale, offset, nonzero⟩ else none

def matrix? (bits dimension : Nat) (value : Value) : Option (List (List ℚ)) := do
  let rows ← array? (array? (rational? bits)) value
  if rows.length = dimension ∧ rows.all (fun row => row.length = dimension) then some rows else none

def vector? (bits dimension : Nat) (value : Value) : Option (List ℚ) := do
  let entries ← array? (rational? bits) value
  if entries.length = dimension then some entries else none

def determinant : List (List ℚ) → ℚ
  | [[a]] => a
  | [[a, b], [c, d]] => a * d - b * c
  | [[a, b, c], [d, e, f], [g, h, i]] =>
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
  | _ => 0

def identityFrameMatrix (dimension : Nat) : List (List ℚ) :=
  (List.range dimension).map fun row =>
    (List.range dimension).map fun column => if row = column then 1 else 0

structure FrameDeclaration where
  identifier : String
  dimension : Nat
  parent : Option String
  matrix : List (List ℚ)
  translation : List ℚ
  nonsingular : determinant matrix ≠ 0
  root_identity : parent = none →
    matrix = identityFrameMatrix dimension ∧ translation = List.replicate dimension 0
  deriving DecidableEq, Repr

def frame? (bits : Nat) (value : Value) : Option FrameDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "frame" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["dimension", "parent", "transform"] (← field? fields "payload")
  let dimension ← natural? 3 (← field? payload "dimension")
  if dimension = 0 then none
  let parent ← match ← field? payload "parent" with
    | .null => some none
    | other => do
      let name ← string? other
      if identifierSyntax name then some (some name) else none
  let transform ← object? ["matrix", "translation"] (← field? payload "transform")
  let matrix ← matrix? bits dimension (← field? transform "matrix")
  let translation ← vector? bits dimension (← field? transform "translation")
  if nonsingular : determinant matrix ≠ 0 then
    if rootIdentity : parent = none →
        matrix = identityFrameMatrix dimension ∧ translation = List.replicate dimension 0 then
      some ⟨identifier, dimension, parent, matrix, translation, nonsingular, rootIdentity⟩
    else none
  else none

structure VectorDeclaration where
  identifier : String
  length : Nat
  unit : List Int
  frame : String
  domain : String
  length_positive : 0 < length
  deriving DecidableEq, Repr

def vectorDeclaration? (value : Value) : Option VectorDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "vector" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["length", "unit", "frame", "domain"] (← field? fields "payload")
  let length ← natural? 4096 (← field? payload "length")
  let unit ← siExponents? (← field? payload "unit")
  let frame ← string? (← field? payload "frame")
  if !identifierSyntax frame then none
  let domain ← string? (← field? payload "domain")
  if !identifierSyntax domain then none
  if positive : 0 < length then some ⟨identifier, length, unit, frame, domain, positive⟩ else none

structure TensorDeclaration where
  identifier : String
  rows : Nat
  columns : Nat
  unit : List Int
  rowFrame : String
  columnFrame : String
  rowDomain : String
  columnDomain : String
  rows_positive : 0 < rows
  columns_positive : 0 < columns
  deriving DecidableEq, Repr

def tensorDeclaration? (value : Value) : Option TensorDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "tensor" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["rows", "columns", "unit", "row_frame", "column_frame", "row_domain", "column_domain"] (← field? fields "payload")
  let rows ← natural? 4096 (← field? payload "rows")
  let columns ← natural? 4096 (← field? payload "columns")
  let unit ← siExponents? (← field? payload "unit")
  let rowFrame ← string? (← field? payload "row_frame")
  if !identifierSyntax rowFrame then none
  let columnFrame ← string? (← field? payload "column_frame")
  if !identifierSyntax columnFrame then none
  let rowDomain ← string? (← field? payload "row_domain")
  if !identifierSyntax rowDomain then none
  let columnDomain ← string? (← field? payload "column_domain")
  if !identifierSyntax columnDomain then none
  if rowsPositive : 0 < rows then
    if columnsPositive : 0 < columns then
      some ⟨identifier, rows, columns, unit, rowFrame, columnFrame, rowDomain, columnDomain, rowsPositive, columnsPositive⟩
    else none
  else none

structure BoundaryConditionDeclaration where
  kind : String
  valueUnit : List Int
  deriving DecidableEq, Repr

def boundaryCondition? (value : Value) : Option BoundaryConditionDeclaration := do
  let fields ← object? ["kind", "value_unit"] value
  let kind ← string? (← field? fields "kind")
  if kind ≠ "dirichlet/v1" ∧ kind ≠ "neumann/v1" then none
  some ⟨kind, ← siExponents? (← field? fields "value_unit")⟩

structure BoundaryDeclaration where
  identifier : String
  domain : String
  regions : List String
  conditions : List BoundaryConditionDeclaration
  regions_nonempty : regions ≠ []
  lengths_equal : conditions.length = regions.length
  regions_nodup : regions.Nodup
  deriving DecidableEq, Repr

def boundaryDeclaration? (value : Value) : Option BoundaryDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "boundary" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["domain", "regions", "conditions"] (← field? fields "payload")
  let domain ← string? (← field? payload "domain")
  if !identifierSyntax domain then none
  let regions ← array? (fun entry => do
    let region ← string? entry
    if identifierSyntax region then some region else none) (← field? payload "regions")
  let conditions ← array? boundaryCondition? (← field? payload "conditions")
  if nonempty : regions ≠ [] then
    if aligned : conditions.length = regions.length then
      if unique : regions.Nodup then
        some ⟨identifier, domain, regions, conditions, nonempty, aligned, unique⟩
      else none
    else none
  else none

structure SpaceDeclaration where
  identifier : String
  dimension : Nat
  unit : List Int
  frame : String
  domain : String
  boundary : String
  extent : Int
  dimension_positive : 0 < dimension
  extent_positive : 0 < extent
  deriving DecidableEq, Repr

def spaceDeclaration? (value : Value) : Option SpaceDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "space" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["dimension", "unit", "frame", "domain", "boundary", "extent"] (← field? fields "payload")
  let dimension ← natural? 3 (← field? payload "dimension")
  let unit ← siExponents? (← field? payload "unit")
  let frame ← string? (← field? payload "frame")
  if !identifierSyntax frame then none
  let domain ← string? (← field? payload "domain")
  if !identifierSyntax domain then none
  let boundary ← string? (← field? payload "boundary")
  if !identifierSyntax boundary then none
  let extentValue ← field? payload "extent"
  let extent ← match extentValue with
    | .integer extent => some extent
    | _ => none
  if dimensionPositive : 0 < dimension then
    if extentPositive : 0 < extent then
      some ⟨identifier, dimension, unit, frame, domain, boundary, extent, dimensionPositive, extentPositive⟩
    else none
  else none

structure FunctionSpaceDeclaration where
  identifier : String
  domain : String
  valueType : String
  regularity : String
  regularity_supported : regularity ∈ ["measurable/v1", "continuous/v1", "sobolev-h1/v1", "h-div/v1"]
  deriving DecidableEq, Repr

def functionSpaceDeclaration? (value : Value) : Option FunctionSpaceDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "function-space" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["domain", "value_type", "regularity"] (← field? fields "payload")
  let domain ← string? (← field? payload "domain")
  if !identifierSyntax domain then none
  let valueType ← string? (← field? payload "value_type")
  if !identifierSyntax valueType then none
  let regularity ← string? (← field? payload "regularity")
  if supported : regularity ∈ ["measurable/v1", "continuous/v1", "sobolev-h1/v1", "h-div/v1"] then
    some ⟨identifier, domain, valueType, regularity, supported⟩
  else none

def normWeightValid (kind : String) (weight : Option ℚ) : Prop :=
  match weight with
  | none => kind = "euclidean/v1"
  | some value => kind ≠ "euclidean/v1" ∧ 0 < value

instance (kind : String) (weight : Option ℚ) : Decidable (normWeightValid kind weight) := by
  cases weight with
  | none => exact inferInstanceAs (Decidable (kind = "euclidean/v1"))
  | some value => exact inferInstanceAs (Decidable (kind ≠ "euclidean/v1" ∧ 0 < value))

structure NormDeclaration where
  identifier : String
  space : String
  kind : String
  weight : Option ℚ
  kind_supported : kind ∈ ["euclidean/v1", "weighted-euclidean/v1", "energy/v1", "l2-squared/v1"]
  weight_valid : normWeightValid kind weight
  deriving DecidableEq, Repr

def normDeclaration? (bits : Nat) (value : Value) : Option NormDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "norm" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["space", "kind", "weight"] (← field? fields "payload")
  let space ← string? (← field? payload "space")
  if !identifierSyntax space then none
  let kind ← string? (← field? payload "kind")
  let weightValue ← field? payload "weight"
  let weight ← match weightValue with
    | .null => some none
    | value => do
      let parsed ← rational? bits value
      some (some parsed)
  if supported : kind ∈ ["euclidean/v1", "weighted-euclidean/v1", "energy/v1", "l2-squared/v1"] then
    if valid : normWeightValid kind weight then
      some ⟨identifier, space, kind, weight, supported, valid⟩
    else none
  else none

structure RandomVariableDeclaration where
  identifier : String
  space : String
  law : String
  outputUnit : List Int
  deriving DecidableEq, Repr

def randomVariableDeclaration? (value : Value) : Option RandomVariableDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "random-variable" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["space", "law", "output_unit"] (← field? fields "payload")
  let space ← string? (← field? payload "space")
  if !identifierSyntax space then none
  let law ← string? (← field? payload "law")
  if !identifierSyntax law then none
  some ⟨identifier, space, law, ← siExponents? (← field? payload "output_unit")⟩

structure LawDeclaration where
  identifier : String
  family : String
  parameterSpace : String
  sampleSpace : String
  deriving DecidableEq, Repr

def lawDeclaration? (value : Value) : Option LawDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "law" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["family", "parameter_space", "sample_space"] (← field? fields "payload")
  let family ← string? (← field? payload "family")
  if !identifierSyntax family then none
  let parameterSpace ← string? (← field? payload "parameter_space")
  if !identifierSyntax parameterSpace then none
  let sampleSpace ← string? (← field? payload "sample_space")
  if !identifierSyntax sampleSpace then none
  some ⟨identifier, family, parameterSpace, sampleSpace⟩

structure ConstitutiveDeclaration where
  identifier : String
  process : String
  state : String
  driving : String
  material : String
  flux : String
  process_supported : process ∈ ["fourier-conduction/v1", "darcy-flow/v1"]
  deriving DecidableEq, Repr

def constitutiveDeclaration? (value : Value) : Option ConstitutiveDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "constitutive" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["process", "state", "driving", "material", "flux"] (← field? fields "payload")
  let process ← string? (← field? payload "process")
  let state ← string? (← field? payload "state")
  if !identifierSyntax state then none
  let driving ← string? (← field? payload "driving")
  if !identifierSyntax driving then none
  let material ← string? (← field? payload "material")
  if !identifierSyntax material then none
  let flux ← string? (← field? payload "flux")
  if !identifierSyntax flux then none
  if supported : process ∈ ["fourier-conduction/v1", "darcy-flow/v1"] then
    some ⟨identifier, process, state, driving, material, flux, supported⟩
  else none

structure ProcessDeclaration where
  identifier : String
  process : String
  stateSpace : String
  fluxSpace : String
  constitutive : String
  source : String
  residual : String
  process_supported : process ∈ ["steady-conservation/v1"]
  deriving DecidableEq, Repr

def processDeclaration? (value : Value) : Option ProcessDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "process" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["process", "state_space", "flux_space", "constitutive", "source", "residual"] (← field? fields "payload")
  let process ← string? (← field? payload "process")
  let stateSpace ← string? (← field? payload "state_space")
  if !identifierSyntax stateSpace then none
  let fluxSpace ← string? (← field? payload "flux_space")
  if !identifierSyntax fluxSpace then none
  let constitutive ← string? (← field? payload "constitutive")
  if !identifierSyntax constitutive then none
  let source ← string? (← field? payload "source")
  if !identifierSyntax source then none
  let residual ← string? (← field? payload "residual")
  if !identifierSyntax residual then none
  if supported : process ∈ ["steady-conservation/v1"] then
    some ⟨identifier, process, stateSpace, fluxSpace, constitutive, source, residual, supported⟩
  else none

def identifierString? (value : Value) : Option String := do
  let text ← string? value
  if identifierSyntax text then some text else none

def contextEntries? : Value → Option (List (String × String))
  | .object entries => entries.mapM (fun entry => do
      if !identifierSyntax entry.1 then none
      some ⟨entry.1, ← identifierString? entry.2⟩)
  | _ => none

structure ModelDeclaration where
  identifier : String
  space : String
  law : String
  boundary : String
  processes : List String
  context : List (String × String)
  processes_nodup : processes.Nodup
  deriving DecidableEq, Repr

def modelDeclaration? (value : Value) : Option ModelDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "model" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["space", "law", "boundary", "processes", "context"] (← field? fields "payload")
  let space ← identifierString? (← field? payload "space")
  let law ← identifierString? (← field? payload "law")
  let boundary ← identifierString? (← field? payload "boundary")
  let processes ← array? identifierString? (← field? payload "processes")
  let context ← contextEntries? (← field? payload "context")
  if unique : processes.Nodup then
    some ⟨identifier, space, law, boundary, processes, context, unique⟩
  else none

def optionalIdentifier? : Value → Option (Option String)
  | .null => some none
  | value => do
    let identifier ← identifierString? value
    some (some identifier)

structure TargetDeclaration where
  identifier : String
  model : String
  outputUnit : List Int
  mode : String
  existence : String
  uniqueness : Option String
  mode_supported : mode ∈ ["unique", "set-valued"]
  uniqueness_valid : (mode = "unique" ∧ uniqueness ≠ none) ∨ (mode = "set-valued" ∧ uniqueness = none)
  deriving DecidableEq, Repr

def targetDeclaration? (value : Value) : Option TargetDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "target" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["model", "output_unit", "mode", "witness"] (← field? fields "payload")
  let model ← identifierString? (← field? payload "model")
  let outputUnit ← siExponents? (← field? payload "output_unit")
  let mode ← string? (← field? payload "mode")
  let witness ← object? ["existence", "uniqueness"] (← field? payload "witness")
  let existence ← identifierString? (← field? witness "existence")
  let uniqueness ← optionalIdentifier? (← field? witness "uniqueness")
  if supported : mode ∈ ["unique", "set-valued"] then
    if valid : (mode = "unique" ∧ uniqueness ≠ none) ∨ (mode = "set-valued" ∧ uniqueness = none) then
      some ⟨identifier, model, outputUnit, mode, existence, uniqueness, supported, valid⟩
    else none
  else none

structure QoiDeclaration where
  identifier : String
  model : String
  target : String
  functional : String
  functional_supported : functional ∈ ["state-integral/v1", "state-l2-squared/v1"]
  deriving DecidableEq, Repr

def qoiDeclaration? (value : Value) : Option QoiDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "qoi" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["model", "target", "functional"] (← field? fields "payload")
  let model ← identifierString? (← field? payload "model")
  let target ← identifierString? (← field? payload "target")
  let functional ← string? (← field? payload "functional")
  if supported : functional ∈ ["state-integral/v1", "state-l2-squared/v1"] then
    some ⟨identifier, model, target, functional, supported⟩
  else none

structure TransportDeclaration where
  identifier : String
  source : String
  destination : String
  witness : List (String × String)
  deriving DecidableEq, Repr

/-- Transport evidence is a nonempty, duplicate-free object over the five
owned witness names. Dimension equality is literal; every other entry names
an identifier. The decoder does not infer which entries a particular source
kind requires: that separate check belongs to transport composition. -/
def transportWitness? (value : Value) : Option (List (String × String)) :=
  match value with
  | .object fields =>
    if fields.isEmpty || !(fields.map Prod.fst).Nodup then none
    else fields.mapM fun entry => do
      if !(entry.1 ∈ ["dimension", "frame", "domain", "law", "boundary"]) then none
      if entry.1 = "dimension" then
        literal? "equal" entry.2
        some ⟨entry.1, "equal"⟩
      else
        some ⟨entry.1, ← identifierString? entry.2⟩
  | _ => none

def transportDeclaration? (value : Value) : Option TransportDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "transport" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["source", "destination", "witness"] (← field? fields "payload")
  let source ← identifierString? (← field? payload "source")
  let destination ← identifierString? (← field? payload "destination")
  let witness ← transportWitness? (← field? payload "witness")
  some ⟨identifier, source, destination, witness⟩

structure WorldDeclaration where
  identifier : String
  assumptions : List String
  nonemptyWitness : String
  authority : String
  assumptions_nonempty : assumptions ≠ []
  assumptions_nodup : assumptions.Nodup
  authority_supported : authority ∈ ["mathematical", "empirical", "review", "operational"]
  deriving DecidableEq, Repr

/-- Decode the world declaration's grammatical obligations only. In particular,
this certificate does not assert that the named nonemptiness witness has been
independently checked or that an empirical world agrees with observations. -/
def worldDeclaration? (value : Value) : Option WorldDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "world" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["assumptions", "nonempty_witness", "authority"] (← field? fields "payload")
  let assumptions ← array? identifierString? (← field? payload "assumptions")
  if empty : assumptions = [] then none
  else if nodup : assumptions.Nodup then
    let nonemptyWitness ← identifierString? (← field? payload "nonempty_witness")
    let authority ← string? (← field? payload "authority")
    if supported : authority ∈ ["mathematical", "empirical", "review", "operational"] then
      some ⟨identifier, assumptions, nonemptyWitness, authority, empty, nodup, supported⟩
    else none
  else none

structure Interval where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper
  deriving DecidableEq, Repr

structure DomainExtent where
  x : Option Interval
  y : Option Interval
  z : Option Interval
  deriving DecidableEq, Repr

structure DomainDeclaration where
  identifier : String
  frame : String
  extent : DomainExtent
  time : Option Interval
  deriving DecidableEq, Repr

def interval? (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← rational? bits (← field? fields "lower")
  let upper ← rational? bits (← field? fields "upper")
  if ordered : lower ≤ upper then some ⟨lower, upper, ordered⟩ else none

def optionalField? {α : Type} (decode : Value → Option α)
    (fields : List (String × Value)) (name : String) : Option (Option α) :=
  match field? fields name with
  | none => some none
  | some value => do
    let decoded ← decode value
    some (some decoded)

def extent? (bits : Nat) (value : Value) : Option DomainExtent :=
  match value with
  | .object fields =>
    if fields.isEmpty || !(fields.map Prod.fst).Nodup ||
        !(fields.all (fun entry => entry.1 == "x" || entry.1 == "y" || entry.1 == "z")) then none
    else do
      let x ← optionalField? (interval? bits) fields "x"
      let y ← optionalField? (interval? bits) fields "y"
      let z ← optionalField? (interval? bits) fields "z"
      some ⟨x, y, z⟩
  | _ => none

def time? (bits : Nat) : Value → Option (Option Interval)
  | .bool false => some none
  | .bool true => none
  | value => do
    let interval ← interval? bits value
    some (some interval)

/-- Decode a spatial domain with a nonempty x/y/z extent and optional time. -/
def domain? (bits : Nat) (value : Value) : Option DomainDeclaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "domain" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["frame", "extent", "time"] (← field? fields "payload")
  let frame ← string? (← field? payload "frame")
  if !identifierSyntax frame then none
  let extent ← extent? bits (← field? payload "extent")
  let time ← time? bits (← field? payload "time")
  some ⟨identifier, frame, extent, time⟩

structure ChartRequest where
  rootKind : String
  target : String
  authority : String
  assumptions : List String
  source : String
  deriving DecidableEq, Repr

/-- Decode the mathematical declaration lane against the verifier's
source and target digests. Other request lanes need their own proof semantics. -/
def request? (sourceDigest targetDigest : String) (value : Value) : Option ChartRequest := do
  let fields ← object? ["format", "root_kind", "target", "authority", "assumptions", "source"] value
  literal? "scicert-source-request/0.1" (← field? fields "format")
  literal? "scientific-declaration" (← field? fields "root_kind")
  literal? "mathematical" (← field? fields "authority")
  if !digestSyntax sourceDigest || !digestSyntax targetDigest then none
  literal? targetDigest (← field? fields "target")
  let assumptions ← array? (fun entry => do
    let assumption ← string? entry
    if digestSyntax assumption then some assumption else none) (← field? fields "assumptions")
  if !assumptions.Nodup then none
  literal? sourceDigest (← field? fields "source")
  some ⟨"scientific-declaration", targetDigest, "mathematical", assumptions, sourceDigest⟩

structure OriginalChartCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (chart : ChartDeclaration) (request : ChartRequest) where
  decoded : decodeBytes (chart? bits) bytes limits = some chart
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalChartCertificate.source_meaning {bytes requestBytes limits bits sourceDigest chart request}
    (certificate : OriginalChartCertificate bytes requestBytes limits bits sourceDigest chart request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      chart? bits value = some chart) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalDomainCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (domain : DomainDeclaration) (request : ChartRequest) where
  decoded : decodeBytes (domain? bits) bytes limits = some domain
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalDomainCertificate.source_meaning {bytes requestBytes limits bits sourceDigest domain request}
    (certificate : OriginalDomainCertificate bytes requestBytes limits bits sourceDigest domain request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      domain? bits value = some domain) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalDimensionCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (dimension : DimensionDeclaration) (request : ChartRequest) where
  decoded : decodeBytes dimension? bytes limits = some dimension
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalDimensionCertificate.source_meaning {bytes requestBytes limits sourceDigest dimension request}
    (certificate : OriginalDimensionCertificate bytes requestBytes limits sourceDigest dimension request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      dimension? value = some dimension) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalAffineUnitCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (unit : AffineUnitDeclaration) (request : ChartRequest) where
  decoded : decodeBytes (affineUnit? bits) bytes limits = some unit
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalAffineUnitCertificate.source_meaning {bytes requestBytes limits bits sourceDigest unit request}
    (certificate : OriginalAffineUnitCertificate bytes requestBytes limits bits sourceDigest unit request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      affineUnit? bits value = some unit) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalFrameCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (frame : FrameDeclaration) (request : ChartRequest) where
  decoded : decodeBytes (frame? bits) bytes limits = some frame
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalFrameCertificate.source_meaning {bytes requestBytes limits bits sourceDigest frame request}
    (certificate : OriginalFrameCertificate bytes requestBytes limits bits sourceDigest frame request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      frame? bits value = some frame) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalVectorCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (vector : VectorDeclaration) (request : ChartRequest) where
  decoded : decodeBytes vectorDeclaration? bytes limits = some vector
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalVectorCertificate.source_meaning {bytes requestBytes limits sourceDigest vector request}
    (certificate : OriginalVectorCertificate bytes requestBytes limits sourceDigest vector request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      vectorDeclaration? value = some vector) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalTensorCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (tensor : TensorDeclaration) (request : ChartRequest) where
  decoded : decodeBytes tensorDeclaration? bytes limits = some tensor
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalTensorCertificate.source_meaning {bytes requestBytes limits sourceDigest tensor request}
    (certificate : OriginalTensorCertificate bytes requestBytes limits sourceDigest tensor request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      tensorDeclaration? value = some tensor) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalBoundaryCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (boundary : BoundaryDeclaration) (request : ChartRequest) where
  decoded : decodeBytes boundaryDeclaration? bytes limits = some boundary
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalBoundaryCertificate.source_meaning {bytes requestBytes limits sourceDigest boundary request}
    (certificate : OriginalBoundaryCertificate bytes requestBytes limits sourceDigest boundary request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      boundaryDeclaration? value = some boundary) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalSpaceCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (space : SpaceDeclaration) (request : ChartRequest) where
  decoded : decodeBytes spaceDeclaration? bytes limits = some space
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalSpaceCertificate.source_meaning {bytes requestBytes limits sourceDigest space request}
    (certificate : OriginalSpaceCertificate bytes requestBytes limits sourceDigest space request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      spaceDeclaration? value = some space) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalFunctionSpaceCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (space : FunctionSpaceDeclaration) (request : ChartRequest) where
  decoded : decodeBytes functionSpaceDeclaration? bytes limits = some space
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalFunctionSpaceCertificate.source_meaning {bytes requestBytes limits sourceDigest space request}
    (certificate : OriginalFunctionSpaceCertificate bytes requestBytes limits sourceDigest space request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      functionSpaceDeclaration? value = some space) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalNormCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (norm : NormDeclaration) (request : ChartRequest) where
  decoded : decodeBytes (normDeclaration? bits) bytes limits = some norm
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalNormCertificate.source_meaning {bytes requestBytes limits bits sourceDigest norm request}
    (certificate : OriginalNormCertificate bytes requestBytes limits bits sourceDigest norm request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      normDeclaration? bits value = some norm) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalRandomVariableCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (randomVar : RandomVariableDeclaration) (request : ChartRequest) where
  decoded : decodeBytes randomVariableDeclaration? bytes limits = some randomVar
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalRandomVariableCertificate.source_meaning {bytes requestBytes limits sourceDigest randomVar request}
    (certificate : OriginalRandomVariableCertificate bytes requestBytes limits sourceDigest randomVar request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      randomVariableDeclaration? value = some randomVar) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalLawCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (law : LawDeclaration) (request : ChartRequest) where
  decoded : decodeBytes lawDeclaration? bytes limits = some law
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalLawCertificate.source_meaning {bytes requestBytes limits sourceDigest law request}
    (certificate : OriginalLawCertificate bytes requestBytes limits sourceDigest law request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      lawDeclaration? value = some law) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalConstitutiveCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (constitutive : ConstitutiveDeclaration) (request : ChartRequest) where
  decoded : decodeBytes constitutiveDeclaration? bytes limits = some constitutive
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalConstitutiveCertificate.source_meaning {bytes requestBytes limits sourceDigest constitutive request}
    (certificate : OriginalConstitutiveCertificate bytes requestBytes limits sourceDigest constitutive request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      constitutiveDeclaration? value = some constitutive) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalProcessCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (process : ProcessDeclaration) (request : ChartRequest) where
  decoded : decodeBytes processDeclaration? bytes limits = some process
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalProcessCertificate.source_meaning {bytes requestBytes limits sourceDigest process request}
    (certificate : OriginalProcessCertificate bytes requestBytes limits sourceDigest process request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      processDeclaration? value = some process) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalModelCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (model : ModelDeclaration) (request : ChartRequest) where
  decoded : decodeBytes modelDeclaration? bytes limits = some model
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalModelCertificate.source_meaning {bytes requestBytes limits sourceDigest model request}
    (certificate : OriginalModelCertificate bytes requestBytes limits sourceDigest model request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      modelDeclaration? value = some model) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalTargetCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (target : TargetDeclaration) (request : ChartRequest) where
  decoded : decodeBytes targetDeclaration? bytes limits = some target
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalTargetCertificate.source_meaning {bytes requestBytes limits sourceDigest target request}
    (certificate : OriginalTargetCertificate bytes requestBytes limits sourceDigest target request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      targetDeclaration? value = some target) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalQoiCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (qoi : QoiDeclaration) (request : ChartRequest) where
  decoded : decodeBytes qoiDeclaration? bytes limits = some qoi
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalQoiCertificate.source_meaning {bytes requestBytes limits sourceDigest qoi request}
    (certificate : OriginalQoiCertificate bytes requestBytes limits sourceDigest qoi request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      qoiDeclaration? value = some qoi) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalTransportCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (transport : TransportDeclaration) (request : ChartRequest) where
  decoded : decodeBytes transportDeclaration? bytes limits = some transport
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalTransportCertificate.source_meaning {bytes requestBytes limits sourceDigest transport request}
    (certificate : OriginalTransportCertificate bytes requestBytes limits sourceDigest transport request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      transportDeclaration? value = some transport) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

structure OriginalWorldCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (sourceDigest : String) (world : WorldDeclaration) (request : ChartRequest) where
  decoded : decodeBytes worldDeclaration? bytes limits = some world
  request_decoded : decodeBytes (request? sourceDigest request.target) requestBytes limits = some request

theorem OriginalWorldCertificate.source_meaning {bytes requestBytes limits sourceDigest world request}
    (certificate : OriginalWorldCertificate bytes requestBytes limits sourceDigest world request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      worldDeclaration? value = some world) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest request.target value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

#print axioms OriginalChartCertificate.source_meaning
#print axioms OriginalDomainCertificate.source_meaning
#print axioms OriginalDimensionCertificate.source_meaning
#print axioms OriginalAffineUnitCertificate.source_meaning
#print axioms OriginalFrameCertificate.source_meaning
#print axioms OriginalVectorCertificate.source_meaning
#print axioms OriginalTensorCertificate.source_meaning
#print axioms OriginalBoundaryCertificate.source_meaning
#print axioms OriginalSpaceCertificate.source_meaning
#print axioms OriginalFunctionSpaceCertificate.source_meaning
#print axioms OriginalNormCertificate.source_meaning
#print axioms OriginalRandomVariableCertificate.source_meaning
#print axioms OriginalLawCertificate.source_meaning
#print axioms OriginalConstitutiveCertificate.source_meaning
#print axioms OriginalProcessCertificate.source_meaning
#print axioms OriginalModelCertificate.source_meaning
#print axioms OriginalTargetCertificate.source_meaning
#print axioms OriginalQoiCertificate.source_meaning
#print axioms OriginalTransportCertificate.source_meaning
#print axioms OriginalWorldCertificate.source_meaning

end SciCert.General.ScientificTypeSource
