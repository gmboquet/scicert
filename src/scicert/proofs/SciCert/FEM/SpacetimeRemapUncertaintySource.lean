import SciCert.FEM.SpacetimeSurrogateSource

/-! Original-byte replay of shared remap error, including registered
continuous donor witnesses for the base and structural modes. -/
namespace SciCert.FEM.SpacetimeRemapUncertaintySource

open SciCert.Wire SciCert.FEM.SpacetimeOverlaySource SciCert.FEM.SpacetimeRemapUncertainty

open SciCert.FEM.SpacetimeSurrogateSource
open SciCert.FEM.SpacetimeSurrogate (Enclosure ModelPair)

private def objectField? (fields : Object) (name : String) : Option Object :=
  match Fields.field? fields name with
  | none => some []
  | some value => object? value

private def isIntensive (reading : Reading) : Bool :=
  reading.representation == "space-time-mean-intensity"

private def candidate? (bits : Nat) (reading : Reading) (gridPin fieldPin : String)
    (receivers : List String) (value : Value) : Option Coefficients := do
  let fields ← Fields.object? ["format", "destination_grid", "source_field", "rows",
    "quantity", "representation", "unit", "window"] value
  Fields.field? fields "format" >>= Fields.literal? "scicert-spacetime-cell-candidate/1"
  Fields.field? fields "destination_grid" >>= Fields.literal? gridPin
  Fields.field? fields "source_field" >>= Fields.literal? fieldPin
  let context ← reading? bits fields
  guard (context = reading)
  let rows ← Fields.field? fields "rows" >>= Fields.array? (fun row => do
    let e ← Fields.object? ["cell", "value"] row
    return (← Fields.field? e "cell" >>= label?, ← qField? bits e "value"))
  guard (List.Perm (rows.map Prod.fst) receivers)
  return rows

def density? (bits : Nat) (reading : Reading) (gridPin : String)
    (donors : List String) (value : Value) : Option (List DonorValue) := do
  let fields ← Fields.object? ["format", "source_grid", "density_unit", "reconstruction", "rows",
    "quantity", "representation", "unit", "window"] value
  Fields.field? fields "format" >>= Fields.literal? "scicert-spacetime-cell-field/1"
  Fields.field? fields "source_grid" >>= Fields.literal? gridPin
  let context ← reading? bits fields
  guard (context = reading)
  let units ← Fields.field? fields "density_unit" >>= unit?
  let length :: rest := reading.unit | none
  guard (units = (if isIntensive reading then length else length - 2) :: rest)
  let reconstruction ← Fields.field? fields "reconstruction" >>= label?
  let constant := reconstruction == "constant-density-on-each-cell-support"
  guard (constant || reconstruction == "cell-mean-with-pointwise-density-deviation")
  let rows ← Fields.field? fields "rows" >>= Fields.array? (fun row => do
    let e ← Fields.object? ["cell", "value", "density_deviation"] row
    let name ← Fields.field? e "cell" >>= label?
    let center ← qField? bits e "value"
    let deviation ← qField? bits e "density_deviation"
    guard (0 ≤ deviation ∧ (constant = true → deviation = 0))
    return (⟨name, center, deviation⟩ : DonorValue))
  guard (List.Perm (rows.map DonorValue.name) donors)
  return rows

structure ModeContext where
  bits : Nat
  limits : SciCert.Wire.Limits
  reading : Reading
  sourceGrid : String
  donors : List String
  files : List (String × List UInt8)
  continuousOriginals : Bool

/-- A field decoded from the original bytes and the registered grid and reading. -/
structure LoadedField where
  ctx : ModeContext
  fieldPin : String
  fieldBytes : List UInt8
  values : List DonorValue
  decodedField : Fields.decodeBytes (density? ctx.bits ctx.reading ctx.sourceGrid ctx.donors)
    fieldBytes ctx.limits = some values

/-- The original mean-map pair on the same successfully decoded field. -/
structure LoadedContinuousModel extends LoadedField where
  witness : Value
  pair : ModelPair
  loadedPair : loadPair? ctx.bits ctx.limits ctx.reading ctx.sourceGrid fieldPin values ctx.files witness =
    some pair

private inductive FieldMode where
  | pointMean (field : LoadedField)
  | historicalContinuous (field : LoadedField)
  | continuous (model : LoadedContinuousModel)

private def FieldMode.field : FieldMode → LoadedField
  | .pointMean field | .historicalContinuous field => field
  | .continuous model => model.toLoadedField

private def mode? (context : ModeContext) (pin : String) (raw : List UInt8)
    (witness : Option Value) : Option FieldMode :=
  match decoded : Fields.decodeBytes (density? context.bits context.reading context.sourceGrid context.donors)
    raw context.limits with
  | none => none
  | some values =>
    let field : LoadedField := ⟨context, pin, raw, values, decoded⟩
    match witness with
    | none => some (.pointMean field)
    | some declared =>
      if context.continuousOriginals then
        match loaded : loadPair? context.bits context.limits context.reading context.sourceGrid
          pin values context.files declared with
        | none => none
        | some model => some (.continuous ⟨field, declared, model, loaded⟩)
      else some (.historicalContinuous field)

private def modelPins : FieldMode → List String
  | .continuous model => [model.pair.referencePin, model.pair.surrogatePin]
  | _ => []

private def values? (bits : Nat) (available : List String) (value : Value) : Option Coefficients := do
  let rows ← object? value
  guard (!rows.isEmpty && rows.all (fun pair => available.contains pair.1))
  rows.mapM fun (name, v) => do
    return (name, ← Fields.rational? bits v)

private def channels? (bits : Nat) (donors : List String) (value : Value) : Option (List ErrorChannel) := do
  let channels ← object? value
  channels.mapM fun (name, row) => do
    guard (name ≠ "")
    let fields ← Fields.object? ["kind", "amplitudes"] row
    let kind ← Fields.field? fields "kind" >>= label?
    guard (["numerical", "coupling", "observation", "structural", "surrogate", "inference"].contains kind)
    let amplitudes ← Fields.field? fields "amplitudes" >>= values? bits donors
    return ⟨name, kind, amplitudes⟩

private structure Operands where
  geometry : Projection
  reading : Reading
  candidate : Coefficients
  base : FieldMode
  alternatives : List (String × FieldMode)
  errors : List ErrorChannel

private def checkResponses? (bits : Nat) (responses : List (String × Response))
    (value : Value) : Option Unit := do
  let rows ← Fields.object? (responses.map Prod.fst) value
  let _ ← responses.mapM fun (name, response) => do
    let row ← Fields.field? rows name >>= Fields.object? ["kind", "signed_response"]
    Fields.field? row "kind" >>= Fields.literal? response.kind
    checkQ? bits row "signed_response" response.signed
  return ()

def checkMapped? (bits : Nat) (candidate tolerance : Rat) (mapped : Band)
    (value : Value) : Option Unit := do
  let fields ← Fields.object? ["mapped_enclosure", "absolute_error_enclosure", "conditional_status"] value
  let error := errorBand candidate mapped
  checkBand? bits fields "mapped_enclosure" mapped
  checkBand? bits fields "absolute_error_enclosure" error
  Fields.field? fields "conditional_status" >>= Fields.literal? (decision tolerance error)

def projectResponses? (donors : List DonorResponse) (errors : List ErrorChannel) :
    Option (List (String × Response)) :=
  errors.mapM fun channel => do
    return (channel.name, ← projectChannel? donors channel)

def sharedRadius (responses : List (String × Response)) : Rat :=
  (responses.map fun row => abs row.2.signed).sum

structure FunctionalWitness where
  geometry : Projection
  intensive : Bool
  weights : Coefficients
  donors : List DonorResponse
  computedDonors : donorResponses? geometry intensive weights = some donors
  channels : List ErrorChannel
  responses : List (String × Response)
  computedResponses : projectResponses? donors channels = some responses

private def functionalWitness? (geometry : Projection) (intensive : Bool) (weights : Coefficients)
    (channels : List ErrorChannel) : Option FunctionalWitness :=
  match ds : donorResponses? geometry intensive weights with
  | none => none
  | some donors =>
    match rs : projectResponses? donors channels with
    | none => none
    | some responses => some ⟨geometry, intensive, weights, donors, ds, channels, responses, rs⟩

def enlargeReference (range : Band) (responses : List (String × Response)) (subcell : Rat) : Band :=
  let radius := sharedRadius responses + subcell
  (range.1 - radius, range.2 + radius)

structure CheckedPointMeanCase where
  functional : Option String
  alternative : Option String
  field : LoadedField
  projection : FunctionalWitness
  bits : Nat
  candidate : Rat
  tolerance : Rat
  arithmetic : ModeArithmetic
  computedArithmetic : projectMode? projection.donors field.values = some arithmetic
  mappedReport : Value
  checkedMapped : checkMapped? bits candidate tolerance
    (mappedBand arithmetic (sharedRadius projection.responses)) mappedReport = some ()

def CheckedPointMeanCase.mapped (entry : CheckedPointMeanCase) : Band :=
  mappedBand entry.arithmetic (sharedRadius entry.projection.responses)

/-- Every retained entry belongs to one original functional and mode. The two
optional labels designate the primary functional and the base field when
absent. The same path both checks the report and issues the operands. -/
structure CheckedContinuousCase where
  functional : Option String
  alternative : Option String
  model : LoadedContinuousModel
  projection : FunctionalWitness
  bits : Nat
  candidate : Rat
  tolerance : Rat
  arithmetic : ModeArithmetic
  computedArithmetic : projectMode? projection.donors model.values = some arithmetic
  assessment : Value
  ranges : Enclosure
  checkedRanges : checkAssessmentRanges? bits model.pair projection.donors assessment = some ranges
  mappedReport : Value
  checkedMapped : checkMapped? bits candidate tolerance
    (enlargeReference ranges.reference projection.responses arithmetic.subcell) mappedReport = some ()

def CheckedContinuousCase.mapped (entry : CheckedContinuousCase) : Band :=
  enlargeReference entry.ranges.reference entry.projection.responses entry.arithmetic.subcell

inductive CheckedModeCase where
  | pointMean (entry : CheckedPointMeanCase)
  | continuous (entry : CheckedContinuousCase)

def CheckedModeCase.continuous? : CheckedModeCase → Option CheckedContinuousCase
  | .pointMean _ => none
  | .continuous entry => some entry

def CheckedModeCase.mapped : CheckedModeCase → Band
  | .pointMean entry => entry.mapped
  | .continuous entry => entry.mapped

def CheckedModeCase.functional : CheckedModeCase → Option String
  | .pointMean entry => entry.functional
  | .continuous entry => entry.functional

def CheckedModeCase.alternativeField : CheckedModeCase → Option String × String
  | .pointMean entry => (entry.alternative, entry.field.fieldPin)
  | .continuous entry => (entry.alternative, entry.model.fieldPin)

def CheckedModeCase.projection : CheckedModeCase → FunctionalWitness
  | .pointMean entry => entry.projection
  | .continuous entry => entry.projection

structure ContinuousRole where
  functional : Option String
  alternative : Option String
  field : String
  reference : String
  surrogate : String
  deriving DecidableEq

def CheckedContinuousCase.role (entry : CheckedContinuousCase) : ContinuousRole :=
  ⟨entry.functional, entry.alternative, entry.model.fieldPin,
    entry.model.pair.referencePin, entry.model.pair.surrogatePin⟩

private def modelRole? (alternative : Option String) (field : String) (witness : Value) :
    Option ContinuousRole := do
  let fields ← object? witness
  let reference ← Fields.field? fields "reference_model_sha256" >>= label?
  let surrogate ← Fields.field? fields "surrogate_model_sha256" >>= label?
  return ⟨none, alternative, field, reference, surrogate⟩

/-- Independently read the complete continuous-case roster from the original
request. Order is primary, then original weighted functions, with base and
original alternatives in their registered order within each function. -/
def registeredContinuousRoles? (request : List UInt8) (limits : SciCert.Wire.Limits) :
    Option (List ContinuousRole) := do
  let q ← Fields.decodeBytes object? request limits
  Fields.field? q "format" >>= Fields.literal? "scicert-unstructured-transfer-request/2"
  let field ← Fields.field? q "field" >>= label?
  let base ← match Fields.field? q "surrogate_witness" with
    | none => some []
    | some witness => List.singleton <$> modelRole? none field witness
  let alternativePins ← objectField? q "alternative_source_fields"
  let continuous ← objectField? q "alternative_surrogate_witnesses"
  guard (continuous.all fun row => (Fields.field? alternativePins row.1).isSome)
  let modes ← alternativePins.mapM fun (name, pin) => do
    match Fields.field? continuous name with
    | none => some []
    | some witness => do
      let sourcePin ← label? pin
      List.singleton <$> modelRole? (some name) sourcePin witness
  let entries := base ++ modes.flatten
  let weighted ← objectField? q "weighted_functionals"
  return entries ++ weighted.flatMap (fun row => entries.map fun mode => { mode with functional := some row.1 })

private def checkContinuous? (bits : Nat) (candidate tolerance : Rat) (projection : FunctionalWitness)
    (functional alternative : Option String) (model : LoadedContinuousModel) (arithmetic : ModeArithmetic)
    (calculated : projectMode? projection.donors model.values = some arithmetic)
    (value : Value) : Option CheckedContinuousCase := do
  let report ← Fields.object? ["surrogate_witness", "mapped_result"] value
  let witness ← Fields.field? report "surrogate_witness"
  let mappedReport ← Fields.field? report "mapped_result"
  match rangesChecked : checkAssessmentRanges? bits model.pair projection.donors witness with
  | none => none
  | some ranges =>
    let mapped := enlargeReference ranges.reference projection.responses arithmetic.subcell
    match mappedChecked : checkMapped? bits candidate tolerance mapped mappedReport with
    | none => none
    | some () =>
      return ⟨functional, alternative, model, projection, bits, candidate, tolerance, arithmetic, calculated,
        witness, ranges, rangesChecked, mappedReport, mappedChecked⟩

private def checkMode? (bits : Nat) (candidate tolerance : Rat) (projection : FunctionalWitness)
    (functional alternative : Option String) (mode : FieldMode) (value : Value) :
    Option (Option CheckedModeCase) := do
  let keys := ["source_field_sha256", "mapped_value", "zero_integral_subcell_radius", "point_mean_result"]
  let extra := match mode with
    | .continuous _ => ["continuous_surrogate_result"]
    | _ => []
  let fields ← Fields.object? (keys ++ extra) value
  Fields.field? fields "source_field_sha256" >>= Fields.literal? mode.field.fieldPin
  match calculated : projectMode? projection.donors mode.field.values with
  | none => none
  | some arithmetic => do
    checkQ? bits fields "mapped_value" arithmetic.mapped
    checkQ? bits fields "zero_integral_subcell_radius" arithmetic.subcell
    let declared ← Fields.field? fields "point_mean_result"
    match selected : mode with
    | .historicalContinuous _ =>
      let .null := declared | none
      return none
    | .continuous model =>
      let .null := declared | none
      have verified : projectMode? projection.donors model.values = some arithmetic := by
        simpa only [selected, FieldMode.field] using calculated
      let entry ← Fields.field? fields "continuous_surrogate_result" >>=
        checkContinuous? bits candidate tolerance projection functional alternative model arithmetic verified
      return some (.continuous entry)
    | .pointMean field =>
      let mapped := mappedBand arithmetic (sharedRadius projection.responses)
      match verified : checkMapped? bits candidate tolerance mapped declared with
      | none => none
      | some () =>
        have fromField : projectMode? projection.donors field.values = some arithmetic := by
          simpa only [selected, FieldMode.field] using calculated
        return some (.pointMean ⟨functional, alternative, field, projection, bits, candidate, tolerance,
          arithmetic, fromField, declared, verified⟩)

private def checkAggregate? (bits : Nat) (candidate tolerance : Rat) (bands : List (Option Band))
    (value : Value) : Option Unit := do
  match bands.mapM id with
  | none =>
    match value with
    | .null => some ()
    | _ => none
  | some entered =>
    let first :: rest := entered.map (errorBand candidate) | none
    let error := rest.foldl (fun a b => (min a.1 b.1, max a.2 b.2)) first
    let fields ← Fields.object? ["mapped_interval_union", "absolute_error_enclosure", "conditional_status"] value
    let intervals ← Fields.field? fields "mapped_interval_union" >>= Fields.array? (band? bits)
    guard (intervals = unionBands entered)
    checkBand? bits fields "absolute_error_enclosure" error
    Fields.field? fields "conditional_status" >>= Fields.literal? (decision tolerance error)

private def checkProjection? (inputBits arithmeticBits : Nat) (inputs : Operands) (functional : Option String)
    (spec : Object) (value : Value) : Option (List (Option CheckedModeCase)) := do
  let primary := functional.isNone
  let extra := if primary then [] else ["coefficient_unit", "unit"]
  let report ← Fields.object? (["coefficients", "maximum_absolute_error", "candidate_value",
    "source_mean_error_responses", "source_mean_error_radius", "base", "alternatives", "aggregate"] ++ extra) value
  let names := inputs.geometry.receivers.map Support.name
  let coefficients ← Fields.field? spec "coefficients" >>= values? inputBits names
  guard (!primary || coefficients.any (fun row => decide (row.2 ≠ 0)))
  let tolerance ← qField? inputBits spec "maximum_absolute_error"
  guard (0 ≤ tolerance)
  let recorded ← Fields.field? report "coefficients" >>= Fields.object? (coefficients.map Prod.fst)
  let _ ← coefficients.mapM fun (name, expected) => checkQ? arithmeticBits recorded name expected
  checkQ? arithmeticBits report "maximum_absolute_error" tolerance
  if !primary then
    let weightUnit ← Fields.field? spec "coefficient_unit" >>= unit?
    let reportedWeight ← Fields.field? report "coefficient_unit" >>= unit?
    let outputUnit ← Fields.field? report "unit" >>= unit?
    guard (reportedWeight = weightUnit ∧ outputUnit = List.zipWith (· + ·) inputs.reading.unit weightUnit)
  let shared ← functionalWitness? inputs.geometry (isIntensive inputs.reading) coefficients inputs.errors
  let contributions ← coefficients.mapM fun (name, weight) => do
    let reading ← inputs.candidate.lookup name
    return weight * reading
  let candidate := contributions.sum
  checkQ? arithmeticBits report "candidate_value" candidate
  checkQ? arithmeticBits report "source_mean_error_radius" (sharedRadius shared.responses)
  Fields.field? report "source_mean_error_responses" >>= checkResponses? arithmeticBits shared.responses
  let base ← Fields.field? report "base" >>=
    checkMode? arithmeticBits candidate tolerance shared functional none inputs.base
  let rows ← Fields.field? report "alternatives" >>= Fields.object? (inputs.alternatives.map Prod.fst)
  let alternatives ← inputs.alternatives.mapM fun (name, mode) =>
    Fields.field? rows name >>= checkMode? arithmeticBits candidate tolerance shared functional (some name) mode
  let checked := base :: alternatives
  Fields.field? report "aggregate" >>=
    checkAggregate? arithmeticBits candidate tolerance (checked.map (Option.map CheckedModeCase.mapped))
  return checked

private def evaluateOriginalResults (request geometry field candidate report : List UInt8)
    (extraFiles : List (String × List UInt8)) (limits : SciCert.Wire.Limits)
    (inputBits arithmeticBits : Nat) (requestPin geometryPin fieldPin candidatePin : String) :
    Option (List (Option CheckedModeCase)) := do
  let report ← Fields.decodeBytes (Fields.object? ["format", "remap_request_sha256", "geometry_sha256",
    "primary", "weighted"]) report limits
  let format ← Fields.field? report "format" >>= label?
  let continuousOriginals := format == "scicert-native-spacetime-remap-uncertainty-projection/2"
  guard (continuousOriginals || format == "scicert-native-spacetime-remap-uncertainty-projection/1")
  let q ← Fields.decodeBytes object? request limits
  Fields.field? q "format" >>= Fields.literal? "scicert-unstructured-transfer-request/2"
  Fields.field? q "field" >>= Fields.literal? fieldPin
  Fields.field? q "candidate" >>= Fields.literal? candidatePin
  let sourceGrid ← Fields.field? q "source_grid" >>= label?
  let destGrid ← Fields.field? q "destination_grid" >>= label?
  let reading ← reading? inputBits q
  let support ← Fields.decodeBytes (geometry? arithmeticBits requestPin) geometry limits
  let donors := support.donors.map Support.name
  let receivers := support.receivers.map Support.name
  guard (!donors.isEmpty && !receivers.isEmpty)
  let values ← Fields.decodeBytes (candidate? inputBits reading destGrid fieldPin receivers) candidate limits
  let context : ModeContext := ⟨inputBits, limits, reading, sourceGrid, donors, extraFiles, continuousOriginals⟩
  let base ← mode? context fieldPin field (Fields.field? q "surrogate_witness")
  let alternatives ← objectField? q "alternative_source_fields"
  let continuousModes ← objectField? q "alternative_surrogate_witnesses"
  guard (continuousModes.all fun row => (Fields.field? alternatives row.1).isSome)
  let roster ← alternatives.mapM fun (name, pin) => do
    let _ ← label? (.string name)
    return (name, ← label? pin)
  let modes ← roster.mapM fun (name, pin) => do
    let raw ← extraFiles.lookup pin
    let mode ← mode? context pin raw (Fields.field? continuousModes name)
    return (name, mode)
  let pins := ((roster.map Prod.snd) ++ modelPins base ++ modes.flatMap (modelPins ∘ Prod.snd)).eraseDups
  guard (List.Perm (extraFiles.map Prod.fst) pins)
  let primary ← Fields.field? q "linear_functional" >>=
    Fields.object? ["coefficients", "maximum_absolute_error", "source_mean_errors"]
  let errors ← Fields.field? primary "source_mean_errors" >>= channels? inputBits donors
  let operands : Operands := ⟨support, reading, values, base, modes, errors⟩
  let weighted ← objectField? q "weighted_functionals"
  Fields.field? report "remap_request_sha256" >>= Fields.literal? requestPin
  Fields.field? report "geometry_sha256" >>= Fields.literal? geometryPin
  let primaryCases ← Fields.field? report "primary" >>= checkProjection? inputBits arithmeticBits operands none primary
  let outputs ← Fields.field? report "weighted" >>= Fields.object? (weighted.map Prod.fst)
  let weightedCases ← weighted.mapM fun (name, spec) => do
    let _ ← label? (.string name)
    let spec ← Fields.object? ["coefficients", "maximum_absolute_error", "coefficient_unit"] spec
    Fields.field? outputs name >>= checkProjection? inputBits arithmeticBits operands (some name) spec
  return primaryCases ++ weightedCases.flatten

/-- Recover every registered point or continuous mode in original functional
order. A legacy report with omitted continuous bounds cannot issue this roster. -/
def evaluateOriginalsModes (request geometry field candidate report : List UInt8)
    (extraFiles : List (String × List UInt8)) (limits : SciCert.Wire.Limits)
    (inputBits arithmeticBits : Nat) (requestPin geometryPin fieldPin candidatePin : String) :
    Option (List CheckedModeCase) := do
  let results ← evaluateOriginalResults request geometry field candidate report extraFiles limits inputBits arithmeticBits
    requestPin geometryPin fieldPin candidatePin
  results.mapM id

/-- The continuous subset used by the existing per-case proof and historical replay. -/
def evaluateOriginalsCases (request geometry field candidate report : List UInt8)
    (extraFiles : List (String × List UInt8)) (limits : SciCert.Wire.Limits)
    (inputBits arithmeticBits : Nat) (requestPin geometryPin fieldPin candidatePin : String) :
    Option (List CheckedContinuousCase) :=
  (evaluateOriginalResults request geometry field candidate report extraFiles limits inputBits arithmeticBits
    requestPin geometryPin fieldPin candidatePin).map (List.filterMap (· >>= CheckedModeCase.continuous?))

def evaluateOriginals (request geometry field candidate report : List UInt8)
    (extraFiles : List (String × List UInt8)) (limits : SciCert.Wire.Limits)
    (inputBits arithmeticBits : Nat) (requestPin geometryPin fieldPin candidatePin : String) : Option Unit :=
  (evaluateOriginalResults request geometry field candidate report extraFiles limits inputBits arithmeticBits
    requestPin geometryPin fieldPin candidatePin).map (fun _ => ())

#print axioms evaluateOriginals
#print axioms evaluateOriginalsCases
#print axioms evaluateOriginalsModes

end SciCert.FEM.SpacetimeRemapUncertaintySource
