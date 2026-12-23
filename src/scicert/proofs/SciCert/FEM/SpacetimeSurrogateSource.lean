import SciCert.FEM.SpacetimeSurrogate

/-! Check the original reference and surrogate roles, their common parameter
support, and the nominal surrogate values of every original donor cell. -/
namespace SciCert.FEM.SpacetimeSurrogateSource

open SciCert.Wire SciCert.FEM.SpacetimeSurrogate
open SciCert.FEM.SpacetimeRemapUncertainty (Band DonorValue DonorResponse)

abbrev Object := List (String × Value)

def object? : Value → Option Object
  | .object fields => some fields
  | _ => none

def label? : Value → Option String
  | .string name => if name = "" then none else some name
  | _ => none

private def integer? : Value → Option Int
  | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
  | _ => none

def unit? (value : Value) : Option (List Int) := do
  let axes ← Fields.array? integer? value
  guard (axes.length = 7)
  return axes

def band? (bits : Nat) : Value → Option Band
  | .array [a, b] => do
    let lo ← Fields.rational? bits a
    let hi ← Fields.rational? bits b
    guard (lo ≤ hi)
    return (lo, hi)
  | _ => none

def qField? (bits : Nat) (fields : Object) (name : String) : Option Rat :=
  Fields.field? fields name >>= Fields.rational? bits

def checkQ? (bits : Nat) (fields : Object) (name : String) (expected : Rat) : Option Unit := do
  let value ← qField? bits fields name
  guard (value = expected)

def checkBand? (bits : Nat) (fields : Object) (name : String) (expected : Band) : Option Unit := do
  let band ← Fields.field? fields name >>= band? bits
  guard (band = expected)

structure Reading where
  quantity : String
  representation : String
  unit : List Int
  window : Band
  deriving DecidableEq

def reading? (bits : Nat) (fields : Object) : Option Reading := do
  let quantity ← Fields.field? fields "quantity" >>= label?
  let representation ← Fields.field? fields "representation" >>= label?
  guard (representation = "space-time-mean-intensity" ∨ representation = "time-mean-extensive-amount")
  let units ← Fields.field? fields "unit" >>= unit?
  let window ← Fields.field? fields "window" >>= band? bits
  guard (window.1 < window.2)
  return ⟨quantity, representation, units, window⟩

private def byName {α : Type} (rows : List (String × α)) : List (String × α) :=
  rows.stableSort (fun left right => decide (left.1 ≤ right.1))

private def axes? (bits : Nat) (value : Value) : Option ParameterBox := do
  let fields ← object? value
  guard (!fields.isEmpty)
  let axes ← fields.mapM fun (name, row) => do
    let _ ← label? (.string name)
    return (name, ← band? bits row)
  return byName axes

private def point? (bits : Nat) (box : ParameterBox) (value : Value) : Option Point := do
  let fields ← Fields.object? (box.map Prod.fst) value
  box.mapM fun (name, (lo, hi)) => do
    let coordinate ← qField? bits fields name
    guard (lo ≤ coordinate ∧ coordinate ≤ hi)
    return (name, coordinate)

private def affine? (bits : Nat) (names : List String) (value : Value) : Option Polynomial := do
  let fields ← Fields.object? ["offset", "coefficients"] value
  let offset ← qField? bits fields "offset"
  let coefficients ← Fields.field? fields "coefficients" >>= object?
  let terms ← coefficients.mapM fun (name, value) => do
    guard (names.contains name)
    let coefficient ← Fields.rational? bits value
    return ([(name, 1)], coefficient)
  return ([], offset) :: terms

private def term? (bits : Nat) (names : List String) (value : Value) : Option (Powers × Rat) := do
  let fields ← Fields.object? ["powers", "coefficient"] value
  let powers ← Fields.field? fields "powers" >>= object?
  let powers ← powers.mapM fun (name, power) => do
    guard (names.contains name)
    let degree ← Fields.natural? 4 power
    guard (0 < degree)
    return (name, degree)
  guard ((powers.map Prod.snd).sum ≤ 4)
  let value ← qField? bits fields "coefficient"
  guard (value ≠ 0)
  return (byName powers, value)

private def polynomial? (bits : Nat) (names : List String) (value : Value) : Option Polynomial := do
  let fields ← Fields.object? ["terms"] value
  let terms ← Fields.field? fields "terms" >>= Fields.array? (term? bits names)
  guard ((terms.map Prod.fst).Nodup)
  return terms

private structure Model where
  box : ParameterBox
  donors : DonorModels
  polynomial : Bool

private def model? (bits : Nat) (reading : Reading) (sourceGrid field : String)
    (donors : List DonorValue) (value : Value) : Option Model := do
  let fields ← Fields.object? ["format", "quantity", "representation", "unit", "window", "source_grid",
    "source_field", "axes", "donor_means"] value
  Fields.field? fields "source_grid" >>= Fields.literal? sourceGrid
  Fields.field? fields "source_field" >>= Fields.literal? field
  let boundReading ← reading? bits fields
  guard (boundReading = reading)
  let format ← Fields.field? fields "format" >>= label?
  let polynomial := format == "scicert-spacetime-donor-polynomial-mean-map/1"
  guard (polynomial || format == "scicert-spacetime-donor-affine-mean-map/1")
  let box ← Fields.field? fields "axes" >>= axes? bits
  let names := box.map Prod.fst
  let rows ← Fields.field? fields "donor_means" >>= Fields.object? (donors.map DonorValue.name)
  let models ← rows.mapM fun (name, row) => do
    let terms ← (if polynomial then polynomial? bits names else affine? bits names) row
    return (name, terms)
  return ⟨box, models, polynomial⟩

def loadPair? (bits : Nat) (limits : SciCert.Wire.Limits) (reading : Reading)
    (sourceGrid field : String) (donors : List DonorValue) (files : List (String × List UInt8))
    (witness : Value) : Option ModelPair := do
  let supplied ← object? witness
  let depthValue := Fields.field? supplied "subdivision_depth"
  let keys := ["reference_model_sha256", "surrogate_model_sha256", "parameter_point"]
  let fields ← Fields.object? (keys ++ (if depthValue.isSome then ["subdivision_depth"] else [])) witness
  let referencePin ← Fields.field? fields "reference_model_sha256" >>= label?
  let surrogatePin ← Fields.field? fields "surrogate_model_sha256" >>= label?
  let referenceBytes ← files.lookup referencePin
  let surrogateBytes ← files.lookup surrogatePin
  let readModel := model? bits reading sourceGrid field donors
  let reference ← Fields.decodeBytes readModel referenceBytes limits
  let surrogate ← Fields.decodeBytes readModel surrogateBytes limits
  guard (reference.box = surrogate.box)
  guard (depthValue.isSome = (reference.polynomial || surrogate.polynomial))
  let depth ← match depthValue with
    | none => some none
    | some raw => some <$> Fields.natural? 12 raw
  let point ← Fields.field? fields "parameter_point" >>= point? bits reference.box
  let _ ← donors.mapM fun donor => do
    let terms ← surrogate.donors.lookup donor.name
    let value ← evaluateAt? point terms
    guard (value = donor.center)
  return ⟨reference.box, point, reference.donors, surrogate.donors, depth, referencePin, surrogatePin⟩

private def assessmentFields? (bits : Nat) (pair : ModelPair) (value : Value) : Option Object := do
  let common := ["format", "parameter_point", "parameter_box", "reference_response_enclosure",
    "surrogate_response_enclosure", "signed_reference_minus_surrogate_enclosure",
    "empirical_model_adequacy_established"]
  let extra := if pair.depth.isSome then
    ["bound_method", "absolute_discrepancy_upper_bound", "subdivision_depth"]
  else ["maximum_absolute_discrepancy"]
  let fields ← Fields.object? (common ++ extra) value
  let point ← Fields.field? fields "parameter_point" >>= point? bits pair.box
  let box ← Fields.field? fields "parameter_box" >>= axes? bits
  guard (point = pair.point ∧ box = pair.box)
  return fields

private def checkReportedRanges? (bits : Nat) (pair : ModelPair) (fields : Object)
    (ranges : Enclosure) : Option Unit := do
  checkBand? bits fields "reference_response_enclosure" ranges.reference
  checkBand? bits fields "surrogate_response_enclosure" ranges.surrogate
  checkBand? bits fields "signed_reference_minus_surrogate_enclosure" ranges.discrepancy
  let bound := max (abs ranges.discrepancy.1) (abs ranges.discrepancy.2)
  let .bool false ← Fields.field? fields "empirical_model_adequacy_established" | none
  match pair.depth with
  | none =>
    Fields.field? fields "format" >>= Fields.literal? "scicert-spacetime-affine-surrogate-witness-result/1"
    checkQ? bits fields "maximum_absolute_discrepancy" bound
  | some depth =>
    Fields.field? fields "format" >>= Fields.literal? "scicert-spacetime-polynomial-surrogate-witness-result/1"
    Fields.field? fields "bound_method" >>= Fields.literal? "exact-rational-tensor-bernstein-dyadic-convex-hull/v1"
    let reported ← Fields.field? fields "subdivision_depth" >>= Fields.natural? 12
    guard (reported = depth)
    checkQ? bits fields "absolute_discrepancy_upper_bound" bound

/-- Compare the full witness report with the original model pair after applying
one original remap functional to both models. -/
def checkAssessmentRanges? (bits : Nat) (pair : ModelPair) (donors : List DonorResponse)
    (value : Value) : Option Enclosure := do
  let fields ← assessmentFields? bits pair value
  let ranges ← enclose? pair donors
  checkReportedRanges? bits pair fields ranges
  return ranges

def checkAssessment? (bits : Nat) (pair : ModelPair) (donors : List DonorResponse)
    (value : Value) : Option Band :=
  (checkAssessmentRanges? bits pair donors value).map Enclosure.reference

theorem checkedAssessment_computed (bits : Nat) (pair : ModelPair) (donors : List DonorResponse)
    (value : Value) {ranges : Enclosure} (accepted : checkAssessmentRanges? bits pair donors value = some ranges) :
    enclose? pair donors = some ranges := by
  unfold checkAssessmentRanges? at accepted
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨computed, produced, checked⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, _, issued⟩ := Option.bind_eq_some_iff.mp checked
  have same : computed = ranges := Option.some.inj issued
  simpa only [same] using produced

end SciCert.FEM.SpacetimeSurrogateSource
