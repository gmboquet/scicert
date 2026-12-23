import SciCert.Statistics.StagedContinuousTrace

/-! Compare the public staged response and uncertainty columns to the
original, certificate-checked reduction for each target and fitted reading. -/
namespace SciCert.Statistics.StagedContinuousPublicDetails

open SciCert.Wire SciCert.Wire.Fields
open StagedContinuousStudy (Band FittedProbe)
open StagedContinuousCandidate (FittedReduction ProbeReduction)
open StagedContinuousProjection (readPoint)
open StagedContinuousTrace (CheckedLeaf)

def band? (raw : Value) : Option Band := do
  let .array [lower, upper] := raw | none
  let lo ← rational? 32768 lower
  let hi ← rational? 32768 upper
  guard (lo ≤ hi)
  return (lo, hi)

private def checkErrors (r : ProbeReduction) (d : Nat) (record : List (String × Value)) : Option Unit := do
  let age ← band? (← field? record "nominal_age_seconds")
  let forcing ← band? (← field? record "forcing_rate_bounds")
  let quadratic ← rational? 32768 (← field? record "quadratic_reduction_error")
  let interaction ← rational? 32768 (← field? record "forcing_age_product_error")
  let structural ← rational? 32768 (← field? record "structural_error")
  let expected := r.enclosure d
  guard (age = r.age.band r.probe.age ∧ forcing = r.forcing.band r.segment.rate ∧
    quadratic = expected.quadratic ∧ interaction = expected.interaction ∧ structural = expected.structural)

private def errorKeys := ["nominal_age_seconds", "forcing_rate_bounds", "quadratic_reduction_error",
  "forcing_age_product_error", "structural_error"]

private def checkResponse (axes : List String) (r : FittedReduction) (responses errors : List (String × Value)) :
    Option Unit := do
  let channel ← object? ["constant", "coefficients"] (← field? responses r.name)
  let constant ← rational? 32768 (← field? channel "constant")
  let coefficients ← readPoint axes (← field? channel "coefficients")
  let expected := (r.response.enclosure axes.length).nominal
  guard (constant = expected.base ∧ coefficients = expected.coefficients)
  let fields ← object? (errorKeys ++ ["original_age_seconds", "original_reading_bounds"]) (← field? errors r.name)
  checkErrors r.response axes.length fields
  let originalAge ← band? (← field? fields "original_age_seconds")
  let originalReading ← band? (← field? fields "original_reading_bounds")
  guard (originalAge = r.original.age ∧ originalReading = r.original.reading)

def check {world : StagedContinuousStudy.World} (axes : List String) (cells : List (CheckedLeaf world))
    (responses errors : Value) : Option Unit := do
  let .array responses := responses | none
  let .array errors := errors | none
  guard (cells.length = responses.length ∧ cells.length = errors.length)
  for (entry, (simulated, uncertainty)) in cells.zip (responses.zip errors) do
    let cell := entry.cell.verified.cell
    let names := cell.fitted.map FittedReduction.name
    let published ← object? names simulated
    let errorFields ← object? ["target", "channels"] uncertainty
    let target ← object? errorKeys (← field? errorFields "target")
    let channels ← object? names (← field? errorFields "channels")
    checkErrors cell.target axes.length target
    for binding in cell.fitted do
      checkResponse axes binding published channels

end SciCert.Statistics.StagedContinuousPublicDetails
