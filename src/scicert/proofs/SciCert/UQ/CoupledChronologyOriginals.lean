import SciCert.Wire.StableSort
import SciCert.UQ.CoupledPosteriorOriginals

/-! Registration of a world-conditional mixture of chronology priors. Each
window names a component of the shared physical prior. Its probability
weight is fixed separately for every world before fitting any reading. -/
namespace SciCert.UQ.CoupledChronologyOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffinePolygonMoments (Band)
open CalibratedPosteriorMixture (Prior)
open AffineMeasurementOriginals (label?)

structure Registration where
  first : String
  second : String
  windows : List (String × Band)
  worldWeights : List (String × List (String × ℚ))
  roster : List (String × String)
  priors : List (String × Prior)
  event : Band
  withheld : List String
  steps : Nat
  deriving DecidableEq

private def fields? (request : Value) : Option (List (String × Value)) := do
  let q ← object? ["format","model_digest","target_id","steps","law","history_priors","event",
    "withheld_channels","chronology_prior"] request
  let .string fmt ← field? q "format" | none
  guard (fmt = "scicert-coupled-history-posterior-request/6" ∨ fmt = "scicert-coupled-history-posterior-request/14")
  literal? "world-conditional-lag-mixture/conditionally-independent-triangular-readings/v1" (← field? q "law")
  return q

/-- Recover the registered ODE and instrument inputs on the same mesh. -/
def setRequest? (request : Value) : Option Value := do
  let q ← fields? request
  let steps ← natural? 4096 (← field? q "steps")
  guard (0 < steps)
  return .object [("format",.string "scicert-coupled-history-set-request/1"),
    ("model_digest",← field? q "model_digest"),("target_id",← field? q "target_id"),("steps",← field? q "steps")]

private def weights? (names : List String) (value : Value) : Option (List (String × ℚ)) := do
  let fs ← object? names value
  let row ← names.mapM fun name => do
    let a ← rational? 256 (← field? fs name)
    guard (0 ≤ a)
    return (name,a)
  guard ((row.map Prod.snd).sum = 1)
  return row

def registration (request model : Value) (wrapperPin targetId : String) : Option Registration := do
  let q ← fields? request
  literal? wrapperPin (← field? q "model_digest")
  literal? targetId (← field? q "target_id")
  let steps ← natural? 4096 (← field? q "steps")
  guard (0 < steps)
  let roster ← CalibratedPosteriorStudy.lawRoster model targetId
  let names := roster.map Prod.fst
  let priors ← CalibratedPosteriorStudy.namedPriors names (← field? q "history_priors")
  let e ← object? ["lower","upper"] (← field? q "event")
  let lo ← rational? 256 (← field? e "lower")
  let hi ← rational? 256 (← field? e "upper")
  guard (lo ≤ hi)
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  let prior ← object? ["first","second","windows","world_weights"] (← field? q "chronology_prior")
  let first ← label? (← field? prior "first")
  let second ← label? (← field? prior "second")
  let .object m := model | none
  let .object channels ← field? m "channels" | none
  let instruments := channels.map Prod.fst
  guard (first ≠ second ∧ first ∈ instruments ∧ second ∈ instruments ∧ ∀ k ∈ withheld, k ∈ instruments)
  let .object raw ← field? prior "windows" | none
  guard (0 < raw.length ∧ raw.length ≤ 64 ∧ (raw.map Prod.fst).Nodup)
  let windows ← (raw.stableSort fun a b => a.1 ≤ b.1).mapM fun (k,v) => do
    let _ ← label? (.string k)
    let band ← ProxyCalibrationOriginals.band? v
    return (k,band)
  let ws ← object? names (← field? prior "world_weights")
  let worldWeights ← names.mapM fun w => do
    return (w,← weights? (windows.map Prod.fst) (← field? ws w))
  return ⟨first,second,windows,worldWeights,roster,priors,(lo,hi),withheld,steps⟩

end SciCert.UQ.CoupledChronologyOriginals
