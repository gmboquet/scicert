import SciCert.Statistics.AffineForwardDynamics
import SciCert.Statistics.AffineMeasurementOriginals

/-! Each admissible world names an original discrete dynamical model. In each
world the target and every measured channel are evaluated with one shared
nuisance vector. Observations bind their time, clock and support to the probes
before their physical intervals are intersected with the simulated responses. -/
namespace SciCert.Statistics.ForwardMeasurementOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineFeasibility (Row)
open AffineMeasurementOriginals (Fields named label? inventory priorRows checkContext)
open AffineForwardDynamics (Response)

abbrev Projection := List Row × List ((ℚ × List ℚ) × List Row)

private structure Channel where
  source : String
  probe : Value
  type : Measures.Ty
  lower : ℚ
  upper : ℚ

private def channel (observed : List (String × Value)) (roster probes : Fields) (name : String) :
    Option Channel := do
  let f ← object? ["quantity","support","unit","source"] (← field? roster name)
  let quantity ← label? (← field? f "quantity")
  let support ← label? (← field? f "support")
  let chart ← MeasureSource.unit? 256 (← field? f "unit")
  let .string pin ← field? f "source" | none
  guard (Measures.digestSyntax pin)
  let probe ← field? probes name
  let p ← object? ["state","time","time_datum","support"] probe
  literal? support (← field? p "support")
  let .string time ← field? p "time" | none
  let .string datum ← field? p "time_datum" | none
  let raw ← observed.lookup pin
  let .object fields := raw | none
  let keys := ["format","channel","quantity","support","unit","time","time_datum","value","absolute_error"]
  let obs ← match fields.lookup "context" with
    | none => object? keys raw
    | some context => do checkContext context; object? ("context" :: keys) raw
  literal? "scicert-bounded-channel-observation/3" (← field? obs "format")
  literal? name (← field? obs "channel")
  literal? quantity (← field? obs "quantity")
  literal? support (← field? obs "support")
  literal? time (← field? obs "time")
  literal? datum (← field? obs "time_datum")
  let u ← MeasureSource.unit? 256 (← field? obs "unit")
  guard (u.type = chart.type)
  let center ← rational? 256 (← field? obs "value")
  let error ← rational? 256 (← field? obs "absolute_error")
  guard (0 ≤ error)
  return ⟨pin, probe, chart.type, (center-error)*u.scale+u.offset, (center+error)*u.scale+u.offset⟩

private def channelRows : List Channel → List Response → Option (List Row)
  | [], [] => some []
  | c :: cs, (ty,base,as) :: rest => do
    guard (ty = c.type)
    let rows ← channelRows cs rest
    return ⟨as, c.upper-base⟩ :: ⟨as.map Neg.neg, base-c.lower⟩ :: rows
  | _, _ => none

def reconstructValues (ref : Value) (observed simulated : List (String × Value)) (request : Value)
    (modelDigest target : String) (axes priorNames channelNames worldNames : List String) :
    Option Projection := do
  let r ← object? ["format","model_digest","target_id"] request
  literal? "scicert-joint-identification-request/1" (← field? r "format")
  guard (Measures.digestSyntax modelDigest && named target)
  literal? modelDigest (← field? r "model_digest")
  literal? target (← field? r "target_id")
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
                   "nuisance_constraints","channels","worlds","probes"] ref
  literal? "scicert-finite-world-measurement-model/3" (← field? m "format")
  let _ ← label? (← field? m "model_id")
  literal? target (← field? m "target_id")
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let _ ← label? (← field? coord "canonical_meaning")
  let _ ← label? (← field? coord "display_unit")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  let bounds ← inventory (← field? m "nuisance_bounds") axes 1
  let constraints ← inventory (← field? m "nuisance_constraints") priorNames 0
  let prior ← priorRows axes priorNames bounds constraints
  let roster ← inventory (← field? m "channels") channelNames 1
  let p ← object? ["target","channels"] (← field? m "probes")
  let ps ← object? channelNames (← field? p "channels")
  let observations ← channelNames.mapM (channel observed roster ps)
  let obsPins := observations.map Channel.source
  guard (obsPins.Nodup ∧ (observed.map Prod.fst).Perm obsPins)
  let probes := (← field? p "target") :: observations.map Channel.probe
  let worlds ← inventory (← field? m "worlds") worldNames 2
  let pins ← worldNames.mapM fun name => do
    let doc ← object? ["dynamics"] (← field? worlds name)
    let .string d ← field? doc "dynamics" | none
    guard (Measures.digestSyntax d && !obsPins.contains d)
    return d
  let available := simulated.map Prod.fst
  guard (available.Nodup ∧ available.all pins.contains)
  -- Distinct worlds may share one original model. Evaluate each original once.
  let projections ← simulated.mapM fun (d, dynamics) => do
    let some ((ty,base,as) :: responses) := AffineForwardDynamics.evaluate dynamics axes probes | none
    guard (ty = chart.type)
    let rows ← channelRows observations responses
    return (d, ((base, as), prior ++ rows))
  let results ← pins.mapM (fun pin => projections.lookup pin)
  return (prior, results)

/-- The two conditioned rows express membership of the simulated prediction
    in the original instrument's closed physical interval. -/
theorem measured_iff (base shift lo hi : ℝ) :
    (shift ≤ hi - base ∧ -shift ≤ base - lo) ↔ lo ≤ base + shift ∧ base + shift ≤ hi := by
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

#print axioms measured_iff
end SciCert.Statistics.ForwardMeasurementOriginals
