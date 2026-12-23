import SciCert.Wire.StableSort
import SciCert.Statistics.AffineMeasurementOriginals
import SciCert.UQ.CalibratedPosteriorMixture

/-! Original finite history rosters, normalized priors, physical domains and named posterior reports. -/
namespace SciCert.UQ.CalibratedPosteriorStudy

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open AffineFeasibility (Row entry)
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated)
open CalibratedPosteriorMixture (WorldId Prior ScenarioReport ScenarioView)

/-- The auxiliary unit interval for a one-coordinate prior carries no physical constraint. -/
def plane (n : Nat) (row : Row) : Form :=
  ⟨row.bound, -(entry row.coeffs 0), if n = 1 then 0 else -(entry row.coeffs 1)⟩

def physicalDomain {n} (box : Fin n → Band) (restrictions : List Row) : Option Region := do
  let axes := List.ofFn box
  let bounds : Band × Band ← match axes with
    | [x] => some (x,(0,1))
    | [x,y] => some (x,y)
    | _ => none
  return (restrictions.map (plane n)).foldl Region.clip (Region.rectangle bounds.1 bounds.2)

def lawRoster (physicalModel : Value) (targetId : String) : Option (List (String × String)) := do
  let .object m := physicalModel | none
  literal? "scicert-finite-world-measurement-model/4" (← field? m "format")
  literal? targetId (← field? m "target_id")
  let .object roster ← field? m "worlds" | none
  guard (2 ≤ roster.length ∧ roster.length ≤ 64 ∧ (roster.map Prod.fst).Nodup)
  (roster.stableSort (fun a b => a.1 ≤ b.1)).mapM fun (name,value) => do
    let _ ← label? (.string name)
    let row ← object? ["dynamics"] value
    let .string lawPin ← field? row "dynamics" | none
    return (name,lawPin)

def withheld? (v : Value) : Option (List String) := do
  let names ← array? label? v
  guard names.Nodup
  return names.stableSort (fun a b => a ≤ b)

private def originalPrior (names : List String) (v : Value) : Option Prior := do
  let fs ← object? names v
  let weights : Prior ← names.mapM fun w => do
    let weight ← rational? 256 (← field? fs w)
    guard (0 ≤ weight)
    return (("",w),weight)
  guard ((weights.map Prod.snd).sum = 1)
  return weights

def namedPriors (names : List String) (v : Value) : Option (List (String × Prior)) := do
  let .object weightRows := v | none
  guard (0 < weightRows.length ∧ weightRows.length ≤ 64 ∧ (weightRows.map Prod.fst).Nodup)
  (weightRows.stableSort (fun a b => a.1 ≤ b.1)).mapM fun (name,value) => do
    let _ ← label? (.string name)
    return (name, ← originalPrior names value)

structure Study (W : Type) where
  worlds : List W
  name : W → String
  integral : W → Integrated
  priors : List (String × Prior)
  withheld : List String
  ordered : Bool := false

variable {W : Type}

def Study.integralRows (s : Study W) : List (WorldId × Integrated) :=
  s.worlds.map fun w => (("",s.name w),s.integral w)

def Study.scenarios (s : Study W) : Option (List (String × ScenarioReport)) := do
  let rows := s.integralRows
  s.priors.mapM fun (name,prior) => do
    return (name, ← CalibratedPosteriorMixture.scenario [""] s.withheld s.ordered rows prior)

def Study.scenarioViews (s : Study W) : Option (List (String × ScenarioView)) := do
  let reports ← s.scenarios
  reports.mapM fun (name,r) => do return (name, ← r.flat)

def Study.kind (s : Study W) (exact : Bool) : Option String := do
  let reports ← s.scenarios
  if reports.all (fun r => r.2.normalizer.2 == 0) then return "zero-evidence"
  if reports.all (fun r => r.2.conditional.isNone) then return "unresolved"
  if reports.any (fun r => r.2.conditional.isNone) then return "partially-defined-posterior"
  return if exact then "exact-model-conditional-posterior" else "outer-enclosure"

/-- The robust range is defined only when every registered prior has a positive lower normalizer. -/
def Study.robust (s : Study W) : Option (Option Band) := do
  let reports ← s.scenarios
  let bands : Option (List Band) := reports.mapM (fun r => r.2.conditional.map (fun conditional => conditional.target))
  match bands with
  | some (p :: ps) => return some (ps.foldl (fun acc q => (min acc.1 q.1, max acc.2 q.2)) p)
  | _ => return none

end SciCert.UQ.CalibratedPosteriorStudy
