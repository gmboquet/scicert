import SciCert.UQ.CalibratedPolygonPosterior

/-! Normalize exact or enclosing evidence, event and moment integrals for named
alternatives. Optional grouping supports scientific models with a second finite index. -/
namespace SciCert.UQ.CalibratedPosteriorMixture

open AffinePolygonMoments (Band)
open CalibratedPolygonPosterior (Masses FirstMoment Integrated empty addBand)

abbrev WorldId := String × String
abbrev Prior := List (WorldId × ℚ)

def subtractEndpoints (total part : Band) : Band := (total.1-part.1,total.2-part.2)

def probability (part other : Band) : Band :=
  let lo := part.1 + other.2
  let hi := part.2 + other.1
  (if lo = 0 then (if part.2 = 0 then 0 else 1) else part.1 / lo,
   if hi = 0 then (if other.2 = 0 then 1 else 0) else part.2 / hi)

def mean (z : Band) (m : FirstMoment) : Option Band := do
  let bounds ← m.support
  let a := m.bounds.1/z.1
  let b := m.bounds.1/z.2
  let c := m.bounds.2/z.1
  let d := m.bounds.2/z.2
  return (max bounds.1 (min (min a b) (min c d)), min bounds.2 (max (max a b) (max c d)))

structure Conditional where
  worlds : List (WorldId × Band)
  groups : List (String × Band)
  target : Band
  targetMean : Band
  orders : List Band
  predictions : List (String × Band)
  deriving DecidableEq

structure ScenarioReport where
  normalizer : Band
  conditional : Option Conditional
  deriving DecidableEq

def evidence (rows : List (WorldId × Masses)) : Band :=
  rows.foldl (fun acc (_,r) => addBand acc r.evidence) (0,0)

def scenario (groups withheld : List String) (order : Bool)
    (integrals : List (WorldId × Integrated)) (prior : Prior) : Option ScenarioReport := do
  let rows ← integrals.mapM fun row => do
    let weight ← prior.lookup row.1
    pure (row.1, row.2.masses.scale weight)
  let total := rows.foldl (fun acc row => acc.add row.2) (empty withheld)
  let z := total.evidence
  if z.1 = 0 then return ⟨z,none⟩ else
    guard (0 < z.1 ∧ z.1 ≤ z.2)
    let targetMean ← mean z total.moment
    let w := rows.map fun row =>
      (row.1, probability row.2.evidence (subtractEndpoints z row.2.evidence))
    let a := groups.map fun name =>
      let part := evidence (rows.filter (fun row => row.1.1 == name))
      (name, probability part (subtractEndpoints z part))
    let target := probability total.event total.complement
    let ordering := if order then
        [total.before, total.after, total.ties].map (fun p => probability p (subtractEndpoints z p))
      else []
    let predictions ← total.predictions.mapM fun (name,m) => do return (name, ← mean z m)
    return ⟨z, some ⟨w,a,target,targetMean,ordering,predictions⟩⟩

structure FlatConditional where
  worlds : List (String × Band)
  target : Band
  targetMean : Band
  orders : List Band
  predictions : List (String × Band)
  deriving DecidableEq

structure ScenarioView where
  normalizer : Band
  conditional : Option FlatConditional
  deriving DecidableEq

/-- Publish ungrouped world probabilities when world labels are unambiguous. -/
def ScenarioReport.flat (r : ScenarioReport) : Option ScenarioView := do
  match r.conditional with
  | none => return ⟨r.normalizer, none⟩
  | some c =>
    let worlds := c.worlds.map fun (key, probability) => (key.2, probability)
    guard (worlds.map Prod.fst).Nodup
    return ⟨r.normalizer, some ⟨worlds,c.target,c.targetMean,c.orders,c.predictions⟩⟩

end SciCert.UQ.CalibratedPosteriorMixture
