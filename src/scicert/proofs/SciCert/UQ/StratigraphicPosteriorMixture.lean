import SciCert.UQ.StratigraphicPosteriorOriginals

/-! Model-conditional posterior arithmetic. Disjoint alternatives contribute
separate enclosing masses. Normalization requires a positive lower normalizer,
and a shared numerator is used only once in each probability ratio. -/
namespace SciCert.UQ.StratigraphicPosteriorMixture

open AffinePolygonMoments (Band)
open CalibratedPolygonPosterior (Masses FirstMoment Integrated empty addBand)
open StratigraphicPosteriorOriginals (Reconstruction Prior WorldId)

abbrev probability := CalibratedPosteriorMixture.probability

structure Conditional where
  worlds : List (WorldId × Band)
  archives : List (String × Band)
  target : Band
  targetMean : Band
  orders : List Band
  predictions : List (String × Band)
  deriving DecidableEq

structure ScenarioReport where
  normalizer : Band
  conditional : Option Conditional
  deriving DecidableEq

def scenario (archives withheld : List String) (order : Bool)
    (integrals : List (WorldId × Integrated)) (prior : Prior) : Option ScenarioReport := do
  let r ← CalibratedPosteriorMixture.scenario archives withheld order integrals prior
  return ⟨r.normalizer, r.conditional.map fun c =>
    ⟨c.worlds,c.groups,c.target,c.targetMean,c.orders,c.predictions⟩⟩

def forPrior (study : Reconstruction) (rows : List (WorldId × Integrated))
    (prior : Prior) : Option ScenarioReport :=
  scenario (study.archives.map StratigraphicPosteriorOriginals.ArchiveIntegrals.name)
    study.withheld study.order rows prior

def named (study : Reconstruction) (rows : List (WorldId × Integrated))
    (entry : String × Prior) : Option (String × ScenarioReport) := do
  return (entry.1, ← forPrior study rows entry.2)

def scenarios (study : Reconstruction) (followup : Bool) :
    Option (List (String × ScenarioReport)) := do
  let integrals ← study.phaseIntegrals followup
  study.priors.mapM (named study integrals)

def followupProbability (fit update : Band) : Option Band :=
  if 0 < fit.1 then some (update.1/fit.2,min 1 (update.2/fit.1)) else none

structure DatePrediction where
  name : String
  fit : Band
  updated : Band
  deriving DecidableEq

def DatePrediction.bounds (r : DatePrediction) : Option Band :=
  followupProbability r.fit r.updated

def datePrediction (study : Reconstruction) (fit update : List (WorldId × Integrated))
    (entry : String × Prior) : Option DatePrediction := do
  let f ← forPrior study fit entry.2
  let u ← forPrior study update entry.2
  return ⟨entry.1,f.normalizer,u.normalizer⟩

def datePredictions (study : Reconstruction) : Option (List DatePrediction) := do
  let fit ← study.phaseIntegrals false
  let update ← study.phaseIntegrals true
  study.priors.mapM (datePrediction study fit update)

def followupProbabilities (study : Reconstruction) : Option (List (String × Option Band)) :=
  (datePredictions study).map (List.map fun r => (r.name,r.bounds))

def phaseKind (study : Reconstruction) (followup : Bool) : Option String := do
  let exactPhase ← study.phaseExact followup
  let reports ← scenarios study followup
  if reports.all (fun s => s.2.normalizer.2 == 0) then return "zero-evidence"
  if reports.all (fun s => s.2.conditional.isNone) then return "unresolved"
  if reports.any (fun s => s.2.conditional.isNone) then return "partially-defined-posterior"
  return if exactPhase then "exact-model-conditional-posterior" else "outer-enclosure"

end SciCert.UQ.StratigraphicPosteriorMixture
