import SciCert.UQ.CoupledChronologyOriginals
import SciCert.UQ.CoupledJointPrediction
import SciCert.Wire.ValueEquality

/-! Bind a joint future rectangle and the chronology prior to the same original request. -/
namespace SciCert.UQ.CoupledChronologyJointPredictiveOriginals

open SciCert.Wire SciCert.Wire.Fields

private def projections? (request : Value) : Option (Value × Value) := do
  let .object original := request | none
  let ordered ← match field? original "report_temporal_order" with
    | none => some false
    | some (.bool true) => some true
    | _ => none
  let keys := ["format", "model_digest", "target_id", "steps", "law", "history_priors",
    "event", "withheld_channels", "chronology_prior", "joint_future_readings"]
  let fields ← object? (keys ++ (if ordered then ["report_temporal_order"] else [])) request
  literal? "scicert-coupled-history-posterior-request/16" (← field? fields "format")
  let chronologyFormat := if ordered then "scicert-coupled-history-posterior-request/14"
    else "scicert-coupled-history-posterior-request/6"
  let fit := fields.filterMap fun (key, value) =>
    if key = "joint_future_readings" ∨ key = "report_temporal_order" then none
    else if key = "format" then some (key, Value.string chronologyFormat)
    else some (key, value)
  let forecast := fields.filterMap fun (key, value) =>
    if key = "chronology_prior" ∨ key = "report_temporal_order" then none
    else if key = "format" then some (key, Value.string "scicert-coupled-history-posterior-request/9")
    else if key = "law" then
      some (key, Value.string "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1")
    else some (key, value)
  return (.object fit, .object forecast)

def fitRequest? (request : Value) : Option Value := (projections? request).map Prod.fst

def instrumentRequest? (request : Value) : Option Value := (projections? request).map Prod.snd

def setRequest? (request : Value) : Option Value := (fitRequest? request).bind CoupledChronologyOriginals.setRequest?

def registration (request wrapper model : Value) (wrapperPin targetId : String) :
    Option (CoupledChronologyOriginals.Registration × List CoupledPosteriorPredictive.Registration) := do
  let (fit, forecast) ← projections? request
  let chronology ← CoupledChronologyOriginals.registration fit model wrapperPin targetId
  let instruments ← CoupledJointPrediction.registration forecast wrapper model
  guard (instruments.all fun instrument => chronology.withheld.contains instrument.channel)
  return (chronology, instruments)

theorem registration_source {request wrapper model wrapperPin targetId chronology instruments}
    (bound : registration request wrapper model wrapperPin targetId = some (chronology, instruments)) :
    ∃ fit forecast, fitRequest? request = some fit ∧ instrumentRequest? request = some forecast ∧
      CoupledChronologyOriginals.registration fit model wrapperPin targetId = some chronology ∧
      CoupledJointPrediction.registration forecast wrapper model = some instruments ∧
      ∀ instrument ∈ instruments, instrument.channel ∈ chronology.withheld := by
  unfold registration at bound
  obtain ⟨⟨fit, forecast⟩, projected, rest⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨prior, registered, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨selected, queried, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, checked, finished⟩ := Option.bind_eq_some_iff.mp rest
  let available := selected.all fun instrument => prior.withheld.contains instrument.channel
  have withheld : available = true := by
    by_contra refused
    have rejected : (guard (available = true) : Option Unit) = none := by simp [guard, refused]
    change (guard (available = true) : Option Unit) = some _ at checked
    rw [rejected] at checked
    contradiction
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj finished)
  refine ⟨fit, forecast, by simp [fitRequest?, projected], by simp [instrumentRequest?, projected],
    registered, queried, ?_⟩
  intro instrument used
  simpa using List.all_eq_true.mp withheld instrument used

#print axioms registration_source

end SciCert.UQ.CoupledChronologyJointPredictiveOriginals
