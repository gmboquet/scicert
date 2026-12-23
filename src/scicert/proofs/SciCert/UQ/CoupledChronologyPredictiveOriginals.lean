import SciCert.UQ.CoupledChronologyOriginals
import SciCert.UQ.CoupledPosteriorPredictive

/-! A forecast combines the registered chronology prior with the original
withheld channel and its affine output chart. The instrument projection is
used only to decode that instrument. Fitted likelihoods use the chronology
mixture recovered from the same source request. -/
namespace SciCert.UQ.CoupledChronologyPredictiveOriginals

open SciCert.Wire SciCert.Wire.Fields

private def projections? (request : Value) : Option (Value × Value) := do
  let fields ← object? ["format","model_digest","target_id","steps","law","history_priors","event",
    "withheld_channels","chronology_prior","future_reading"] request
  let .string format ← field? fields "format" | none
  guard (format = "scicert-coupled-history-posterior-request/8" ∨ format = "scicert-coupled-history-posterior-request/15")
  let modeFormat := if format = "scicert-coupled-history-posterior-request/15" then
    "scicert-coupled-history-posterior-request/14" else "scicert-coupled-history-posterior-request/6"
  let mixture := fields.filterMap fun (k,v) =>
    if k = "future_reading" then none
    else if k = "format" then some (k,Value.string modeFormat)
    else some (k,v)
  let instrument := fields.filterMap fun (k,v) =>
    if k = "chronology_prior" then none
    else if k = "format" then some (k,Value.string "scicert-coupled-history-posterior-request/4")
    else if k = "law" then
      some (k,Value.string "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1")
    else some (k,v)
  return (.object mixture,.object instrument)

def project? (request : Value) : Option Value := (projections? request).map Prod.fst

def predictiveRequest? (request : Value) : Option Value := (projections? request).map Prod.snd

def setRequest? (request : Value) : Option Value := (project? request).bind CoupledChronologyOriginals.setRequest?

def registration (request wrapper model : Value) (wrapperPin targetId : String) :
    Option (CoupledChronologyOriginals.Registration × CoupledPosteriorPredictive.Registration) := do
  let (base,instrument) ← projections? request
  let q ← CoupledChronologyOriginals.registration base model wrapperPin targetId
  let f ← CoupledPosteriorPredictive.registration instrument wrapper model true
  guard (f.channel ∈ q.withheld)
  return (q,f)

theorem registration_source {request wrapper model wrapperPin targetId q f}
    (bound : registration request wrapper model wrapperPin targetId = some (q,f)) :
    ∃ base instrument, project? request = some base ∧ predictiveRequest? request = some instrument ∧
      CoupledChronologyOriginals.registration base model wrapperPin targetId = some q ∧
      CoupledPosteriorPredictive.registration instrument wrapper model true = some f ∧ f.channel ∈ q.withheld := by
  unfold registration at bound
  obtain ⟨⟨base,instrument⟩,splitSource,rest⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨prior,registered,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨future,selected,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases held : future.channel ∈ prior.withheld
  · have eq : (prior,future) = (q,f) := by simpa [held] using rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨base,instrument,by simp [project?,splitSource],by simp [predictiveRequest?,splitSource],
      registered,selected,held⟩
  · simp [held] at rest

#print axioms registration_source
end SciCert.UQ.CoupledChronologyPredictiveOriginals
