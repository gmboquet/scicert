import SciCert.UQ.CoupledChronologyOriginals

/-! Original request for inference about a named chronology component draw.
The registered windows, their world-specific weights, the observations and
the target event pass unchanged to the chronology-mixture decoder. -/
namespace SciCert.UQ.CoupledChronologyComponentOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open CoupledChronologyOriginals (Registration)

def selection? (request : Value) : Option (Value × String) := do
  let fs ← object? ["format","model_digest","target_id","steps","law","history_priors","event",
    "withheld_channels","chronology_prior","chronology_component"] request
  literal? "scicert-coupled-history-posterior-request/7" (← field? fs "format")
  let selected ← AffineMeasurementOriginals.label? (← field? fs "chronology_component")
  let base := fs.filterMap fun (key,v) =>
    if key = "chronology_component" then none
    else if key = "format" then some (key,Value.string "scicert-coupled-history-posterior-request/6")
    else some (key,v)
  return (.object base,selected)

def project? (request : Value) : Option Value := (selection? request).map Prod.fst

def setRequest? (request : Value) : Option Value := (project? request).bind CoupledChronologyOriginals.setRequest?

def registration (request model : Value) (wrapperPin targetId : String) : Option (Registration × String) := do
  let (base,selected) ← selection? request
  let q ← CoupledChronologyOriginals.registration base model wrapperPin targetId
  guard (selected ∈ q.windows.map Prod.fst)
  return (q,selected)

theorem registration_source {request model wrapperPin targetId q selected}
    (bound : registration request model wrapperPin targetId = some (q,selected)) :
    ∃ base, selection? request = some (base,selected) ∧ project? request = some base ∧
      CoupledChronologyOriginals.registration base model wrapperPin targetId = some q ∧ selected ∈ q.windows.map Prod.fst := by
  unfold registration at bound
  obtain ⟨⟨base,key⟩,input,rest⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨r,parsed,rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases registered : key ∈ r.windows.map Prod.fst
  · have eq : (r,key) = (q,selected) := by simpa [registered] using rest
    cases eq
    exact ⟨base,input,by simp [project?,input],parsed,registered⟩
  · simp [registered] at rest

#print axioms registration_source
end SciCert.UQ.CoupledChronologyComponentOriginals
