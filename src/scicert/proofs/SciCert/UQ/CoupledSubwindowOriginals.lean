import SciCert.UQ.CoupledHorizonMean

/-! The subwindow request uses the original horizon-mean packet grammar. Coverage
of its absolute dates is established separately on every reconstructed world. -/
namespace SciCert.UQ.CoupledSubwindowOriginals

open SciCert.Wire SciCert.Wire.Fields

private def windowPacket (request : Value) : Option Value := do
  let fields ← object? ["format","model_digest","target_id","steps","window"] request
  literal? "scicert-coupled-horizon-mean-request/2" (← field? fields "format")
  return .object [("format",.string "scicert-coupled-horizon-mean-request/1"),
    ("model_digest",← field? fields "model_digest"),("steps",← field? fields "steps"),
    ("target_id",← field? fields "target_id"),("window",← field? fields "window")]

def readWindow (request : Value) (wrapper target : String) :
    Option (Nat × DissipativeWindowOriginals.Window) := do
  CoupledHorizonMean.readWindow (← windowPacket request) wrapper target

def setRequest? (request : Value) : Option Value := do
  CoupledHorizonMean.setRequest? (← windowPacket request)

end SciCert.UQ.CoupledSubwindowOriginals
