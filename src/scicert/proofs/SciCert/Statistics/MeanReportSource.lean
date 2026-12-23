import SciCert.Statistics.MeanReport
import SciCert.Statistics.UniformBoxSource

namespace SciCert.Statistics.MeanReportSource
open SciCert.Wire SciCert.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option MeanReport.Claim := do
  let f ← object? ["format","procedure","inputs","values","execution_error","center","radius"] value
  literal? "scicert-mean-report-claim/0.1" (← field? f "format")
  let procedure ← UniformBoxSource.claim? bits (← field? f "procedure")
  let inputs ← array? (array? (rational? bits)) (← field? f "inputs")
  let values ← array? (rational? bits) (← field? f "values")
  if inputs.length ≤ 128 ∧ values.length ≤ 128 ∧ (inputs.all (fun row => row.length ≤ 16)) then
    some ⟨procedure,inputs,values,← rational? bits (← field? f "execution_error"),
      ← rational? bits (← field? f "center"),← rational? bits (← field? f "radius")⟩
  else none
end SciCert.Statistics.MeanReportSource
