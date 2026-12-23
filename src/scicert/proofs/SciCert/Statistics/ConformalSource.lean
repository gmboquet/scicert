import SciCert.Statistics.ConformalReport
import SciCert.General.AffineFamilySource

namespace SciCert.Statistics.ConformalSource
open SciCert.Wire SciCert.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option Conformal.Claim := do
  let f ← object? ["format","output_type","calibration_count","rank","calibration_error","test_error","risk"] value
  literal? "scicert-conformal-claim/0.1" (← field? f "format")
  some ⟨← SciCert.Scientific.MeasureSource.type? (← field? f "output_type"),
    ← natural? 2147483646 (← field? f "calibration_count"),← natural? 2147483647 (← field? f "rank"),
    ← rational? (min bits 256) (← field? f "calibration_error"),
    ← rational? (min bits 256) (← field? f "test_error"),← rational? (min bits 256) (← field? f "risk")⟩

def family? (bits : Nat) (value : Value) : Option ConformalFamily.Claim := do
  let f ← object? ["format","family","procedure"] value
  literal? "scicert-conformal-family-claim/0.1" (← field? f "format")
  some ⟨← SciCert.General.AffineFamilySource.claim? bits (← field? f "family"),
    ← claim? bits (← field? f "procedure")⟩

def cutoff? (bits : Nat) (value : Value) : Option ConformalCutoff.Claim := do
  let f ← object? ["format","procedure","values","cutoff"] value
  literal? "scicert-conformal-cutoff-claim/0.1" (← field? f "format")
  let procedure ← claim? bits (← field? f "procedure")
  let values ← array? (rational? (min bits 256)) (← field? f "values")
  if values.length ≤ 1024 then
    let cutoff ← match ← field? f "cutoff" with
      | .null => some none
      | value => some (some (← rational? (min bits 256) value))
    some ⟨procedure,values,cutoff⟩
  else none

def report? (bits : Nat) (value : Value) : Option ConformalReport.Claim := do
  let f ← object? ["format","prediction","cutoff"] value
  literal? "scicert-conformal-report-claim/0.1" (← field? f "format")
  some ⟨← family? bits (← field? f "prediction"),← cutoff? bits (← field? f "cutoff")⟩
end SciCert.Statistics.ConformalSource
