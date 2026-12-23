import SciCert.Statistics.FEMMean
import SciCert.FEM.SourceIntegralWire

namespace SciCert.Statistics.FEMMeanSource
open SciCert.Wire SciCert.Wire.Fields

def dimension? (value : Value) : Option Nat := do
  let f ← object? ["format","output","statistics"] value
  let o ← object? ["format","family","density","output_radius"] (← field? f "output")
  let family ← object? ["format","model","candidate_coefficients","energy_radius"] (← field? o "family")
  let model ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? family "model")
  natural? 3 (← field? model "dimension")

def claim? (bits d : Nat) (value : Value) : Option FEMMean.Claim := do
  let f ← object? ["format","output","statistics"] value
  literal? "scicert-fem-mean-claim/0.1" (← field? f "format")
  some ⟨← SciCert.FEM.Source.Integral.Wire.claim? bits d (← field? f "output"),
    ← BoundedIIDSource.decodeClaim (← field? f "statistics")⟩

def boxDimension? (value : Value) : Option Nat := do
  let f ← object? ["format","base","law"] value
  dimension? (← field? f "base")

def boxClaim? (bits d : Nat) (value : Value) : Option FEMMean.BoxClaim := do
  let f ← object? ["format","base","law"] value
  literal? "scicert-fem-box-mean-claim/0.1" (← field? f "format")
  let law ← object? ["kind"] (← field? f "law")
  literal? "continuous-uniform-box/v1" (← field? law "kind")
  some ⟨← claim? bits d (← field? f "base")⟩
end SciCert.Statistics.FEMMeanSource
