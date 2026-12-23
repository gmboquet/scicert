import SciCert.Statistics.UniformBox
import SciCert.General.AffineFamilySource

namespace SciCert.Statistics.UniformBoxSource
open SciCert.Wire SciCert.Wire.Fields

def claim? (bits : Nat) (value : Value) : Option UniformBox.Claim := do
  let f ← object? ["format","base","law"] value
  literal? "scicert-uniform-box-mean-claim/0.1" (← field? f "format")
  let law ← object? ["kind"] (← field? f "law")
  literal? "continuous-uniform-box/v1" (← field? law "kind")
  some ⟨← SciCert.General.AffineFamilySource.meanClaim? bits (← field? f "base")⟩
end SciCert.Statistics.UniformBoxSource
