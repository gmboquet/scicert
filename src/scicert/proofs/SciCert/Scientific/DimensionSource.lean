import SciCert.Scientific.Dimensions
import SciCert.Wire.Fields

namespace SciCert.Scientific.DimensionSource
open SciCert.Wire SciCert.Wire.Fields

/-- One common rational-dimension decoder, shared by fields and unit scales. -/
def exponents? (bits : Nat) (value : Value) : Option Dimensions.Exponents := do
  let entries ← array? (rational? (min bits 256)) value
  if entries.length=7 then some (fun i => entries.getD i.val 0) else none

end SciCert.Scientific.DimensionSource
