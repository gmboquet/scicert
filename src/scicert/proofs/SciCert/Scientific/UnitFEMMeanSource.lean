import SciCert.Scientific.UnitFEMMean
import SciCert.Scientific.UnitScaleSource
import SciCert.Scientific.TypedFEMSource

namespace SciCert.Scientific.UnitFEMMeanSource
open SciCert.Wire SciCert.Wire.Fields

def bounds? (bits : Nat) (value : Value) : Option UnitFEMMean.Bounds := do
  let f ← object? ["lower","upper"] value
  some ⟨← rational? (min bits 256) (← field? f "lower"),← rational? (min bits 256) (← field? f "upper")⟩

def claim? (bits d : Nat) (value : Value) : Option UnitFEMMean.Claim := do
  let f ← object? ["format","base","units","energy_scale","output_scale","energy_radius","output_radius","total_radius"] value
  literal? "scicert-fem-unit-mean-claim/0.1" (← field? f "format")
  some ⟨← TypedFEMSource.mean? bits d (← field? f "base"),
    ← TypedFEMSource.exponents? bits (← field? f "units"),
    ← bounds? bits (← field? f "energy_scale"),← bounds? bits (← field? f "output_scale"),
    ← rational? bits (← field? f "energy_radius"),← rational? bits (← field? f "output_radius"),
    ← rational? bits (← field? f "total_radius")⟩

def dimension? (value : Value) : Option Nat := do
  let f ← object? ["format","base","units","energy_scale","output_scale","energy_radius","output_radius","total_radius"] value
  TypedFEMSource.meanDimension? (← field? f "base")

end SciCert.Scientific.UnitFEMMeanSource
