import SciCert.Scientific.UnitScale
import SciCert.Scientific.DimensionSource

namespace SciCert.Scientific.UnitScaleSource
open SciCert.Wire SciCert.Wire.Fields

def integerPower? : Value → Option Int
  | .integer n => if -4096≤n ∧ n≤4096 then some n else none
  | _ => none

def witness? (value : Value) : Option UnitScale.Witness := do
  let f ← object? ["degree","powers"] value
  let degree ← natural? 4096 (← field? f "degree")
  let powers ← array? integerPower? (← field? f "powers")
  if powers.length=7 then some ⟨degree,fun i => powers.getD i.val 0⟩ else none

def claim? (bits : Nat) (value : Value) : Option UnitScale.Claim := do
  let f ← object? ["format","bases","dimension","lower","upper"] value
  literal? "scicert-unit-scale-claim/0.1" (← field? f "format")
  some ⟨← DimensionSource.exponents? bits (← field? f "bases"),
    ← DimensionSource.exponents? bits (← field? f "dimension"),
    ← rational? (min bits 256) (← field? f "lower"),← rational? (min bits 256) (← field? f "upper")⟩

end SciCert.Scientific.UnitScaleSource
