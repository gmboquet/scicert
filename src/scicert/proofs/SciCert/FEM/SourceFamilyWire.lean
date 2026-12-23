import SciCert.FEM.SourceFamily
import SciCert.Wire.Fields

namespace SciCert.FEM.Source.Family.Wire
open SciCert.Wire SciCert.Wire.Fields

def interval? (bits : Nat) (value : Value) : Option Interval := do
  let f ← object? ["lower","upper"] value
  some ⟨← rational? bits (← field? f "lower"),← rational? bits (← field? f "upper")⟩

def claim? (bits d : Nat) (value : Value) : Option Claim := do
  if d≠1 ∧ d≠2 then none else do
    let f ← object? ["format","model","candidate_coefficients","energy_radius"] value
    literal? "scicert-fem-family-claim/0.1" (← field? f "format")
    let m ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? f "model")
    let dimension ← natural? 3 (← field? m "dimension")
    if dimension≠d+1 then none else do
      literal? "normalized-cartesian/v1" (← field? m "coordinate_system")
      let points ← array? (array? (rational? bits)) (← field? m "points")
      let cells ← array? (array? (natural? 100000)) (← field? m "cells")
      let diffusion ← rational? bits (← field? m "diffusion")
      let n ← natural? 15 (← field? m "parameter_count")
      let loads ← array? (array? (rational? bits)) (← field? m "load_coefficients")
      let box ← array? (interval? bits) (← field? m "parameter_box")
      let candidates ← array? (array? (rational? bits)) (← field? f "candidate_coefficients")
      let radius ← rational? bits (← field? f "energy_radius")
      if loads.length=n+1 ∧ box.length=n ∧ candidates.length=n+1 then
        some ⟨⟨points,cells,diffusion,n,loads,box⟩,⟨candidates⟩,radius⟩
      else none
end SciCert.FEM.Source.Family.Wire
