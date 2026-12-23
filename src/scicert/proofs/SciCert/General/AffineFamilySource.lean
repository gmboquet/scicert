import SciCert.General.SolverSource
import SciCert.Statistics.AffineMean
import SciCert.Scientific.MeasureSource
import SciCert.Statistics.UnitMean

namespace SciCert.General.AffineFamilySource
open SciCert.Wire SciCert.Wire.Fields AffineFamily

abbrev dimension? := SciCert.Scientific.MeasureSource.dimension?

def interval? (bits : Nat) (value : Value) : Option Interval := do
  let f ← object? ["lower","upper"] value
  let lower ← rational? bits (← field? f "lower")
  let upper ← rational? bits (← field? f "upper")
  if lower ≤ upper then some ⟨lower,upper⟩ else none

def model? (bits : Nat) (typed : Bool) (value : Value) : Option Model := do
  let f ← object? (["operator","rhs_coefficients","parameter_box","qoi"] ++
    [if typed then "output_type" else "output_dimension"]) value
  let operator ← SolverSource.decodeCSR bits (← field? f "operator")
  let rhs ← array? (array? (rational? bits)) (← field? f "rhs_coefficients")
  let box ← array? (interval? bits) (← field? f "parameter_box")
  let qoi ← SolverSource.decodeQoi bits (← field? f "qoi")
  let qoi ← qoi
  let outputType ← if typed then
      SciCert.Scientific.MeasureSource.type? (← field? f "output_type")
    else some (.difference (← dimension? (← field? f "output_dimension")))
  let model : Model := ⟨operator,rhs,box,qoi,outputType⟩
  if model.Valid ∧ rhs.length ≤ 16 then some model else none

def claim? (bits : Nat) (value : Value) : Option Claim := do
  let f ← object? ["format","model","candidate_coefficients","coordinate_radius"] value
  let typed ← match ← field? f "format" with
    | .string "scicert-affine-family-claim/0.1" => some false
    | .string "scicert-affine-family-claim/0.2" => some true
    | _ => none
  let model ← model? bits typed (← field? f "model")
  let candidates ← array? (array? (rational? bits)) (← field? f "candidate_coefficients")
  let radius ← rational? bits (← field? f "coordinate_radius")
  let claim : Claim := ⟨model,candidates,radius⟩
  if claim.Valid then some claim else none

def meanClaim? (bits : Nat) (value : Value) : Option SciCert.Statistics.AffineMean.Claim := do
  let f ← object? ["format","family","statistics"] value
  literal? "scicert-affine-mean-claim/0.1" (← field? f "format")
  some ⟨← claim? bits (← field? f "family"),
    ← SciCert.Statistics.BoundedIIDSource.decodeClaim (← field? f "statistics")⟩

def unitMeanClaim? (bits : Nat) (value : Value) : Option SciCert.Statistics.UnitMean.Claim := do
  let f ← object? ["format","base","unit","radius","risk"] value
  literal? "scicert-unit-mean-claim/0.1" (← field? f "format")
  some ⟨← meanClaim? bits (← field? f "base"),
    ← SciCert.Scientific.MeasureSource.unit? bits (← field? f "unit"),
    ← rational? bits (← field? f "radius"),← rational? bits (← field? f "risk")⟩
end SciCert.General.AffineFamilySource
