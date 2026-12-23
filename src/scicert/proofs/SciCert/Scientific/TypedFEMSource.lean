import SciCert.Scientific.TypedFEM
import SciCert.Statistics.FEMMeanSource
import SciCert.Scientific.DimensionSource

namespace SciCert.Scientific.TypedFEMSource
open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific.TypedFEM

abbrev exponents? := DimensionSource.exponents?

def declaration? (bits : Nat) (value : Value) : Option Declaration := do
  let f ← object? ["format","coordinate_system","frame","signature"] value
  literal? "scicert-fem-reference-context/0.1" (← field? f "format")
  literal? "normalized-cartesian/v1" (← field? f "coordinate_system")
  let frame ← match ← field? f "frame" with | .string text => some text | _ => none
  if frame.toList.take 7 == ['s','h','a','2','5','6',':'] && frame.toList.length == 71 &&
      (frame.toList.drop 7).all (fun c => ('0'≤c && c≤'9') || ('a'≤c && c≤'f')) then
    let s ← object? ["spatial_dimension","length","state","diffusion","density"] (← field? f "signature")
    let dimension ← natural? 3 (← field? s "spatial_dimension")
    if dimension=2 ∨ dimension=3 then
      some ⟨⟨dimension,← exponents? bits (← field? s "length"),← exponents? bits (← field? s "state"),
        ← exponents? bits (← field? s "diffusion"),← exponents? bits (← field? s "density")⟩,frame⟩
    else none
  else none

def type? (bits : Nat) (kind : String) (value : Value) : Option Dimensions.Exponents := do
  let f ← object? ["kind","dimension"] value
  literal? kind (← field? f "kind")
  exponents? bits (← field? f "dimension")

def integral? (bits d : Nat) (value : Value) : Option IntegralClaim := do
  let f ← object? ["format","base","context","energy_type","output_type"] value
  literal? "scicert-fem-typed-integral-claim/0.1" (← field? f "format")
  some ⟨← SciCert.FEM.Source.Integral.Wire.claim? bits d (← field? f "base"),
    ← declaration? bits (← field? f "context"),← type? bits "magnitude" (← field? f "energy_type"),
    ← type? bits "difference" (← field? f "output_type")⟩

def mean? (bits d : Nat) (value : Value) : Option MeanClaim := do
  let f ← object? ["format","procedure","context","energy_type","output_type"] value
  literal? "scicert-fem-typed-mean-claim/0.1" (← field? f "format")
  some ⟨← SciCert.Statistics.FEMMeanSource.boxClaim? bits d (← field? f "procedure"),
    ← declaration? bits (← field? f "context"),← type? bits "magnitude" (← field? f "energy_type"),
    ← type? bits "difference" (← field? f "output_type")⟩

def dimension? (value : Value) : Option Nat := do
  let f ← object? ["format","base","context","energy_type","output_type"] value
  let b ← field? f "base"
  let fields ← object? ["format","family","density","output_radius"] b
  let family ← object? ["format","model","candidate_coefficients","energy_radius"] (← field? fields "family")
  let model ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? family "model")
  natural? 3 (← field? model "dimension")

def meanDimension? (value : Value) : Option Nat := do
  let f ← object? ["format","procedure","context","energy_type","output_type"] value
  SciCert.Statistics.FEMMeanSource.boxDimension? (← field? f "procedure")

end SciCert.Scientific.TypedFEMSource
