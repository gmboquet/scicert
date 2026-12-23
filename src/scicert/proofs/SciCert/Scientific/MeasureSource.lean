import SciCert.Scientific.Measures
import SciCert.Scientific.MeasureCalculation
import SciCert.Wire.Fields

namespace SciCert.Scientific.MeasureSource
open SciCert.Wire SciCert.Wire.Fields Measures

def dimension? (value : SciCert.Wire.Value) : Option SciCert.Dimension := do
  let exponents ← array? (fun value => match value with
    | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
    | _ => none) value
  if exponents.length = 7 then
    some ⟨exponents[0]?.getD 0,exponents[1]?.getD 0,exponents[2]?.getD 0,
      exponents[3]?.getD 0,exponents[4]?.getD 0,exponents[5]?.getD 0,exponents[6]?.getD 0⟩
  else none

def type? (value : SciCert.Wire.Value) : Option Ty := do
  match value with
  | .object fields =>
    match ← field? fields "kind" with
    | .string "difference" =>
      let f ← object? ["kind","dimension"] value
      some (.difference (← dimension? (← field? f "dimension")))
    | .string "point" =>
      let f ← object? ["kind","dimension","origin"] value
      let dim ← dimension? (← field? f "dimension")
      match ← field? f "origin" with
      | .string origin => if digestSyntax origin then some (.point dim origin) else none
      | _ => none
    | _ => none
  | _ => none

def unit? (bits : Nat) (value : SciCert.Wire.Value) : Option Measures.Unit := do
  let f ← object? ["type","scale","offset"] value
  let type ← type? (← field? f "type")
  let scale ← rational? bits (← field? f "scale")
  let offset ← rational? bits (← field? f "offset")
  let unit : Measures.Unit := ⟨type,scale,offset⟩
  if unit.Valid then some unit else none

def datum? (bits : Nat) (value : SciCert.Wire.Value) : Option MeasureCalculation.Datum := do
  let f ← object? ["unit","value"] value
  some ⟨← unit? bits (← field? f "unit"),← rational? bits (← field? f "value")⟩

def calculation? (bits : Nat) (value : SciCert.Wire.Value) : Option MeasureCalculation.Claim := do
  let f ← object? ["format","operation","left","right","result"] value
  literal? "scicert-measure-calculation/0.1" (← field? f "format")
  let op ← match ← field? f "operation" with
    | .string "add" => some Operator.add
    | .string "sub" => some Operator.sub
    | .string "mul" => some Operator.mul
    | .string "div" => some Operator.div
    | .string "convert" => some Operator.convert
    | _ => none
  let left ← datum? bits (← field? f "left")
  let right ← match ← field? f "right" with
    | .null => some none
    | value => some (some (← datum? bits value))
  let result ← datum? bits (← field? f "result")
  some ⟨op,left,right,result⟩
end SciCert.Scientific.MeasureSource
