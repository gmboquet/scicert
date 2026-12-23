import ModelMeanProgram
import Lean

namespace SciCert.ModelMeanHarness
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects
open SciCert.Scientific.ModelTargets SciCert.Scientific.ModelMeanSource

def unhex : List Char → List UInt8 → Option (List UInt8)
  | [],acc => some acc.reverse
  | a::b::tail,acc => do
      let a ← hex a;let b ← hex b
      unhex tail (UInt8.ofNat (a*16+b)::acc)
  | _,_ => none

def query (bytes requested : List UInt8) : Lean.Json := Id.run do
  let rejected := Lean.Json.mkObj [("accepted",.bool false)]
  let limits : Limits := {bytes:=1000000,depth:=112,nodes:=200000,stringChars:=8192}
  let .ok request := parseBytes requested limits | return rejected
  let some request := decodeModelMean (normalizeFast request) | return rejected
  let some root := certifyOriginalProgram bytes limits request | return rejected
  return .mkObj [("accepted",.bool true),("scope",.str "EXPERIMENTAL_MODEL_DEFINED_MEAN_CLOSED"),
    ("source",.str (String.mk (renderFast (programValue root.data)))),
    ("claim",.str (String.mk (renderFast (modelMeanValue request)))),
    ("assumptions",.arr #[]),("production_admitted",.bool false)]

def runLine (line : String) : Lean.Json := Id.run do
  let line := String.mk (line.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse
  match line.splitOn "\t" with
  | [packet,request] =>
      match unhex packet.toList [],unhex request.toList [] with
      | some packet,some request => return query packet request
      | _,_ => return .mkObj [("transport_error",.bool true)]
  | _ => return .mkObj [("transport_error",.bool true)]
end SciCert.ModelMeanHarness

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (SciCert.ModelMeanHarness.runLine line).compress
    output.flush
