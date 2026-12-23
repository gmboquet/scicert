import OutputProfile
import Lean

namespace SciCert.OutputHarness
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.IntervalFEM SciCert.Scientific.IntervalOutput Lean

def rationalJson (q : Rat) : Lean.Json := .str (toString q.num++"/"++toString q.den)

def unhex : List Char → List UInt8 → Option (List UInt8)
  | [],acc => some acc.reverse
  | a::b::tail,acc => do
    let a ← hex a;let b ← hex b
    unhex tail (UInt8.ofNat (a*16+b)::acc)
  | _,_ => none

def query (bytes requested : List UInt8) : Lean.Json := Id.run do
  let rejected := Lean.Json.mkObj [("accepted",.bool false)]
  let limits : Limits := {bytes:=1000000,depth:=32,nodes:=200000,stringChars:=256}
  let .ok goal := parseBytes requested limits | return rejected
  let some root := SciCert.Scientific.IntervalOutput.certifyOriginal bytes limits (normalizeFast goal) | return rejected
  let c := root.certificate
  return .mkObj [("accepted",.bool true),("scope",.str "EXPERIMENTAL_REQUEST_BOUND_INTERVAL_OUTPUT_CERTIFICATE"),
    ("cells",toJson root.source.primal.cells),("goal",.str (String.mk (renderFast (SciCert.Scientific.IntervalOutput.goalValue root.source)))),
    ("candidate_output",rationalJson (SciCert.Scientific.IntervalEnergy.rationalOutput c.sized.weights c.primal.candidate.values)),
    ("dual_energy_squared",rationalJson (weakForm c.primal.material c.dual.values c.dual.values)),
    ("primal_energy_upper",rationalJson root.source.primal.energyUpper.value),
    ("dual_upper",rationalJson root.source.dualUpper.value),("evaluation_upper",rationalJson root.source.evaluationUpper.value),
    ("reported",rationalJson root.source.reported.value),("output_upper",rationalJson root.source.outputUpper.value),
    ("existence_verified",.bool true),("functional_verified",.bool true),("production_admitted",.bool false)]

def runLine (line : String) : Lean.Json := Id.run do
  let line := String.mk (line.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse
  match line.splitOn "\t" with
  | [packet,goal] =>
    match unhex packet.toList [],unhex goal.toList [] with
    | some packet,some goal => return query packet goal
    | _,_ => return .mkObj [("transport_error",.bool true)]
  | _ => return .mkObj [("transport_error",.bool true)]
end SciCert.OutputHarness

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (SciCert.OutputHarness.runLine line).compress
    output.flush
