import ModelGraphProgram
import Lean

namespace SciCert.ModelGraphHarness
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects
open SciCert.Scientific.Roots SciCert.Scientific SciCert.Scientific.ModelGraph Lean

def unhex : List Char → List UInt8 → Option (List UInt8)
  | [],acc => some acc.reverse
  | a::b::tail,acc => do
    let a ← hex a;let b ← hex b
    unhex tail (UInt8.ofNat (a*16+b)::acc)
  | _,_ => none

def refJson (reference : Graph.Ref) : Lean.Json := .mkObj [
  ("digest",.str reference.digest),("kind",.str reference.kind),("schema_version",.str reference.version)]
def assumptionJson : StatisticalProgram.AssumptionId → Lean.Json
  | .base (.legacy reference) => .mkObj [("namespace",.str "base/legacy"),("reference",refJson reference.raw)]
  | .base (.native reference) => .mkObj [("namespace",.str "base/native"),("reference",refJson reference.raw)]
  | .native reference => .mkObj [("namespace",.str "native"),("reference",refJson reference.raw)]
def requestJson (request : Graph.HashRequest) : Lean.Json := .mkObj [
  ("declared",.str request.declaredDigest),("preimage",.str (String.mk (request.preimage.map (fun byte => Char.ofNat byte.toNat))))]

def approval (input : SciCert.Wire.Value) : Option (Option EnvironmentApproval) := do
  if input=.null then some none else
    let approved ← decodeEnvironment input
    if valid : EnvironmentValid approved then
      if supported : SupportedEnvironment approved then some (some ⟨approved,valid,supported⟩) else none
    else none

def query (bytes requested approved : List UInt8) : Lean.Json := Id.run do
  let rejected := Lean.Json.mkObj [("accepted",.bool false)]
  let limits : Limits := {bytes:=1000000,depth:=112,nodes:=200000,stringChars:=8192}
  let .ok request := parseBytes requested limits | return rejected
  let some request := ModelGraph.decodeRequest 256 (normalizeFast request) | return rejected
  let .ok approved := parseBytes approved limits | return rejected
  let some approved := approval (normalizeFast approved) | return rejected
  let some root := ModelGraph.certifyOriginalProgram bytes limits 256 request approved | return rejected
  return .mkObj [("accepted",.bool true),("scope",.str "EXPERIMENTAL_MODEL_GRAPH_CONDITIONAL_HASH_PENDING"),
    ("selected",refJson root.certificate.selected.reference.raw),("claim",.str (String.mk (renderFast (formulaValue request.claim)))),
    ("assumptions",.arr (root.certificate.selected.assumptions.map assumptionJson).toArray),
    ("checked_nodes",toJson root.certificate.checked.length),
    ("base_nodes",toJson ((root.data.base.map (fun base => base.program.nodes.length)).getD 0)),
    ("base_objects",toJson ((root.data.base.map (fun base => (StatisticalProgram.programEntries base.program).length)).getD 0)),
    ("requests",.arr ((Graph.hashRequests (programEntries root.data)).map requestJson).toArray),
    ("production_admitted",.bool false)]

def runLine (line : String) : Lean.Json := Id.run do
  let line := String.mk (line.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse
  match line.splitOn "\t" with
  | [packet,request,approved] =>
    match unhex packet.toList [],unhex request.toList [],unhex approved.toList [] with
    | some packet,some request,some approved => return query packet request approved
    | _,_,_ => return .mkObj [("transport_error",.bool true)]
  | _ => return .mkObj [("transport_error",.bool true)]
end SciCert.ModelGraphHarness

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (SciCert.ModelGraphHarness.runLine line).compress
    output.flush
