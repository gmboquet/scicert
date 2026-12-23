import MethodConstruction
import Lean

namespace SciCert.MethodHarness
open SciCert.Wire SciCert.Wire.Canonical SciCert.Wire.Graph
open SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots SciCert.Scientific.Methods Lean

def unhexLoop : List Char → List UInt8 → Option (List UInt8)
  | [],acc => some acc.reverse
  | a::b::rest,acc => do
    let a ← hex a
    let b ← hex b
    unhexLoop rest (UInt8.ofNat (a*16+b)::acc)
  | _,_ => none

def stringList : SciCert.Wire.Value → Option (List String)
  | .array values => values.mapM (fun v => match v with | .string s => some s | _ => none)
  | _ => none
def inventoryPath : SciCert.Wire.Value → Option (String × (Nat × List String))
  | .array [.string digest,.integer (.ofNat index),steps] => do
    some (digest,(index,← stringList steps))
  | _ => none
def controlValue : SciCert.Wire.Value → Option (RootSelector × InventoryWitness)
  | .array [.integer (.ofNat index),expected,.array inventory] => do
    let expected ← Graph.decodeRef expected
    let inventory ← inventory.mapM inventoryPath
    some (⟨index,expected⟩,⟨inventory⟩)
  | _ => none

def referenceJson (r : Ref) : Lean.Json := .mkObj [("digest",.str r.digest),("kind",.str r.kind),("schema_version",.str r.version)]
def referencesJson {kind} (refs : List (TypedRef kind)) : Lean.Json := .arr (refs.map (fun r => referenceJson r.raw)).toArray

def selectedJson {bytes limits selector inventory depth}
    (selected : SelectedCertificateSyntax bytes limits selector inventory depth)
    (approval : EnvironmentApproval) (view : CertificateView selected.source.view.packet.objects approval selected.reference)
    (scope : String) (extra : List (String × Lean.Json)) : Lean.Json :=
  .mkObj ([("accepted",.bool true),("scope",.str scope),("selected",referenceJson selected.reference.raw),
    ("index",toJson selector.index),("rule",.str view.header.payload.value.rule),
    ("statement",.str (String.mk (renderFast (statementValue selected.conclusion.source.data)))),
    ("premises",referencesJson view.header.payload.value.premises),("active",referencesJson view.active),
    ("requests",.arr (selected.source.view.requests.map (fun request => .mkObj [
      ("declared",.str request.declaredDigest),("preimage",.str (String.mk (request.preimage.map fun b => Char.ofNat b.toNat)))])).toArray)]++extra)

def query (bytes : List UInt8) (limits : Limits) (selector : RootSelector) (inventory : InventoryWitness)
    (depth fuel : Nat) (approvalInput : SciCert.Wire.Value) (mode : String) : Lean.Json := Id.run do
  let rejected := Lean.Json.mkObj [("accepted",.bool false)]
  let some approved := decodeEnvironment approvalInput | return rejected
  if valid : EnvironmentValid approved then
   if supported : SupportedEnvironment approved then
    let approval : EnvironmentApproval := ⟨approved,valid,supported⟩
    let some selected := readSelectedCertificate bytes limits selector inventory depth fuel | return rejected
    let some view := readCertificate fuel selected.source.view.packet.objects approval selected.reference | return rejected
    if mode = "view" then
      return selectedJson selected approval view "EXPERIMENTAL_CERTIFICATE_VIEW_ONLY_HASH_PENDING" []
    else if mode = "proof" then
      let some root := certifyMethodRoot bytes limits selector inventory depth fuel approval | return rejected
      return selectedJson selected approval view "EXPERIMENTAL_METHOD_ROOT_CONDITIONAL_HASH_PENDING"
        [("assumptions",referencesJson root.assumptions),("validated_certificates",toJson (rootCertificateRefs root.selected.source.view.order).length)]
    else return rejected
   else return rejected
  else return rejected

def runLine (line : String) : Lean.Json := Id.run do
  let line := String.mk (line.toList.reverse.dropWhile (fun c => c == '\n' || c == '\r')).reverse
  let error := Lean.Json.mkObj [("transport_error",.bool true)]
  match line.splitOn "\t" with
  | [bytes,depth,nodes,chars,graphDepth,fuel,packet,control,approval,mode] =>
    match bytes.toNat?,depth.toNat?,nodes.toNat?,chars.toNat?,graphDepth.toNat?,fuel.toNat?,unhexLoop packet.toList [],unhexLoop control.toList [],unhexLoop approval.toList [] with
    | some bytes,some depth,some nodes,some stringChars,some graphDepth,some fuel,some packet,some control,some approval =>
      match parseBytes control,parseBytes approval with
      | .ok control,.ok approval =>
        match controlValue (normalizeFast control) with
        | some (selector,inventory) => return query packet {bytes,depth,nodes,stringChars} selector inventory graphDepth fuel (normalizeFast approval) mode
        | none => return error
      | _,_ => return error
    | _,_,_,_,_,_,_,_,_ => return error
  | _ => return error
end SciCert.MethodHarness

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    output.putStrLn (SciCert.MethodHarness.runLine line).compress
    output.flush
