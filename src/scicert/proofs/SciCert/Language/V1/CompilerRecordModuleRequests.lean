import SciCert.Language.V1.CompilerRecordModules

/-! Original request addresses and original-file observations for the selected
    concrete-record module model. Nominal value tags remain canonical. -/
namespace SciCert.Language.V1.CompilerRecordModuleRequests
open CompilerNative CompilerRecordLinking
abbrev Bytes := List UInt8
abbrev Json := SciCert.Wire.Value
abbrev Env := CompilerRecords.Env

def resolvePath (files : List File) (exports : List Export) : Nat → Id → Bytes → Option Bytes
  | 0,_,_ => none
  | fuel+1,owner,address => do
    if let some entry := selected exports owner address then
      if entry.kind == .input then return entry.linked else none
    else
      let file ← files.find? (fun f => f.id == owner)
      let edge ← file.edges.find? (fun e => (e.scope ++ [46]).isPrefixOf address)
      -- No selective edge can import a request input, even via another
      -- namespace that fully imports the same target.
      guard ((file.selections.lookup edge.scope).isNone)
      resolvePath files exports fuel edge.target (address.drop (edge.scope.length+1))

def resolveAddress (root : Id) (files : List File) (exports : List Export) (address : Bytes) : Option Bytes :=
  match exports.find? (fun e => e.kind == .input && e.linked == address) with
  | some e => some e.linked
  | none => resolvePath files exports (files.length+1) root address

def decodeRequestJson (root : Id) (p : CompilerRecordModules.Plan) (lim : Limits) (json : Json) : Option Env := do
  let .object fields := json | none
  guard ((fields.map Prod.fst).Nodup)
  let adopted ← fields.mapM (fun (name,value) => do
    let target ← resolveAddress root p.files p.exports (CompilerRecordInputs.asciiBytes name)
    return (CompilerRecordInputs.text target,value))
  guard ((adopted.map Prod.fst).Nodup)
  let inputs ← CompilerRecordModules.requestInputs p
  CompilerRecordInputs.decodeRequestJson p.schemas lim inputs (.object adopted)

def decodeRequestBytes (root : Id) (p : CompilerRecordModules.Plan) (lim : Limits) (bytes : Bytes) : Option Env :=
  SciCert.Wire.Fields.decodeBytes (decodeRequestJson root p lim) bytes CompilerRecordInputs.jsonLimits

theorem original_request_document_sound (root : Id) (p : CompilerRecordModules.Plan) (lim : Limits)
    (bytes : Bytes) (request : Env) (accepted : decodeRequestBytes root p lim bytes = some request) :
    ∃ value, SciCert.Wire.Grammar.ByteDocument bytes value ∧
      SciCert.Wire.Grammar.Admissible CompilerRecordInputs.jsonLimits bytes value ∧
      decodeRequestJson root p lim value = some request := by
  exact SciCert.Wire.Fields.decodeBytes_sound accepted

def originalSpan (files : List File) (span : Span) : Option (Bytes × Span) := do
  guard (span.start ≤ span.stop)
  let (file,index) ← files.zipIdx.find? (fun (file,index) =>
    index*CompilerModules.stride ≤ span.start && span.stop ≤ index*CompilerModules.stride+(file.bytes.getD []).length)
  return (file.id.hash,⟨span.start-index*CompilerModules.stride,span.stop-index*CompilerModules.stride⟩)

def originalEvent (files : List File) (event : Event) : Option CompilerModules.WireEvent := do
  let (source,span) ← originalSpan files (CompilerModules.eventSpan event)
  return ⟨source,CompilerModules.atSpan span event⟩

def originalTrace (files : List File) (events : List Event) := events.mapM (originalEvent files)
def originalFailure (files : List File) : Option Span → Option (Option (Bytes × Span))
  | none => some none
  | some span => (originalSpan files span).map some

#print axioms original_request_document_sound
end SciCert.Language.V1.CompilerRecordModuleRequests
