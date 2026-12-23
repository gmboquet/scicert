import CommonSyntax

namespace SciCert.Scientific.Shared
open SciCert.Wire SciCert.Wire.Canonical SciCert.Scientific.Objects SciCert.Scientific.Roots

structure LegacyControl where
  index : Nat
  expected : TypedRef "certificate"
  paths : List (String × (Nat × List String))
  deriving DecidableEq

def pathValue (p : String × (Nat × List String)) : Json :=
  .array [.string p.1,.integer p.2.1,.array (p.2.2.map .string)]
def controlValue (c : LegacyControl) : Json := .object [("expected",refJson c.expected),
  ("index",.integer c.index),("inventory",.array (c.paths.map pathValue))]
def extractPath : Json → Option (String × (Nat × List String))
  | .array [.string digest,.integer (.ofNat index),steps] => do some (digest,(index,← decodeStrings steps))
  | _ => none
def extractControl : Json → Option LegacyControl
  | .object [("expected",expected),("index",.integer (.ofNat index)),("inventory",.array paths)] => do
      some ⟨index,← decodeTypedRef "certificate" expected,← paths.mapM extractPath⟩
  | _ => none
def decodeControl := Graph.checkedDecode extractControl controlValue (fun _ => True)
theorem decodeControl_source {input control} (accepted : decodeControl input=some control) : input=controlValue control :=
  (Graph.checkedDecode_sound accepted).1

structure LegacyArchive (context : Context) where
  legacy : LegacyContext
  selected : context.legacy=some legacy
  packet : Graph.Packet
  source : packet.objects=legacy.entries

def LegacyArchive.bytes {context} (archive : LegacyArchive context) : List UInt8 :=
  (String.mk (renderFast (Graph.packetValue archive.packet))).toUTF8.toList
def legacyLimits : Limits := {bytes:=1000000,depth:=64,nodes:=200000,stringChars:=8192}

/- Serialization is not trusted to change the nested legacy packet. The actual
   old root must decode back to the EXACT source packet, including its roots. -/
def LegacyArchive.importControl {context} (archive : LegacyArchive context) (control : LegacyControl) :
    Option (LegacyImport archive.legacy) := do
  let root ← Methods.certifyMethodRoot archive.bytes legacyLimits ⟨control.index,control.expected.raw⟩ ⟨control.paths⟩ 128 256 archive.legacy.approval
  if same : root.selected.source.view.packet=archive.packet then
    some ⟨archive.bytes,legacyLimits,⟨control.index,control.expected.raw⟩,⟨control.paths⟩,128,root,
      (congrArg Graph.Packet.objects same).trans archive.source⟩
  else none

structure ContextView (declarations : List NativeDeclaration) (packet : Option Graph.Packet) (approval : Option EnvironmentApproval) where
  context : Context
  declarations_source : context.declarations=declarations
  archive : Option (LegacyArchive context)
  archive_source : archive.map LegacyArchive.packet=packet
  entries_source : context.legacy.map LegacyContext.entries=packet.map Graph.Packet.objects
  approved : context.legacy.map LegacyContext.approval=approval

def makeContext (declarations : List NativeDeclaration) (unique : (declarations.map NativeDeclaration.reference).Nodup)
    (packet : Option Graph.Packet) (approval : Option EnvironmentApproval) : Option (ContextView declarations packet approval) :=
  match packet,approval with
  | none,none => some ⟨⟨none,declarations,unique⟩,rfl,none,rfl,rfl,rfl⟩
  | some packet,some approval =>
      if valid : Graph.UniqueEntries packet.objects then
        let legacy : LegacyContext := ⟨packet.objects,valid,approval⟩
        let context : Context := ⟨some legacy,declarations,unique⟩
        some ⟨context,rfl,some ⟨legacy,rfl,packet,rfl⟩,rfl,rfl,rfl⟩
      else none
  | _,_ => none

#print axioms decodeControl_source
#print axioms LegacyArchive.importControl
end SciCert.Scientific.Shared
