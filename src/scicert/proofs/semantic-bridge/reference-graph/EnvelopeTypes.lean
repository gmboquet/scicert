import CanonicalCompleteness

/- Typed representation envelopes only. Payload schemas, dependent scientific
   types, proof rules and empirical authority are NOT admitted by these types. -/
namespace SciCert.Wire.Graph
open Canonical

instance valueDecidableEq : DecidableEq Value := fun a b =>
  if h : valueEq a b = true then .isTrue ((valueEq_iff a b).mp h)
  else .isFalse (fun same => h ((valueEq_iff a b).mpr same))

structure Ref where
  digest : String
  kind : String
  version : String
  deriving Repr, DecidableEq

structure ObjectEnvelope where
  kind : String
  version : String
  payload : Value
  deriving Repr, DecidableEq

structure Entry where
  digest : String
  object : ObjectEnvelope
  deriving Repr, DecidableEq

structure Attachment where
  digest : String
  bytes : Nat
  mediaType : String
  deriving Repr, DecidableEq

structure Packet where
  objects : List Entry
  roots : List Ref
  attachments : List Attachment
  deriving Repr, DecidableEq

structure RootSelector where
  index : Nat
  expected : Ref
  deriving Repr, DecidableEq

def lowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
def digestSyntax (value : String) : Bool :=
  match value.toList with
  | 's'::'h'::'a'::'2'::'5'::'6'::':'::tail => tail.length == 64 && tail.all lowerHex
  | _ => false

def letter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
def identifierTail (c : Char) : Bool := letter c || ('0' ≤ c && c ≤ '9') ||
  c == '_' || c == '.' || c == ':' || c == '/' || c == '-'
def identifier (value : String) : Bool :=
  match value.toList with
  | [] => false
  | c::tail => letter c && decide (tail.length < 128) && tail.all identifierTail

def knownKinds : List String := ["environment","space","matrix","vector","model","physical-target",
  "experiment","statement","assumption","procedure","event","risk-atom","protocol","run","observation",
  "evidence","warrant","attestation","trust-snapshot","policy","case","certificate","coverage-report"]

def isObject : Value → Bool | .object _ => true | _ => false

def RefValid (r : Ref) : Prop := digestSyntax r.digest = true ∧ identifier r.kind = true ∧ r.version = "0.2"
def ObjectValid (o : ObjectEnvelope) : Prop := o.kind ∈ knownKinds ∧ o.version = "0.2" ∧ isObject o.payload = true
def EntryValid (e : Entry) : Prop := digestSyntax e.digest = true ∧ ObjectValid e.object

def AttachmentValid (a : Attachment) : Prop := digestSyntax a.digest = true ∧ a.bytes ≤ 9223372036854775807 ∧ identifier a.mediaType = true

def PacketValid (p : Packet) : Prop :=
  0 < p.objects.length ∧ p.objects.length ≤ 100000 ∧ 0 < p.roots.length ∧ p.roots.length ≤ 1024 ∧
  (∀ e ∈ p.objects, EntryValid e) ∧ (∀ r ∈ p.roots, RefValid r) ∧ (∀ a ∈ p.attachments, AttachmentValid a)

instance (r : Ref) : Decidable (RefValid r) := by unfold RefValid; infer_instance
instance (o : ObjectEnvelope) : Decidable (ObjectValid o) := by unfold ObjectValid; infer_instance
instance (e : Entry) : Decidable (EntryValid e) := by unfold EntryValid; infer_instance
instance (a : Attachment) : Decidable (AttachmentValid a) := by unfold AttachmentValid; infer_instance
instance (p : Packet) : Decidable (PacketValid p) := by unfold PacketValid; infer_instance

def refValue (r : Ref) : Value := .object [("digest",.string r.digest),("kind",.string r.kind),("schema_version",.string r.version)]
def objectValue (o : ObjectEnvelope) : Value := .object [("kind",.string o.kind),("payload",o.payload),("schema_version",.string o.version)]
def entryValue (e : Entry) : Value := .object [("digest",.string e.digest),("object",objectValue e.object)]
def attachmentValue (a : Attachment) : Value := .object [("bytes",.integer (Int.ofNat a.bytes)),("media_type",.string a.mediaType),("sha256",.string a.digest)]
def packetValue (p : Packet) : Value := .object [("attachments",.array (p.attachments.map attachmentValue)),
  ("format",.string "scicert-bundle/0.2"),("objects",.array (p.objects.map entryValue)),("roots",.array (p.roots.map refValue))]

def entryRef (entry : Entry) : Ref := ⟨entry.digest,entry.object.kind,entry.object.version⟩

def selectRoot (packet : Packet) (selector : RootSelector) : Option Ref :=
  match packet.roots[selector.index]? with
  | none => none
  | some actual => if actual = selector.expected then some actual else none

theorem selectRoot_iff {p : Packet} {s : RootSelector} {r : Ref} :
    selectRoot p s = some r ↔ p.roots[s.index]? = some r ∧ r = s.expected := by
  unfold selectRoot
  cases found : p.roots[s.index]? with
  | none => simp
  | some actual =>
    by_cases same : actual = s.expected
    · subst actual; simp [eq_comm]
    · simp only [same,if_false,reduceCtorEq,false_iff,Option.some.injEq,not_and]
      intro equal
      cases equal
      exact same

#print axioms valueDecidableEq
#print axioms selectRoot_iff
end SciCert.Wire.Graph
