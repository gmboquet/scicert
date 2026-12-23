import ScientificRequests
import ReferenceBinding

namespace SciCert.Scientific.Objects
open SciCert.Wire

/- Registry-owned codecs are code in the verifier. They are never packet fields,
   plugins, arbitrary predicates or source modules supplied by a producer. -/
structure Codec (α : Type) where
  encode : α → Json
  valid : α → Prop
  decode : Json → Option α
  sound : ∀ {input value}, decode input = some value → input = encode value ∧ valid value
  complete : ∀ value, valid value → decode (encode value) = some value

structure TypedRef (kind : String) where
  raw : Graph.Ref
  validSyntax : Graph.RefValid raw
  expectedKind : raw.kind = kind
  deriving DecidableEq

def refJson {kind} (r : TypedRef kind) : Json := Graph.refValue r.raw

def decodeTypedRef (kind : String) (input : Json) : Option (TypedRef kind) :=
  match h : Graph.decodeRef input with
  | none => none
  | some r => if same : r.kind = kind then some ⟨r,(Graph.decodeRef_sound h).2,same⟩ else none

theorem decodeTypedRef_sound {kind input} {r : TypedRef kind}
    (h : decodeTypedRef kind input = some r) : input = refJson r := by
  unfold decodeTypedRef at h
  split at h
  · contradiction
  · rename_i raw parsed
    split at h
    · cases h; exact (Graph.decodeRef_sound parsed).1
    · contradiction

theorem decodeTypedRef_complete {kind} (r : TypedRef kind) : decodeTypedRef kind (refJson r) = some r := by
  unfold decodeTypedRef refJson
  split
  · rename_i bad
    rw [Graph.decodeRef_complete r.raw r.validSyntax] at bad
    contradiction
  · rename_i raw parsed
    have same : r.raw = raw := by
      rw [Graph.decodeRef_complete r.raw r.validSyntax] at parsed
      exact Option.some.inj parsed
    subst raw
    simp only [dif_pos r.expectedKind]

structure Payload (kind : String) {α : Type} (codec : Codec α) (entry : Graph.Entry) where
  value : α
  expectedKind : entry.object.kind = kind
  expectedVersion : entry.object.version = "0.2"
  source : entry.object.payload = codec.encode value
  valid : codec.valid value

def decodePayload {α} (kind : String) (codec : Codec α) (entry : Graph.Entry) :
    Option (Payload kind codec entry) :=
  if hk : entry.object.kind = kind then
    if hv : entry.object.version = "0.2" then
      match h : codec.decode entry.object.payload with
      | none => none
      | some value => some ⟨value,hk,hv,(codec.sound h).1,(codec.sound h).2⟩
    else none
  else none

theorem decodePayload_complete {kind α} {codec : Codec α} {entry : Graph.Entry}
    (payload : Payload kind codec entry) : decodePayload kind codec entry = some payload := by
  have decoded : codec.decode entry.object.payload = some payload.value := by
    rw [payload.source]; exact codec.complete payload.value payload.valid
  unfold decodePayload
  rw [dif_pos payload.expectedKind,dif_pos payload.expectedVersion]
  split
  · rename_i bad; rw [decoded] at bad; contradiction
  · rename_i value parsed
    have same : payload.value = value := by rw [decoded] at parsed; exact Option.some.inj parsed
    subst value
    rfl

structure BoundObject (entries : List Graph.Entry) (kind : String) {α} (codec : Codec α)
    (reference : TypedRef kind) where
  entry : Graph.Entry
  member : entry ∈ entries
  identity : Graph.entryRef entry = reference.raw
  payload : Payload kind codec entry

def resolveObject {α} (entries : List Graph.Entry) (kind : String) (codec : Codec α)
    (reference : TypedRef kind) : Option (BoundObject entries kind codec reference) :=
  match h : Graph.resolve entries reference.raw with
  | none => none
  | some entry => do
    let payload ← decodePayload kind codec entry
    some ⟨entry,(Graph.resolve_sound h).1,(Graph.resolve_sound h).2,payload⟩

theorem resolveObject_complete {entries kind α} {codec : Codec α} {reference : TypedRef kind}
    (unique : Graph.UniqueEntries entries) (object : BoundObject entries kind codec reference) :
    resolveObject entries kind codec reference = some object := by
  have resolved := Graph.resolve_complete unique object.member object.identity
  unfold resolveObject
  split
  · rename_i bad; rw [resolved] at bad; contradiction
  · rename_i entry parsed
    have same : object.entry = entry := by rw [resolved] at parsed; exact Option.some.inj parsed
    subst entry
    rw [decodePayload_complete object.payload]
    rfl

theorem boundObject_exact_source {entries kind α} {codec : Codec α} {reference : TypedRef kind}
    (result : BoundObject entries kind codec reference) :
    result.entry ∈ entries ∧ Graph.entryRef result.entry = reference.raw ∧
    result.entry.object.payload = codec.encode result.payload.value ∧ codec.valid result.payload.value :=
  ⟨result.member,result.identity,result.payload.source,result.payload.valid⟩

/- Object decoding never confirms cryptographic hash truth. These are exactly
   the requests for the stored original entry; confirmation remains external. -/
def boundHashRequest {entries kind α} {codec : Codec α} {reference : TypedRef kind}
    (result : BoundObject entries kind codec reference) : Graph.HashRequest := Graph.hashRequest result.entry

theorem boundHashRequest_source {entries kind α} {codec : Codec α} {reference : TypedRef kind}
    (result : BoundObject entries kind codec reference) :
    (boundHashRequest result).declaredDigest = reference.raw.digest ∧
    (boundHashRequest result).preimage = Canonical.hashPreimage
      (Canonical.candidate (Graph.objectValue result.entry.object)) := by
  constructor
  · exact congrArg Graph.Ref.digest result.identity
  · simp only [boundHashRequest,Graph.hashRequest,Graph.objectCandidateFast_eq]

theorem boundObject_entry_unique {entries kind α β} {a : Codec α} {b : Codec β}
    {ra rb : TypedRef kind} (unique : Graph.UniqueEntries entries)
    (first : BoundObject entries kind a ra) (second : BoundObject entries kind b rb)
    (same : ra.raw = rb.raw) : first.entry = second.entry := by
  have found := Graph.resolve_complete unique first.member first.identity
  have other := Graph.resolve_complete unique second.member second.identity
  rw [same,other] at found
  exact (Option.some.inj found).symm

theorem boundObject_value_unique {entries kind α} {codec : Codec α} {ra rb : TypedRef kind}
    (unique : Graph.UniqueEntries entries) (first : BoundObject entries kind codec ra)
    (second : BoundObject entries kind codec rb) (same : ra.raw = rb.raw) :
    first.payload.value = second.payload.value := by
  have entry := boundObject_entry_unique unique first second same
  have firstDecoded := codec.complete first.payload.value first.payload.valid
  have secondDecoded := codec.complete second.payload.value second.payload.valid
  have sameEncoded : codec.encode first.payload.value = codec.encode second.payload.value :=
    first.payload.source.symm.trans ((congrArg (fun e : Graph.Entry => e.object.payload) entry).trans second.payload.source)
  rw [sameEncoded,secondDecoded] at firstDecoded
  exact (Option.some.inj firstDecoded).symm

#print axioms decodeTypedRef_sound
#print axioms decodeTypedRef_complete
#print axioms decodePayload_complete
#print axioms resolveObject_complete
#print axioms boundObject_exact_source
#print axioms boundHashRequest_source
#print axioms boundObject_entry_unique
#print axioms boundObject_value_unique
end SciCert.Scientific.Objects
