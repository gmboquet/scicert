import ReferenceNodes
namespace SciCert.Wire.Graph
open Canonical Grammar

theorem refValue_injective {a b : Ref} (h : refValue a=refValue b) : a=b := by
  cases a; cases b
  simp [refValue] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

def UniqueEntries (entries : List Entry) : Prop := (entries.map Entry.digest).Nodup
instance (entries : List Entry) : Decidable (UniqueEntries entries) := by unfold UniqueEntries; infer_instance

def findEntry : List Entry → String → Option Entry
  | [], _ => none
  | entry::tail, digest => if entry.digest=digest then some entry else findEntry tail digest

theorem findEntry_sound {entries : List Entry} {digest : String} {entry : Entry}
    (h : findEntry entries digest=some entry) : entry ∈ entries ∧ entry.digest=digest := by
  induction entries with
  | nil => cases h
  | cons head tail ih =>
    by_cases same : head.digest=digest
    · have equal : head=entry := by simpa only [findEntry,if_pos same,Option.some.injEq] using h
      subst entry; exact ⟨by simp,same⟩
    · have found : findEntry tail digest=some entry := by simpa only [findEntry,if_neg same] using h
      obtain ⟨member,equal⟩ := ih found
      exact ⟨by simp [member],equal⟩

theorem findEntry_complete {entries : List Entry} (unique : UniqueEntries entries) {entry : Entry}
    (member : entry ∈ entries) : findEntry entries entry.digest=some entry := by
  induction entries with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨fresh,tailUnique⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp member with same | member
    · subst entry; simp [findEntry]
    · have different : head.digest ≠ entry.digest := by
        intro same
        exact fresh (List.mem_map.mpr ⟨entry,member,same.symm⟩)
      simp only [findEntry,if_neg different]
      exact ih tailUnique member

def resolve (entries : List Entry) (r : Ref) : Option Entry :=
  match findEntry entries r.digest with
  | none => none
  | some entry => if entryRef entry=r then some entry else none

theorem resolve_sound {entries : List Entry} {r : Ref} {entry : Entry}
    (h : resolve entries r=some entry) : entry ∈ entries ∧ entryRef entry=r := by
  unfold resolve at h
  cases found : findEntry entries r.digest with
  | none => simp [found] at h
  | some actual =>
    by_cases same : entryRef actual=r
    · have equal : actual=entry := by simpa only [found,if_pos same,Option.some.injEq] using h
      subst entry; exact ⟨(findEntry_sound found).1,same⟩
    · simp [found,same] at h

theorem resolve_complete {entries : List Entry} (unique : UniqueEntries entries) {r : Ref} {entry : Entry}
    (member : entry ∈ entries) (same : entryRef entry=r) : resolve entries r=some entry := by
  have digest : entry.digest=r.digest := congrArg Ref.digest same
  have found := findEntry_complete unique member
  rw [digest] at found
  simp only [resolve,found,if_pos same]

theorem resolve_iff {entries : List Entry} (unique : UniqueEntries entries) {r : Ref} {entry : Entry} :
    resolve entries r=some entry ↔ entry ∈ entries ∧ entryRef entry=r :=
  ⟨resolve_sound,fun h => resolve_complete unique h.1 h.2⟩

structure HashRequest where
  declaredDigest : String
  preimage : List UInt8
  deriving Repr, DecidableEq

def objectCandidateFast (entry : Entry) : List UInt8 :=
  (renderFast (normalizeFast (objectValue entry.object))).map (fun c => UInt8.ofNat c.toNat)

theorem objectCandidateFast_eq (entry : Entry) : objectCandidateFast entry=candidate (objectValue entry.object) := by
  simp only [objectCandidateFast,candidate,normalizeFast_eq,renderFast_eq]

def hashRequest (entry : Entry) : HashRequest := ⟨entry.digest,hashPreimage (objectCandidateFast entry)⟩
def hashRequests (entries : List Entry) : List HashRequest := entries.map hashRequest

/-- `hash` is a verifier-owned external boundary, never data supplied by a packet.
    These predicates assert the exact obligation; they do not implement SHA256. -/
def HashesConfirmed (hash : List UInt8 → String) (requests : List HashRequest) : Prop :=
  ∀ request ∈ requests, hash request.preimage=request.declaredDigest

def ObjectsHashBound (hash : List UInt8 → String) (entries : List Entry) : Prop :=
  ∀ entry ∈ entries, hash (hashPreimage (candidate (objectValue entry.object)))=entry.digest

theorem hashRequests_iff (hash : List UInt8 → String) (entries : List Entry) :
    HashesConfirmed hash (hashRequests entries) ↔ ObjectsHashBound hash entries := by
  constructor
  · intro confirmed entry member
    have found := confirmed (hashRequest entry) (List.mem_map.mpr ⟨entry,member,rfl⟩)
    simpa only [hashRequest,objectCandidateFast_eq] using found
  · intro confirmed request member
    unfold hashRequests at member
    obtain ⟨entry,located,same⟩ := List.mem_map.mp member
    subst request
    simpa only [hashRequest,objectCandidateFast_eq] using confirmed entry located

private theorem encodableValue_member {values : List Value} (h : EncodableValues values)
    {value : Value} (member : value ∈ values) : Encodable value := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    cases h with
    | cons first rest =>
      rcases List.mem_cons.mp member with same|member
      · subst value; exact first
      · exact ih rest member

private theorem encodableField_member {fields : List (String × Value)} (h : EncodableFields fields)
    {field : String × Value} (member : field ∈ fields) : Encodable field.2 := by
  induction fields with
  | nil => simp at member
  | cons head tail ih =>
    cases h with
    | cons key printable first rest =>
      rcases List.mem_cons.mp member with same|member
      · subst field; exact first
      · exact ih rest member

theorem packet_entry_encodable {p : Packet} (h : Encodable (packetValue p)) {entry : Entry}
    (member : entry ∈ p.objects) : Encodable (objectValue entry.object) := by
  cases h with
  | object unique fields =>
    have objects := encodableField_member fields (field := ("objects",.array (p.objects.map entryValue))) (by simp)
    cases objects with
    | array values =>
      have object := encodableValue_member values (List.mem_map.mpr ⟨entry,member,rfl⟩)
      cases object with
      | object unique fields =>
        exact encodableField_member fields (field := ("object",objectValue entry.object)) (by simp)

theorem decoded_entry_hash_preimage {bytes : List UInt8} {limits : Limits} {p : Packet}
    (decoded : decodePacketBytes bytes limits=.ok p) {entry : Entry} (member : entry ∈ p.objects) :
    (hashRequest entry).preimage = domain ++ candidate (objectValue entry.object) ∧
    ByteDocument (candidate (objectValue entry.object)) (normalize (objectValue entry.object)) ∧
    Same (objectValue entry.object) (normalize (objectValue entry.object)) := by
  obtain ⟨original,parsed,reconstructed,meaning,valid⟩ := decodePacketBytes_sound decoded
  have grammar := (decoder_sound _ _ _ parsed).1.2
  have full := encodable_normalize (document_encodable grammar)
  rw [reconstructed] at full
  have object := packet_entry_encodable full member
  have objectDocument : Document (render (objectValue entry.object)) (objectValue entry.object) := by
    simpa using Document.framed [] _ [] _ White.nil (render_core object) White.nil
  exact ⟨by simp only [hashRequest,hashPreimage,objectCandidateFast_eq],candidate_grammar objectDocument,normalize_preserves (document_wellKeyed objectDocument)⟩

#print axioms refValue_injective
#print axioms findEntry_sound
#print axioms findEntry_complete
#print axioms resolve_sound
#print axioms resolve_complete
#print axioms resolve_iff
#print axioms objectCandidateFast_eq
#print axioms hashRequests_iff
#print axioms packet_entry_encodable
#print axioms decoded_entry_hash_preimage
end SciCert.Wire.Graph
