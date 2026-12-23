import EnvelopeTypes

/- Decoding is guarded by exact reconstruction and finite validation. A candidate
   extractor cannot silently ignore a field, substitute a type, or supply its own
   success flag. Input is normalized once at the whole-byte entry. -/
namespace SciCert.Wire.Graph
open Canonical

def checkedDecode {α : Type} (extract : Value → Option α) (encode : α → Value)
    (valid : α → Prop) [DecidablePred valid] (input : Value) : Option α :=
  match extract input with
  | none => none
  | some candidate => if input = encode candidate ∧ valid candidate then some candidate else none

theorem checkedDecode_sound {α : Type} {extract : Value → Option α} {encode : α → Value}
    {valid : α → Prop} [DecidablePred valid] {input : Value} {result : α}
    (h : checkedDecode extract encode valid input = some result) : input = encode result ∧ valid result := by
  unfold checkedDecode at h
  cases extracted : extract input with
  | none => simp [extracted] at h
  | some candidate =>
    by_cases guard : input = encode candidate ∧ valid candidate
    · have same : candidate=result := by simpa only [extracted,if_pos guard,Option.some.injEq] using h
      subst result; exact guard
    · simp [extracted,guard] at h

theorem checkedDecode_complete {α : Type} {extract : Value → Option α} {encode : α → Value}
    {valid : α → Prop} [DecidablePred valid] {input : Value} {result : α}
    (extracted : extract input = some result) (same : input=encode result) (allowed : valid result) :
    checkedDecode extract encode valid input = some result := by
  unfold checkedDecode
  rw [extracted]
  simp [same,allowed]

def extractRef : Value → Option Ref
  | .object [(_, .string digest),(_, .string kind),(_, .string version)] => some ⟨digest,kind,version⟩
  | _ => none

def decodeRef := checkedDecode extractRef refValue RefValid

theorem decodeRef_sound {input : Value} {r : Ref} (h : decodeRef input = some r) : input = refValue r ∧ RefValid r :=
  checkedDecode_sound h

theorem decodeRef_complete (r : Ref) (valid : RefValid r) : decodeRef (refValue r) = some r :=
  checkedDecode_complete (by cases r; rfl) rfl valid

def extractObject : Value → Option ObjectEnvelope
  | .object [(_, .string kind),(_, payload),(_, .string version)] => some ⟨kind,version,payload⟩
  | _ => none

def decodeObject := checkedDecode extractObject objectValue ObjectValid

theorem decodeObject_sound {input : Value} {o : ObjectEnvelope} (h : decodeObject input = some o) : input = objectValue o ∧ ObjectValid o :=
  checkedDecode_sound h

theorem decodeObject_complete (o : ObjectEnvelope) (valid : ObjectValid o) : decodeObject (objectValue o) = some o :=
  checkedDecode_complete (by cases o; rfl) rfl valid

def extractEntry : Value → Option Entry
  | .object [(_, .string digest),(_, raw)] => do
    let object ← decodeObject raw
    some ⟨digest,object⟩
  | _ => none

def decodeEntry := checkedDecode extractEntry entryValue EntryValid

theorem decodeEntry_sound {input : Value} {e : Entry} (h : decodeEntry input = some e) : input = entryValue e ∧ EntryValid e :=
  checkedDecode_sound h

theorem decodeEntry_complete (e : Entry) (valid : EntryValid e) : decodeEntry (entryValue e) = some e := by
  apply checkedDecode_complete _ rfl valid
  simp only [entryValue,extractEntry,decodeObject_complete e.object valid.2]
  rfl

def extractAttachment : Value → Option Attachment
  | .object [(_, .integer (.ofNat bytes)),(_, .string mediaType),(_, .string digest)] => some ⟨digest,bytes,mediaType⟩
  | _ => none

def decodeAttachment := checkedDecode extractAttachment attachmentValue AttachmentValid

theorem decodeAttachment_sound {input : Value} {a : Attachment} (h : decodeAttachment input = some a) :
    input=attachmentValue a ∧ AttachmentValid a := checkedDecode_sound h

theorem decodeAttachment_complete (a : Attachment) (valid : AttachmentValid a) : decodeAttachment (attachmentValue a) = some a :=
  checkedDecode_complete (by cases a; rfl) rfl valid

def extractPacket : Value → Option Packet
  | .object [(_, .array attachments),(_, _),(_, .array objects),(_, .array roots)] => do
    let attachments ← attachments.mapM decodeAttachment
    let objects ← objects.mapM decodeEntry
    let roots ← roots.mapM decodeRef
    some ⟨objects,roots,attachments⟩
  | _ => none

def decodePacket := checkedDecode extractPacket packetValue PacketValid

theorem decodePacket_sound {input : Value} {p : Packet} (h : decodePacket input = some p) : input=packetValue p ∧ PacketValid p :=
  checkedDecode_sound h

private theorem decode_list_complete {α : Type} (encode : α → Value) (decode : Value → Option α)
    (valid : α → Prop) (complete : ∀ a, valid a → decode (encode a) = some a)
    (values : List α) (allowed : ∀ a ∈ values, valid a) : (values.map encode).mapM decode = some values := by
  induction values with
  | nil => rfl
  | cons a tail ih =>
    have head := complete a (allowed a (by simp))
    have rest := ih (fun a member => allowed a (by simp [member]))
    simp [head,rest]

theorem decodePacket_complete (p : Packet) (valid : PacketValid p) : decodePacket (packetValue p) = some p := by
  apply checkedDecode_complete _ rfl valid
  obtain ⟨n1,n2,r1,r2,objects,roots,attachments⟩ := valid
  have da := decode_list_complete attachmentValue decodeAttachment AttachmentValid decodeAttachment_complete p.attachments attachments
  have de := decode_list_complete entryValue decodeEntry EntryValid decodeEntry_complete p.objects objects
  have dr := decode_list_complete refValue decodeRef RefValid decodeRef_complete p.roots roots
  simp only [packetValue,extractPacket,da,de,dr]
  rfl

inductive EnvelopeError where
  | wire (cause : Error)
  | shape
  deriving Repr, DecidableEq

def decodePacketBytes (bytes : List UInt8) (limits : Limits := {}) : Except EnvelopeError Packet :=
  match parseBytes bytes limits with
  | .error cause => .error (.wire cause)
  | .ok value => match decodePacket (normalizeFast value) with
    | none => .error .shape
    | some packet => .ok packet

theorem decodePacketBytes_sound {bytes : List UInt8} {limits : Limits} {p : Packet}
    (h : decodePacketBytes bytes limits = .ok p) :
    ∃ original, parseBytes bytes limits = .ok original ∧ normalize original=packetValue p ∧
      Same original (packetValue p) ∧ PacketValid p := by
  unfold decodePacketBytes at h
  cases parsed : parseBytes bytes limits with
  | error cause => simp [parsed] at h
  | ok original =>
    simp only [parsed,normalizeFast_eq] at h
    cases decoded : decodePacket (normalize original) with
    | none => simp [decoded] at h
    | some result =>
      have same : result=p := by simpa only [decoded,Except.ok.injEq] using h
      subst p
      obtain ⟨reconstruction,valid⟩ := decodePacket_sound decoded
      exact ⟨original,rfl,reconstruction,reconstruction ▸ accepted_normalization_preserves parsed,valid⟩

theorem decodePacketBytes_complete {bytes : List UInt8} {limits : Limits} {original : Value} {p : Packet}
    (parsed : parseBytes bytes limits = .ok original) (same : normalize original=packetValue p) (valid : PacketValid p) :
    decodePacketBytes bytes limits = .ok p := by
  simp only [decodePacketBytes,parsed,normalizeFast_eq,same,decodePacket_complete p valid]

#print axioms checkedDecode_sound
#print axioms checkedDecode_complete
#print axioms decodeRef_sound
#print axioms decodeRef_complete
#print axioms decodeObject_sound
#print axioms decodeObject_complete
#print axioms decodeEntry_sound
#print axioms decodeEntry_complete
#print axioms decodeAttachment_sound
#print axioms decodeAttachment_complete
#print axioms decodePacket_sound
#print axioms decodePacket_complete
#print axioms decodePacketBytes_sound
#print axioms decodePacketBytes_complete
end SciCert.Wire.Graph
