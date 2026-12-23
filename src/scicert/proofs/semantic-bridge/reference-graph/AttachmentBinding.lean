import ReferenceNodes
namespace SciCert.Wire.Graph

def attachmentKeys : List String := ["bytes","media_type","sha256"]
def scanAttachments (value : Value) : Option (List Attachment) := (keyedNodesFast attachmentKeys value).mapM decodeAttachment

theorem scanAttachments_sound {value : Value} {attachments : List Attachment}
    (h : scanAttachments value=some attachments) :
    ∀ a ∈ attachments, KeyedNode attachmentKeys value (attachmentValue a) ∧ AttachmentValid a := by
  intro a member
  obtain ⟨node,present,decoded⟩ := forall2_right (mapM_some_relation decodeAttachment h) member
  obtain ⟨same,valid⟩ := decodeAttachment_sound decoded
  subst node
  exact ⟨(keyedNodesFast_iff attachmentKeys value _).mp present,valid⟩

theorem scanAttachments_complete {value : Value} {attachments : List Attachment}
    (h : scanAttachments value=some attachments) :
    ∀ node, KeyedNode attachmentKeys value node → ∃ a ∈ attachments, node=attachmentValue a ∧ AttachmentValid a := by
  intro node occurs
  obtain ⟨a,member,decoded⟩ := forall2_left (mapM_some_relation decodeAttachment h) ((keyedNodesFast_iff _ value node).mpr occurs)
  exact ⟨a,member,decodeAttachment_sound decoded⟩

def EntryAttachmentsBound (inventory : List Attachment) (entry : Entry) : Prop :=
  match scanAttachments entry.object.payload with
  | none => False
  | some attachments => ∀ a ∈ attachments, a ∈ inventory

instance (inventory : List Attachment) (entry : Entry) : Decidable (EntryAttachmentsBound inventory entry) := by
  unfold EntryAttachmentsBound
  cases scanAttachments entry.object.payload <;> infer_instance

def AttachmentsBound (packet : Packet) : Prop :=
  (packet.attachments.map Attachment.digest).Nodup ∧ ∀ entry ∈ packet.objects, EntryAttachmentsBound packet.attachments entry

instance (packet : Packet) : Decidable (AttachmentsBound packet) := by unfold AttachmentsBound; infer_instance

theorem attachment_occurrence_bound {packet : Packet} (bound : AttachmentsBound packet) {entry : Entry}
    (member : entry ∈ packet.objects) {node : Value} (occurs : KeyedNode attachmentKeys entry.object.payload node) :
    ∃ a ∈ packet.attachments, node=attachmentValue a ∧ AttachmentValid a := by
  have valid := bound.2 entry member
  unfold EntryAttachmentsBound at valid
  cases scanned : scanAttachments entry.object.payload with
  | none => simp [scanned] at valid
  | some attachments =>
    have all : ∀ a ∈ attachments, a ∈ packet.attachments := by simpa only [scanned] using valid
    obtain ⟨a,member,same,syntaxValid⟩ := scanAttachments_complete scanned node occurs
    exact ⟨a,all a member,same,syntaxValid⟩

/-- Raw bytes are a separate consumer obligation. Metadata membership never
    asserts byte availability or authenticates a measurement. -/
def AttachmentBytesBound (hash : List UInt8 → String) (a : Attachment) (raw : List UInt8) : Prop :=
  raw.length=a.bytes ∧ hash raw=a.digest

#print axioms scanAttachments_sound
#print axioms scanAttachments_complete
#print axioms attachment_occurrence_bound
end SciCert.Wire.Graph
