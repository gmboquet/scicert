import CanonicalPresentation
namespace SciCert.Wire.Graph
open Canonical Grammar
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000


private theorem literal_printable (value : String)
    (h : value.toList.all (fun c => decide (32 ≤ c.toNat ∧ c.toNat ≤ 126))=true) :
    ∀ c ∈ value.toList, AsciiPrintable c := by
  intro c member
  exact (of_decide_eq_true (List.all_eq_true.mp h c member) : 32 ≤ c.toNat ∧ c.toNat ≤ 126)

private theorem array_member_encodable {values : List Value} (h : EncodableValues values)
    {value : Value} (member : value ∈ values) : Encodable value := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    cases h with
    | cons first rest =>
      rcases List.mem_cons.mp member with same|member
      · subst value; exact first
      · exact ih rest member

private theorem field_member_encodable {fields : List (String × Value)} (h : EncodableFields fields)
    {field : String × Value} (member : field ∈ fields) : Encodable field.2 := by
  induction fields with
  | nil => simp at member
  | cons head tail ih =>
    cases h with
    | cons key printable first rest =>
      rcases List.mem_cons.mp member with same|member
      · subst field; exact first
      · exact ih rest member

private theorem mapped_encodable {α : Type} (values : List α) (f : α → Value)
    (h : ∀ a ∈ values, Encodable (f a)) : EncodableValues (values.map f) := by
  induction values with
  | nil => exact EncodableValues.nil
  | cons head tail ih =>
    exact EncodableValues.cons (h head (by simp)) (ih (fun a member => h a (by simp [member])))

theorem packet_entry_value_encodable {packet : Packet} (h : Encodable (packetValue packet))
    {entry : Entry} (member : entry ∈ packet.objects) : Encodable (entryValue entry) := by
  cases h with
  | object unique fields =>
    have objects := field_member_encodable fields (field := ("objects",.array (packet.objects.map entryValue))) (by simp)
    cases objects with
    | array values => exact array_member_encodable values (List.mem_map.mpr ⟨entry,member,rfl⟩)

theorem entry_ref_encodable {entry : Entry} (h : Encodable (entryValue entry)) : Encodable (refValue (entryRef entry)) := by
  cases h with
  | object unique fields =>
    have digest := field_member_encodable fields (field := ("digest",.string entry.digest)) (by simp)
    have object := field_member_encodable fields (field := ("object",objectValue entry.object)) (by simp)
    cases object with
    | object unique objectFields =>
      have kind := field_member_encodable objectFields (field := ("kind",.string entry.object.kind)) (by simp)
      have version := field_member_encodable objectFields (field := ("schema_version",.string entry.object.version)) (by simp)
      cases digest with
      | string _ digestPrintable =>
        cases kind with
        | string _ kindPrintable =>
          cases version with
          | string _ versionPrintable =>
            exact Encodable.object (by simp [Unique]) (EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.string _ digestPrintable)
              (EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.string _ kindPrintable)
                (EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.string _ versionPrintable) EncodableFields.nil)))

/- The existing profile bounds roots at 1024. This finite kernel reduction covers
   EVERY allowed selector index, not a smaller test subset and not native_decide.
   It supplies a grammar witness for the newly minted index literal, which is
   external control data rather than a literal copied from the input packet. -/
def indexParses (n : Nat) : Bool :=
  match parseBytes (candidate (.integer (Int.ofNat n))) with
  | .error _ => false
  | .ok value => valueEq value (.integer (Int.ofNat n))

theorem all_profile_indices_parse : ∀ index : Fin 1024, indexParses index.val=true := by decide +kernel

theorem bounded_index_encodable {index : Nat} (bound : index < 1024) : Encodable (.integer (Int.ofNat index)) := by
  have accepted := all_profile_indices_parse ⟨index,bound⟩
  change indexParses index=true at accepted
  unfold indexParses at accepted
  cases parsed : parseBytes (candidate (.integer (Int.ofNat index))) ({} : Limits) with
  | error cause => simp only [parsed,Bool.false_eq_true] at accepted
  | ok value =>
    have same : value=.integer (Int.ofNat index) := (valueEq_iff _ _).mp (by simpa only [parsed] using accepted)
    subst value
    exact document_encodable (decoder_sound _ _ _ parsed).1.2

theorem checked_presentation_entries_encodable {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    ∀ entry ∈ (canonicalPresentation view).entries, Encodable (entryValue entry) := by
  obtain ⟨original,parsed,same,meaning,valid⟩ := decodePacketBytes_sound (checkPacketRoot_sound checked).2.1
  have full := encodable_normalize (document_encodable (decoder_sound _ _ _ parsed).1.2)
  rw [same] at full
  intro entry member
  exact packet_entry_value_encodable full (canonicalPresentation_mem view entry |>.mp member).1

theorem checked_selector_index_encodable {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) : Encodable (.integer (Int.ofNat selector.index)) := by
  have rootChecked := (checkPacketRoot_sound checked).2.2.2.1
  have found := checked_root_selector rootChecked
  obtain ⟨within,same⟩ := List.getElem_of_getElem? found
  have upper : view.packet.roots.length ≤ 1024 := (checkRoot_iff.mp rootChecked).1.1.2.2.2.1
  exact bounded_index_encodable (by omega)

theorem checked_selector_ref_encodable {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) : Encodable (refValue selector.expected) := by
  have rootChecked := (checkPacketRoot_sound checked).2.2.2.1
  have member : selector.expected ∈ view.order := by
    rw [(checkRoot_iff.mp rootChecked).2]
    exact (checkRoot_iff.mp rootChecked).1.2.2.2.1
  have aligned := mapM_some_relation (resolve view.packet.objects) (checkPacketRoot_sound checked).2.2.2.2.1
  obtain ⟨entry,located,resolved⟩ := forall2_left aligned member
  have encodable := checked_presentation_entries_encodable checked entry ((checked_presentation_same_entries checked entry).mpr located)
  have same := (resolve_sound resolved).2
  rw [← same]
  exact entry_ref_encodable encodable

theorem checked_presentation_value_encodable {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    Encodable (presentationValue (canonicalPresentation view)) := by
  have entries := checked_presentation_entries_encodable checked
  have refs : Encodable (.array (((canonicalPresentation view).entries.map entryRef).map refValue)) := by
    rw [List.map_map]
    exact Encodable.array (mapped_encodable _ _ (fun e member => entry_ref_encodable (entries e member)))
  have selectorEncodable : Encodable (.object [("expected",refValue selector.expected),("index",.integer (Int.ofNat selector.index))]) :=
    Encodable.object (by simp [Unique]) (EncodableFields.cons _ (literal_printable _ (by decide)) (checked_selector_ref_encodable checked)
      (EncodableFields.cons _ (literal_printable _ (by decide)) (checked_selector_index_encodable checked) EncodableFields.nil))
  have viewSelector := (checkPacketRoot_sound checked).1
  unfold presentationValue
  apply Encodable.object (by simp [Unique])
  exact EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.array (mapped_encodable _ _ entries))
    (EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.string _ (literal_printable _ (by decide)))
      (EncodableFields.cons _ (literal_printable _ (by decide)) (Encodable.string _ (literal_printable _ (by decide)))
        (EncodableFields.cons _ (literal_printable _ (by decide)) refs
          (EncodableFields.cons _ (literal_printable _ (by decide)) (by simpa only [canonicalPresentation,viewSelector] using selectorEncodable) EncodableFields.nil))))

theorem checked_presentation_bytes_grammar {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    ByteDocument (presentationBytesFast (canonicalPresentation view)) (normalize (presentationValue (canonicalPresentation view))) ∧
    Same (presentationValue (canonicalPresentation view)) (normalize (presentationValue (canonicalPresentation view))) := by
  have document : Document (render (presentationValue (canonicalPresentation view))) (presentationValue (canonicalPresentation view)) :=
    by simpa using Document.framed [] _ [] _ White.nil (render_core (checked_presentation_value_encodable checked)) White.nil
  rw [presentationBytesFast_eq]
  exact ⟨candidate_grammar document,normalize_preserves (document_wellKeyed document)⟩

#print axioms packet_entry_value_encodable
#print axioms entry_ref_encodable
#print axioms all_profile_indices_parse
#print axioms bounded_index_encodable
#print axioms checked_presentation_entries_encodable
#print axioms checked_selector_index_encodable
#print axioms checked_selector_ref_encodable
#print axioms checked_presentation_value_encodable
#print axioms checked_presentation_bytes_grammar
end SciCert.Wire.Graph
