import GraphView
namespace SciCert.Wire.Graph
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/- These are representation specimens, not valid scientific certificates. Hashes
   have valid syntax but are intentionally not asserted to be SHA256 of objects. -/
def testLeaf : Entry := ⟨"sha256:0000000000000000000000000000000000000000000000000000000000000000",⟨"statement","0.2",.object []⟩⟩
def testRoot : Entry := ⟨"sha256:1111111111111111111111111111111111111111111111111111111111111111",⟨"statement","0.2",.object [("dependency",refValue (entryRef testLeaf))]⟩⟩
def testOther : Entry := ⟨"sha256:2222222222222222222222222222222222222222222222222222222222222222",⟨"statement","0.2",.object []⟩⟩
def testPacket : Packet := ⟨[testRoot,testLeaf,testOther],[entryRef testRoot,entryRef testOther],[]⟩
def testSelector : RootSelector := ⟨0,entryRef testRoot⟩
def testWitness : RootWitness := ⟨[entryRef testLeaf,entryRef testRoot],
  [(entryRef testLeaf,[entryRef testLeaf]),(entryRef testRoot,[])],[(entryRef testLeaf,0),(entryRef testRoot,1)]⟩
def testInventory : InventoryWitness := ⟨[(testRoot.digest,(0,[])),(testLeaf.digest,(0,[testLeaf.digest])),(testOther.digest,(1,[]))]⟩

theorem selected_root_graph_accepts : checkRoot testPacket testSelector testWitness=some testWitness.order := by rfl

theorem root_index_cannot_be_substituted : checkRoot testPacket ⟨1,entryRef testRoot⟩ testWitness=none := by rfl

theorem root_metadata_cannot_be_substituted :
    checkRoot testPacket ⟨0,⟨testRoot.digest,"matrix","0.2"⟩⟩ testWitness=none := by rfl

theorem missing_dependency_rejects :
    checkRoot {testPacket with objects:=[testRoot,testOther]} testSelector testWitness=none := by rfl

theorem omitted_closure_member_rejects :
    checkRoot testPacket testSelector {testWitness with order:=[entryRef testRoot]}=none := by rfl

theorem unrelated_closure_member_rejects :
    checkRoot testPacket testSelector ⟨entryRef testOther::testWitness.order,
      (entryRef testOther,[])::testWitness.paths,(entryRef testOther,0)::testWitness.heights⟩=none := by rfl

theorem forged_path_rejects :
    checkRoot testPacket testSelector {testWitness with paths:=[(entryRef testLeaf,[]),(entryRef testRoot,[])]}=none := by rfl

theorem depth_one_cannot_certify_two_nodes : checkRoot testPacket testSelector testWitness 1=none := by rfl

theorem exact_depth_two_accepts : checkRoot testPacket testSelector testWitness 2=some testWitness.order := by rfl

def testCycleLeaf : Entry := {testLeaf with object:=⟨"statement","0.2",.object [("dependency",refValue (entryRef testRoot))]⟩}

theorem cycle_cannot_have_a_false_topological_witness :
    checkRoot {testPacket with objects:=[testRoot,testCycleLeaf,testOther]} testSelector testWitness=none := by rfl

theorem digest_duplicates_reject :
    checkRoot {testPacket with objects:=testLeaf::testPacket.objects} testSelector testWitness=none := by rfl

theorem declared_union_inventory_accepts : checkInventory testPacket testInventory=true := by rfl

theorem unused_entry_rejects :
    checkInventory {testPacket with roots:=[entryRef testRoot]} testInventory=false := by rfl

def testAttachment : Attachment := ⟨testLeaf.digest,2,"text/plain"⟩
def testAttachmentPacket : Packet := ⟨[{testRoot with object:=⟨"statement","0.2",.object [("data",attachmentValue testAttachment)]⟩}],
  [entryRef testRoot],[testAttachment]⟩

theorem attachment_metadata_must_match_exactly :
    decide (AttachmentsBound {testAttachmentPacket with attachments:=[{testAttachment with bytes:=3}]})=false := by rfl

theorem duplicate_attachment_digests_reject :
    decide (AttachmentsBound {testAttachmentPacket with attachments:=[testAttachment,testAttachment]})=false := by rfl

theorem metadata_does_not_prove_available_bytes :
    decide (AttachmentsBound testAttachmentPacket)=true ∧
    ¬ AttachmentBytesBound (fun _ => testLeaf.digest) testAttachment [] := by
  constructor
  · rfl
  · intro wrong; have size := wrong.1; cases size

theorem unknown_kind_rejects : decodeObject (objectValue ⟨"unregistered","0.2",.object []⟩)=none := by rfl

theorem boolean_attachment_length_rejects :
    decodeAttachment (.object [("bytes",.bool true),("media_type",.string "text/plain"),("sha256",.string testLeaf.digest)])=none := by rfl

theorem upper_case_digest_is_not_an_alias :
    decodeRef (refValue ⟨"sha256:AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA","statement","0.2"⟩)=none := by rfl

def testBytes := Canonical.toBytes (Canonical.render (packetValue testPacket))
def testViewSuccess : Bool := match checkPacketRoot testBytes {} testSelector testInventory testWitness with
  | .error _ => false
  | .ok view => decide (view.order=testWitness.order)

set_option maxHeartbeats 10000000 in
theorem whole_byte_root_view_accepts : testViewSuccess=true := by decide +kernel

theorem extra_envelope_success_flag_rejects :
    decodePacket (.object [("attachments",.array []),("format",.string "scicert-bundle/0.2"),
      ("objects",.array (testPacket.objects.map entryValue)),("roots",.array (testPacket.roots.map refValue)),("verified",.bool true)])=none := by rfl

theorem checked_graph_does_not_assert_hash_confirmation :
    checkRoot testPacket testSelector testWitness=some testWitness.order ∧
    ¬ ObjectsHashBound (fun _ => "not-a-sha256-result") [testRoot,testLeaf] := by
  constructor
  · rfl
  · intro wrong
    have invalid := wrong testRoot (by simp)
    exact (by decide : ("not-a-sha256-result" : String) ≠ testRoot.digest) invalid

#print axioms selected_root_graph_accepts
#print axioms root_index_cannot_be_substituted
#print axioms root_metadata_cannot_be_substituted
#print axioms missing_dependency_rejects
#print axioms omitted_closure_member_rejects
#print axioms unrelated_closure_member_rejects
#print axioms forged_path_rejects
#print axioms depth_one_cannot_certify_two_nodes
#print axioms exact_depth_two_accepts
#print axioms cycle_cannot_have_a_false_topological_witness
#print axioms digest_duplicates_reject
#print axioms declared_union_inventory_accepts
#print axioms unused_entry_rejects
#print axioms attachment_metadata_must_match_exactly
#print axioms duplicate_attachment_digests_reject
#print axioms metadata_does_not_prove_available_bytes
#print axioms unknown_kind_rejects
#print axioms boolean_attachment_length_rejects
#print axioms upper_case_digest_is_not_an_alias
#print axioms whole_byte_root_view_accepts
#print axioms extra_envelope_success_flag_rejects
#print axioms checked_graph_does_not_assert_hash_confirmation
end SciCert.Wire.Graph
