import Inventory
namespace SciCert.Wire.Graph

structure RootView where
  packet : Packet
  selector : RootSelector
  order : List Ref
  entries : List Entry
  requests : List HashRequest
  deriving Repr, DecidableEq

inductive GraphError where
  | envelope (cause : EnvelopeError)
  | inventory
  | rootWitness
  | resolution
  deriving Repr, DecidableEq

/-- Representation-only result. Hash requests are PENDING until the trusted host
    hashes these exact preimages. No mathematical/scientific acceptance is issued. -/
def checkPacketRoot (bytes : List UInt8) (limits : Limits) (selector : RootSelector)
    (inventory : InventoryWitness) (root : RootWitness) (depth : Nat := 4096) : Except GraphError RootView :=
  match decodePacketBytes bytes limits with
  | .error cause => .error (.envelope cause)
  | .ok packet =>
    if checkInventory packet inventory then
      match checkRoot packet selector root depth with
      | none => .error .rootWitness
      | some order => match order.mapM (resolve packet.objects) with
        | none => .error .resolution
        | some entries => .ok ⟨packet,selector,order,entries,hashRequests entries⟩
    else .error .inventory

theorem checkPacketRoot_sound {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (h : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    view.selector=selector ∧ decodePacketBytes bytes limits=.ok view.packet ∧
    checkInventory view.packet inventory=true ∧ checkRoot view.packet selector root depth=some view.order ∧
    view.order.mapM (resolve view.packet.objects)=some view.entries ∧ view.requests=hashRequests view.entries := by
  unfold checkPacketRoot at h
  cases decoded : decodePacketBytes bytes limits with
  | error cause => simp [decoded] at h
  | ok packet =>
    by_cases validInventory : checkInventory packet inventory=true
    · cases checked : checkRoot packet selector root depth with
      | none => simp [decoded,validInventory,checked] at h
      | some order =>
        cases resolved : order.mapM (resolve packet.objects) with
        | none => simp [decoded,validInventory,checked,resolved] at h
        | some entries =>
          have same : (⟨packet,selector,order,entries,hashRequests entries⟩ : RootView)=view := by
            simpa only [decoded,validInventory,Bool.true_eq,if_true,checked,resolved,Except.ok.injEq] using h
          subst view
          exact ⟨rfl,rfl,validInventory,checked,resolved,rfl⟩
    · simp [decoded,validInventory] at h

private theorem resolve_list_exists (entries : List Entry) (order : List Ref)
    (resolves : ∀ r ∈ order, ∃ entry, resolve entries r=some entry) :
    ∃ values, order.mapM (resolve entries)=some values := by
  induction order with
  | nil => exact ⟨[],rfl⟩
  | cons r tail ih =>
    obtain ⟨entry,found⟩ := resolves r (by simp)
    obtain ⟨values,rest⟩ := ih (fun r member => resolves r (by simp [member]))
    exact ⟨entry::values,by simp [found,rest]⟩

theorem checkPacketRoot_complete {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {packet : Packet}
    (decoded : decodePacketBytes bytes limits=.ok packet) (inv : InventoryConditions packet inventory)
    (rootValid : RootConditions packet selector root depth) :
    ∃ view, checkPacketRoot bytes limits selector inventory root depth=.ok view := by
  have checked : checkRoot packet selector root depth=some root.order := checkRoot_iff.mpr ⟨rootValid,rfl⟩
  have inventoryOK := (checkInventory_iff packet inventory).mpr inv
  obtain ⟨entries,resolved⟩ := resolve_list_exists packet.objects root.order
    (fun r member => (node_resolves_and_depth (rootValid.2.2.2.2.2.1 r member)).1)
  exact ⟨⟨packet,selector,root.order,entries,hashRequests entries⟩,by simp [checkPacketRoot,decoded,inventoryOK,checked,resolved]⟩

theorem view_entries_from_packet {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (h : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    ∀ entry ∈ view.entries, entry ∈ view.packet.objects := by
  have relation := mapM_some_relation (resolve view.packet.objects) (checkPacketRoot_sound h).2.2.2.2.1
  intro entry member
  obtain ⟨r,source,resolved⟩ := forall2_right relation member
  exact (resolve_sound resolved).1

theorem view_hashes_bind_actual_objects {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (h : checkPacketRoot bytes limits selector inventory root depth=.ok view)
    (hash : List UInt8 → String) (confirmed : HashesConfirmed hash view.requests) :
    ObjectsHashBound hash view.entries := by
  have same := (checkPacketRoot_sound h).2.2.2.2.2
  rw [same] at confirmed
  exact (hashRequests_iff hash view.entries).mp confirmed

theorem view_preimages_from_source {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (h : checkPacketRoot bytes limits selector inventory root depth=.ok view) {entry : Entry}
    (member : entry ∈ view.entries) :
    Canonical.Same (objectValue entry.object) (Canonical.normalize (objectValue entry.object)) ∧
    Grammar.ByteDocument (Canonical.candidate (objectValue entry.object)) (Canonical.normalize (objectValue entry.object)) := by
  have preimage := decoded_entry_hash_preimage (checkPacketRoot_sound h).2.1 (view_entries_from_packet h entry member)
  exact ⟨preimage.2.2,preimage.2.1⟩

#print axioms checkPacketRoot_sound
#print axioms checkPacketRoot_complete
#print axioms view_entries_from_packet
#print axioms view_hashes_bind_actual_objects
#print axioms view_preimages_from_source
end SciCert.Wire.Graph
