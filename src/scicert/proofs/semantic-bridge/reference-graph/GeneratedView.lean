import CachedRoot
import CanonicalPresentation
namespace SciCert.Wire.Graph

/-- The selected-root witness is generated from independently decoded bytes.
    Global inventory evidence remains a separate, rechecked auxiliary witness. -/
def checkGeneratedPacketRoot (bytes : List UInt8) (limits : Limits) (selector : RootSelector)
    (inventory : InventoryWitness) (depth : Nat := 4096) : Except GraphError RootView :=
  match decodePacketBytes bytes limits with
  | .error cause => .error (.envelope cause)
  | .ok packet =>
    if checkInventory packet inventory then
      match checkRoot packet selector (generateRootWitnessFast packet.objects selector.expected) depth with
      | none => .error .rootWitness
      | some order => match order.mapM (resolve packet.objects) with
        | none => .error .resolution
        | some entries => .ok ⟨packet,selector,order,entries,hashRequests entries⟩
    else .error .inventory

theorem checkGeneratedPacketRoot_eq {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {depth : Nat} {packet : Packet}
    (decoded : decodePacketBytes bytes limits=.ok packet) :
    checkGeneratedPacketRoot bytes limits selector inventory depth=
      checkPacketRoot bytes limits selector inventory (generateRootWitnessFast packet.objects selector.expected) depth := by
  simp only [checkGeneratedPacketRoot,checkPacketRoot,decoded]
  rfl


theorem checkGeneratedPacketRoot_sound {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {depth : Nat} {view : RootView}
    (checked : checkGeneratedPacketRoot bytes limits selector inventory depth=.ok view) :
    ∃ packet, decodePacketBytes bytes limits=.ok packet ∧
      checkPacketRoot bytes limits selector inventory (generateRootWitnessFast packet.objects selector.expected) depth=.ok view := by
  cases decoded : decodePacketBytes bytes limits with
  | error cause => simp [checkGeneratedPacketRoot,decoded] at checked
  | ok packet => exact ⟨packet,rfl,by rw [← checkGeneratedPacketRoot_eq decoded]; exact checked⟩

theorem checkGeneratedPacketRoot_complete {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {depth : Nat} {packet : Packet}
    (decoded : decodePacketBytes bytes limits=.ok packet) (validInventory : InventoryConditions packet inventory)
    (validRoot : AdmissibleRoot packet selector depth) :
    ∃ view, checkGeneratedPacketRoot bytes limits selector inventory depth=.ok view := by
  have root : RootConditions packet selector (generateRootWitnessFast packet.objects selector.expected) depth := by
    rw [generateRootWitnessFast_eq]
    exact generateRootWitness_conditions validRoot
  obtain ⟨view,checked⟩ := checkPacketRoot_complete decoded validInventory root
  exact ⟨view,by rw [checkGeneratedPacketRoot_eq decoded]; exact checked⟩

theorem generated_view_canonical_identity {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {witness : RootWitness} {depth : Nat} {manual automatic : RootView}
    (manualChecked : checkPacketRoot bytes limits selector inventory witness depth=.ok manual)
    (automaticChecked : checkGeneratedPacketRoot bytes limits selector inventory depth=.ok automatic) :
    canonicalPresentation manual=canonicalPresentation automatic := by
  obtain ⟨packet,decoded,checked⟩ := checkGeneratedPacketRoot_sound automaticChecked
  exact canonicalPresentation_witness_independent manualChecked checked

#print axioms checkGeneratedPacketRoot_eq
#print axioms checkGeneratedPacketRoot_sound
#print axioms checkGeneratedPacketRoot_complete
#print axioms generated_view_canonical_identity
end SciCert.Wire.Graph
