import GraphView
namespace SciCert.Wire.Graph
open Canonical

/- Presentation order is digest order, NOT evaluation/dependency order. The
   underlying selected-root checker still validates a topological witness first.
   This record carries no scientific acceptance or external hash confirmation. -/
def entryLE (a b : Entry) : Bool := decide (a.digest ≤ b.digest)
def sortEntries (entries : List Entry) : List Entry := sortSteps entryLE entries.length entries

theorem sortEntries_eq_library (entries : List Entry) : sortEntries entries=entries.mergeSort entryLE :=
  sortSteps_eq entryLE entries.length entries (Nat.le_refl _)

theorem sortEntries_perm (entries : List Entry) : (sortEntries entries).Perm entries := by
  rw [sortEntries_eq_library]
  exact List.mergeSort_perm entries entryLE

theorem sortEntries_sorted (entries : List Entry) :
    (sortEntries entries).Pairwise (fun a b => a.digest ≤ b.digest) := by
  have sorted := List.sorted_mergeSort (le:=entryLE)
    (fun a b c ab bc => by simpa [entryLE] using String.le_trans (by simpa [entryLE] using ab) (by simpa [entryLE] using bc))
    (fun a b => by simpa [entryLE] using String.le_total a.digest b.digest) entries
  simpa [sortEntries_eq_library,entryLE] using sorted

theorem unique_digest_entry {entries : List Entry} (unique : UniqueEntries entries)
    {a b : Entry} (ha : a ∈ entries) (hb : b ∈ entries) (same : a.digest=b.digest) : a=b := by
  have fa := findEntry_complete unique ha
  have fb := findEntry_complete unique hb
  rw [same] at fa
  exact Option.some.inj (fa.symm.trans fb)

theorem sortEntries_eq_of_perm {a b : List Entry} (unique : UniqueEntries a)
    (h : a.Perm b) : sortEntries a=sortEntries b := by
  apply List.Perm.eq_of_sorted (le:=fun x y : Entry => x.digest ≤ y.digest)
    _ (sortEntries_sorted a) (sortEntries_sorted b)
    ((sortEntries_perm a).trans (h.trans (sortEntries_perm b).symm))
  intro x y hx hy xy yx
  exact unique_digest_entry unique ((sortEntries_perm a).mem_iff.mp hx)
    (h.mem_iff.mpr ((sortEntries_perm b).mem_iff.mp hy)) (String.le_antisymm xy yx)

def selectedEntries (packet : Packet) (order : List Ref) : List Entry :=
  packet.objects.filter (fun entry => decide (entryRef entry ∈ order))

theorem selectedEntries_mem (packet : Packet) (order : List Ref) (entry : Entry) :
    entry ∈ selectedEntries packet order ↔ entry ∈ packet.objects ∧ entryRef entry ∈ order := by
  simp [selectedEntries]

private theorem filter_unique {entries : List Entry} (unique : UniqueEntries entries)
    (keep : Entry → Bool) : UniqueEntries (entries.filter keep) := by
  induction entries with
  | nil => simp [UniqueEntries]
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    by_cases kept : keep head=true
    · simp only [List.filter_cons,kept,if_true,UniqueEntries,List.map_cons,List.nodup_cons]
      constructor
      · intro member
        obtain ⟨entry,member,same⟩ := List.mem_map.mp member
        exact fresh (List.mem_map.mpr ⟨entry,(List.mem_filter.mp member).1,same⟩)
      · exact ih rest
    · simpa [List.filter_cons,kept] using ih rest

theorem selectedEntries_unique {packet : Packet} (unique : UniqueEntries packet.objects) (order : List Ref) :
    UniqueEntries (selectedEntries packet order) := filter_unique unique _

structure CanonicalRootView where
  selector : RootSelector
  presentationOrder : List Ref
  entries : List Entry
  requests : List HashRequest
  deriving Repr, DecidableEq

def canonicalPresentation (view : RootView) : CanonicalRootView :=
  let entries := sortEntries (selectedEntries view.packet view.order)
  ⟨view.selector,entries.map entryRef,entries,hashRequests entries⟩

theorem canonicalPresentation_mem (view : RootView) (entry : Entry) :
    entry ∈ (canonicalPresentation view).entries ↔
      entry ∈ view.packet.objects ∧ entryRef entry ∈ view.order := by
  exact (sortEntries_perm _).mem_iff.trans (selectedEntries_mem _ _ _)

theorem checked_presentation_same_entries {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) (entry : Entry) :
    entry ∈ (canonicalPresentation view).entries ↔ entry ∈ view.entries := by
  have relation := mapM_some_relation (resolve view.packet.objects) (checkPacketRoot_sound checked).2.2.2.2.1
  rw [canonicalPresentation_mem]
  constructor
  · rintro ⟨member,selected⟩
    obtain ⟨actual,located,resolved⟩ := forall2_left relation selected
    have same := (resolve_sound resolved).2
    have unique := (checkRoot_iff.mp (checkPacketRoot_sound checked).2.2.2.1).1.2.1
    have expected := resolve_complete unique member rfl
    rw [expected] at resolved
    cases resolved
    exact located
  · intro member
    obtain ⟨r,source,resolved⟩ := forall2_right relation member
    have facts := resolve_sound resolved
    exact ⟨facts.1,facts.2 ▸ source⟩

theorem checked_presentation_sorted {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (_ : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    (canonicalPresentation view).entries.Pairwise (fun a b => a.digest ≤ b.digest) := sortEntries_sorted _

theorem checked_presentation_unique {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    ((canonicalPresentation view).entries.map Entry.digest).Nodup := by
  have unique := (checkRoot_iff.mp (checkPacketRoot_sound checked).2.2.2.1).1.2.1
  exact ((sortEntries_perm _).map Entry.digest).nodup_iff.mpr (selectedEntries_unique unique _)

theorem checked_views_same_packet {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventoryA inventoryB : InventoryWitness} {rootA rootB : RootWitness} {depthA depthB : Nat} {a b : RootView}
    (ha : checkPacketRoot bytes limits selector inventoryA rootA depthA=.ok a)
    (hb : checkPacketRoot bytes limits selector inventoryB rootB depthB=.ok b) : a.packet=b.packet := by
  exact Except.ok.inj ((checkPacketRoot_sound ha).2.1.symm.trans (checkPacketRoot_sound hb).2.1)

theorem checked_views_same_closure {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventoryA inventoryB : InventoryWitness} {rootA rootB : RootWitness} {depthA depthB : Nat} {a b : RootView}
    (ha : checkPacketRoot bytes limits selector inventoryA rootA depthA=.ok a)
    (hb : checkPacketRoot bytes limits selector inventoryB rootB depthB=.ok b) (r : Ref) : r ∈ a.order ↔ r ∈ b.order := by
  have pa := checked_root_reachability (checkPacketRoot_sound ha).2.2.2.1 r
  have pb := checked_root_reachability (checkPacketRoot_sound hb).2.2.2.1 r
  rw [checked_views_same_packet ha hb] at pa
  exact pa.trans pb.symm

theorem canonicalPresentation_witness_independent {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventoryA inventoryB : InventoryWitness} {rootA rootB : RootWitness} {depthA depthB : Nat} {a b : RootView}
    (ha : checkPacketRoot bytes limits selector inventoryA rootA depthA=.ok a)
    (hb : checkPacketRoot bytes limits selector inventoryB rootB depthB=.ok b) :
    canonicalPresentation a=canonicalPresentation b := by
  have packetSame := checked_views_same_packet ha hb
  have selectionSame : selectedEntries a.packet a.order=selectedEntries b.packet b.order := by
    unfold selectedEntries
    rw [packetSame]
    apply List.filter_congr
    intro entry member
    have equivalent := checked_views_same_closure ha hb (entryRef entry)
    by_cases selected : entryRef entry ∈ a.order
    · simp [selected,equivalent.mp selected]
    · have absent : entryRef entry ∉ b.order := fun h => selected (equivalent.mpr h)
      simp [selected,absent]
  simp only [canonicalPresentation,selectionSame,(checkPacketRoot_sound ha).1,(checkPacketRoot_sound hb).1]

def presentPacketRoot (bytes : List UInt8) (limits : Limits) (selector : RootSelector)
    (inventory : InventoryWitness) (root : RootWitness) (depth : Nat := 4096) : Except GraphError CanonicalRootView :=
  (checkPacketRoot bytes limits selector inventory root depth).map canonicalPresentation

theorem presentPacketRoot_sound {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : CanonicalRootView}
    (checked : presentPacketRoot bytes limits selector inventory root depth=.ok view) :
    ∃ raw, checkPacketRoot bytes limits selector inventory root depth=.ok raw ∧ view=canonicalPresentation raw := by
  unfold presentPacketRoot at checked
  cases raw : checkPacketRoot bytes limits selector inventory root depth with
  | error cause => simp [raw,Except.map] at checked
  | ok result =>
    have same : canonicalPresentation result=view := by simpa [raw,Except.map] using checked
    exact ⟨result,rfl,same.symm⟩

theorem presentPacketRoot_witness_independent {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventoryA inventoryB : InventoryWitness} {rootA rootB : RootWitness} {depthA depthB : Nat} {a b : CanonicalRootView}
    (ha : presentPacketRoot bytes limits selector inventoryA rootA depthA=.ok a)
    (hb : presentPacketRoot bytes limits selector inventoryB rootB depthB=.ok b) : a=b := by
  obtain ⟨rawA,checkedA,rfl⟩ := presentPacketRoot_sound ha
  obtain ⟨rawB,checkedB,rfl⟩ := presentPacketRoot_sound hb
  exact canonicalPresentation_witness_independent checkedA checkedB


theorem canonicalSelection_perm_invariant {a b : Packet} {orderA orderB : List Ref}
    (unique : UniqueEntries a.objects) (permutation : a.objects.Perm b.objects)
    (members : ∀ r, r ∈ orderA ↔ r ∈ orderB) :
    sortEntries (selectedEntries a orderA)=sortEntries (selectedEntries b orderB) := by
  apply sortEntries_eq_of_perm (selectedEntries_unique unique _)
  have orderSame : b.objects.filter (fun entry => decide (entryRef entry ∈ orderA)) =
      b.objects.filter (fun entry => decide (entryRef entry ∈ orderB)) := by
    apply List.filter_congr
    intro entry member
    by_cases selected : entryRef entry ∈ orderA
    · simp [selected,(members _).mp selected]
    · have absent : entryRef entry ∉ orderB := fun h => selected ((members _).mpr h)
      simp [selected,absent]
  unfold selectedEntries
  rw [← orderSame]
  exact permutation.filter _

theorem checked_presentation_hashes_bind_same_objects {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view)
    (hash : List UInt8 → String) :
    HashesConfirmed hash (canonicalPresentation view).requests ↔ ObjectsHashBound hash view.entries := by
  change HashesConfirmed hash (hashRequests (canonicalPresentation view).entries) ↔ _
  rw [hashRequests_iff]
  constructor
  · intro confirmed entry member
    exact confirmed entry ((checked_presentation_same_entries checked entry).mpr member)
  · intro confirmed entry member
    exact confirmed entry ((checked_presentation_same_entries checked entry).mp member)

theorem checked_presentation_preimages_from_source {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) {entry : Entry}
    (member : entry ∈ (canonicalPresentation view).entries) :
    Same (objectValue entry.object) (normalize (objectValue entry.object)) ∧
    Grammar.ByteDocument (candidate (objectValue entry.object)) (normalize (objectValue entry.object)) :=
  view_preimages_from_source checked ((checked_presentation_same_entries checked entry).mp member)

theorem presentPacketRoot_complete {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {view : RootView}
    (checked : checkPacketRoot bytes limits selector inventory root depth=.ok view) :
    presentPacketRoot bytes limits selector inventory root depth=.ok (canonicalPresentation view) := by
  simp only [presentPacketRoot,checked,Except.map]

theorem presentPacketRoot_error_iff {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventory : InventoryWitness} {root : RootWitness} {depth : Nat} {cause : GraphError} :
    presentPacketRoot bytes limits selector inventory root depth=.error cause ↔
    checkPacketRoot bytes limits selector inventory root depth=.error cause := by
  unfold presentPacketRoot
  cases checkPacketRoot bytes limits selector inventory root depth <;> simp [Except.map]


/- A new representation-view format, not an alias of the source packet. Requests
   are derived from complete entries; their raw domain-prefix NUL is not put in
   semantic JSON strings. Actual I/O, source-byte fingerprints and external hash
   confirmations belong to the separate host receipt boundary. -/
def presentationValue (view : CanonicalRootView) : Value := .object [
  ("entries",.array (view.entries.map entryValue)),
  ("format",.string "scicert-root-view/0.1"),
  ("hash_status",.string "PENDING"),
  ("presentation_order",.array (view.presentationOrder.map refValue)),
  ("selector",.object [("expected",refValue view.selector.expected),("index",.integer (Int.ofNat view.selector.index))])]

def presentationBytes (view : CanonicalRootView) : List UInt8 := candidate (presentationValue view)


def presentationBytesFast (view : CanonicalRootView) : List UInt8 :=
  (renderFast (normalizeFast (presentationValue view))).map (fun c => UInt8.ofNat c.toNat)

theorem presentationBytesFast_eq (view : CanonicalRootView) : presentationBytesFast view=presentationBytes view := by
  simp only [presentationBytesFast,presentationBytes,candidate,normalizeFast_eq,renderFast_eq]

#print axioms presentationBytesFast_eq

theorem canonicalPresentation_requests_derived (view : RootView) :
    (canonicalPresentation view).requests=hashRequests (canonicalPresentation view).entries := rfl

theorem presentationBytes_witness_independent {bytes : List UInt8} {limits : Limits} {selector : RootSelector}
    {inventoryA inventoryB : InventoryWitness} {rootA rootB : RootWitness} {depthA depthB : Nat} {a b : RootView}
    (ha : checkPacketRoot bytes limits selector inventoryA rootA depthA=.ok a)
    (hb : checkPacketRoot bytes limits selector inventoryB rootB depthB=.ok b) :
    presentationBytes (canonicalPresentation a)=presentationBytes (canonicalPresentation b) :=
  congrArg presentationBytes (canonicalPresentation_witness_independent ha hb)

#print axioms canonicalPresentation_requests_derived
#print axioms presentationBytes_witness_independent

#print axioms canonicalSelection_perm_invariant
#print axioms checked_presentation_hashes_bind_same_objects
#print axioms checked_presentation_preimages_from_source
#print axioms presentPacketRoot_complete
#print axioms presentPacketRoot_error_iff

#print axioms sortEntries_eq_library
#print axioms sortEntries_perm
#print axioms sortEntries_sorted
#print axioms unique_digest_entry
#print axioms sortEntries_eq_of_perm
#print axioms selectedEntries_mem
#print axioms selectedEntries_unique
#print axioms canonicalPresentation_mem
#print axioms checked_presentation_same_entries
#print axioms checked_presentation_sorted
#print axioms checked_presentation_unique
#print axioms checked_views_same_packet
#print axioms checked_views_same_closure
#print axioms canonicalPresentation_witness_independent
#print axioms presentPacketRoot_sound
#print axioms presentPacketRoot_witness_independent
end SciCert.Wire.Graph
