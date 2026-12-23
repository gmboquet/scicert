import TypedPaths
import BoundedRank
namespace SciCert.Wire.Graph
open Canonical

/-- Independent selected-root semantics, with no witness/checker-success premise.
    Other declared roots need not have these selected-root semantic properties. -/
structure RootDag (packet : Packet) (selector : RootSelector) : Prop where
  packetValid : PacketValid packet
  unique : UniqueEntries packet.objects
  selected : selectRoot packet selector=some selector.expected
  rootResolved : ∃ entry, resolve packet.objects selector.expected=some entry
  referenceSyntax : RootSyntax packet.objects selector.expected
  childrenResolved : ∀ a n, Walk packet.objects selector.expected a n → ∀ b, Edge packet.objects a b →
    ∃ entry, resolve packet.objects b=some entry
  acyclic : ∀ a n, Walk packet.objects selector.expected a n → ∀ cycleLength, 0<cycleLength →
    ¬ Walk packet.objects a a cycleLength

structure AdmissibleRoot (packet : Packet) (selector : RootSelector) (depth : Nat) : Prop extends RootDag packet selector where
  withinDepth : ∀ a n, Walk packet.objects selector.expected a n → n+1 ≤ depth

theorem rootDag_search_closed {packet : Packet} {selector : RootSelector}
    (valid : RootDag packet selector) :
    SearchClosed (referencePresent packet.objects) (referenceNeighbors packet.objects) selector.expected := by
  intro a reachable b edge
  obtain ⟨steps,path⟩ := reachable
  obtain ⟨entry,resolved⟩ := valid.childrenResolved a steps.length (reference_path_to_walk path) b (reference_search_edge edge)
  simp [referencePresent,resolved]

theorem rootDag_search_acyclic {packet : Packet} {selector : RootSelector}
    (valid : RootDag packet selector) :
    SearchAcyclic (referencePresent packet.objects) (referenceNeighbors packet.objects) selector.expected := by
  intro a reachable cycle loop
  obtain ⟨steps,path⟩ := reachable
  by_cases empty : cycle=[]
  · exact empty
  · exact False.elim (valid.acyclic a steps.length (reference_path_to_walk path) cycle.length
      (List.length_pos_iff.mpr empty) (reference_path_to_walk loop))

theorem admissible_search_depth {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) :
    SearchDepth (referencePresent packet.objects) (referenceNeighbors packet.objects) selector.expected depth := by
  intro a steps path
  have bound := valid.withinDepth a steps.length (reference_path_to_walk path)
  omega

def generatedRank (entries : List Entry) (r : Ref) : Nat := boundedRank (referenceNeighbors entries) entries.length r

def reachableCandidates (entries : List Entry) (root : Ref) : List Ref :=
  (entries.map entryRef).filter (fun r => (discoverReferencePath entries root r).isSome)

def generatedOrder (entries : List Entry) (root : Ref) : List Ref :=
  let candidates := reachableCandidates entries root
  sortSteps (fun a b => decide (generatedRank entries a ≤ generatedRank entries b)) candidates.length candidates

def generateRootWitness (entries : List Entry) (root : Ref) : RootWitness :=
  let order := generatedOrder entries root
  ⟨order,order.map (fun r => (r,(discoverReferencePath entries root r).getD [])),
    order.map (fun r => (r,generatedRank entries r))⟩

theorem generatedOrder_perm (entries : List Entry) (root : Ref) :
    (generatedOrder entries root).Perm (reachableCandidates entries root) := by
  unfold generatedOrder
  rw [sortSteps_eq _ _ _ (Nat.le_refl _)]
  exact List.mergeSort_perm _ _

theorem generatedOrder_sorted (entries : List Entry) (root : Ref) :
    (generatedOrder entries root).Pairwise (fun a b => generatedRank entries a ≤ generatedRank entries b) := by
  have sorted := List.sorted_mergeSort (le:=fun a b => decide (generatedRank entries a ≤ generatedRank entries b))
    (fun a b c ab bc => by simpa using Nat.le_trans (by simpa using ab) (by simpa using bc))
    (fun a b => by simpa using Nat.le_total (generatedRank entries a) (generatedRank entries b)) (reachableCandidates entries root)
  simpa only [generatedOrder,sortSteps_eq _ _ _ (Nat.le_refl _),decide_eq_true_eq] using sorted

theorem generatedOrder_reachable {entries : List Entry} {root r : Ref} (syntaxValid : RootSyntax entries root) :
    r ∈ generatedOrder entries root ↔ ∃ n, Walk entries root r n := by
  rw [(generatedOrder_perm entries root).mem_iff]
  constructor
  · intro member
    have found := (List.mem_filter.mp member).2
    cases selected : discoverReferencePath entries root r with
    | none => simp [selected] at found
    | some steps => exact ⟨steps.length,discoverReferencePath_sound selected⟩
  · rintro ⟨n,walk⟩
    obtain ⟨entry,resolved⟩ := walk_target_resolves walk
    obtain ⟨located,same⟩ := resolve_sound resolved
    obtain ⟨steps,selected⟩ := discoverReferencePath_complete syntaxValid walk
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨entry,located,same⟩,by simp [selected]⟩

private theorem nodup_of_map {α β : Type} {f : α → β} {values : List α} (unique : (values.map f).Nodup) : values.Nodup := by
  induction values with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    exact List.nodup_cons.mpr ⟨(fun member => fresh (List.mem_map.mpr ⟨head,member,rfl⟩)),ih rest⟩

theorem generatedOrder_nodup {entries : List Entry} (unique : UniqueEntries entries) (root : Ref) :
    (generatedOrder entries root).Nodup := by
  have refs : (entries.map entryRef).Nodup := nodup_of_map (f:=Ref.digest) (by simpa only [List.map_map] using unique)
  have filtered : (reachableCandidates entries root).Nodup :=
    List.Pairwise.filter (fun r => (discoverReferencePath entries root r).isSome) refs
  exact (generatedOrder_perm entries root).nodup_iff.mpr filtered

private theorem sorted_rank_index {α : Type} [DecidableEq α] {rank : α → Nat} {values : List α}
    (sorted : values.Pairwise (fun a b => rank a ≤ rank b)) {child parent : α}
    (childMember : child ∈ values) (parentMember : parent ∈ values) (strict : rank child<rank parent) :
    values.idxOf child<values.idxOf parent := by
  induction values with
  | nil => simp at childMember
  | cons head tail ih =>
    obtain ⟨headBound,tailSorted⟩ := List.pairwise_cons.mp sorted
    by_cases childHead : head=child
    · subst child
      have parentDifferent : head ≠ parent := by intro same; subst parent; omega
      simp [List.idxOf_cons,Bool.cond_eq_ite,beq_iff_eq,parentDifferent]
    · have childTail : child ∈ tail := (List.mem_cons.mp childMember).resolve_left (Ne.symm childHead)
      by_cases parentHead : head=parent
      · subst parent
        have opposite := headBound child childTail
        omega
      · have parentTail : parent ∈ tail := (List.mem_cons.mp parentMember).resolve_left (Ne.symm parentHead)
        have smaller := ih tailSorted childTail parentTail
        simpa [List.idxOf_cons,Bool.cond_eq_ite,beq_iff_eq,childHead,parentHead] using Nat.add_lt_add_right smaller 1

private theorem lookup_mapped {α : Type} (values : List Ref) (f : Ref → α) {r : Ref} (member : r ∈ values) :
    lookupWitness (values.map (fun r => (r,f r))) r=some (f r) := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head=r
    · subst r; simp [lookupWitness]
    · have inside := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simpa only [List.map_cons,lookupWitness,if_neg same] using ih inside

theorem generated_height_lookup {entries : List Entry} {root r : Ref} (member : r ∈ generatedOrder entries root) :
    lookupWitness (generateRootWitness entries root).heights r=some (generatedRank entries r) :=
  lookup_mapped _ _ member

theorem generated_height_exact {entries : List Entry} {root r : Ref} (member : r ∈ generatedOrder entries root) :
    height (generateRootWitness entries root) r=generatedRank entries r := by
  simp only [height,generated_height_lookup member,Option.getD_some]

theorem generated_path_exact {entries : List Entry} {root r : Ref} (member : r ∈ generatedOrder entries root) :
    lookupWitness (generateRootWitness entries root).paths r=some ((discoverReferencePath entries root r).getD []) :=
  lookup_mapped _ _ member


theorem rootDag_walk_search {packet : Packet} {selector : RootSelector}
    (valid : RootDag packet selector) {r : Ref} {n : Nat} (walk : Walk packet.objects selector.expected r n) :
    SearchReachable (referencePresent packet.objects) (referenceNeighbors packet.objects) selector.expected r := by
  obtain ⟨entry,resolved⟩ := valid.rootResolved
  obtain ⟨steps,path,length⟩ := walk_to_reference_path valid.referenceSyntax (Walk.refl resolved) walk
  exact ⟨steps,path⟩

theorem rootDag_cardinality_depth {packet : Packet} {selector : RootSelector} (valid : RootDag packet selector) :
    AdmissibleRoot packet selector packet.objects.length := by
  refine ⟨valid,?_⟩
  intro r n walk
  obtain ⟨entry,resolved⟩ := valid.rootResolved
  obtain ⟨steps,path,length⟩ := walk_to_reference_path valid.referenceSyntax (Walk.refl resolved) walk
  have bound := search_acyclic_path_bound (packet.objects.map entryRef) (reference_source_present packet.objects)
    (reference_present_recorded packet.objects) (rootDag_search_acyclic valid) path
  simpa only [List.length_map,length] using bound

theorem generated_node_ok {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) {r : Ref}
    (member : r ∈ generatedOrder packet.objects selector.expected) :
    NodeOK packet.objects (generateRootWitness packet.objects selector.expected) depth r := by
  obtain ⟨n,walk⟩ := (generatedOrder_reachable valid.referenceSyntax).mp member
  have reachable := rootDag_walk_search valid.toRootDag walk
  obtain ⟨parent,resolved⟩ := walk_target_resolves walk
  obtain ⟨children,scanned⟩ := scanRefs_of_well_formed (valid.referenceSyntax r n walk parent resolved)
  have bound : generatedRank packet.objects r<depth :=
    boundedRank_below_depth (rootDag_search_closed valid.toRootDag) (admissible_search_depth valid) reachable packet.objects.length
  unfold NodeOK
  rw [resolved,generated_height_lookup member]
  dsimp only
  rw [scanned]
  dsimp only
  refine ⟨bound,?_⟩
  intro child childLocated
  have facts := scanRefs_sound scanned child childLocated
  have edge : Edge packet.objects r child := ⟨parent,resolved,facts.1,facts.2⟩
  obtain ⟨target,targetResolved⟩ := valid.childrenResolved r n walk child edge
  have childWalk := walk_append walk (Walk.step edge (Walk.refl targetResolved))
  have childMember := (generatedOrder_reachable valid.referenceSyntax).mpr ⟨_,childWalk⟩
  have searchEdge : SearchEdge (referenceNeighbors packet.objects) r child :=
    ⟨children,by simp [referenceNeighbors,resolved,scanned],childLocated⟩
  have strict : generatedRank packet.objects child<generatedRank packet.objects r := by
    have strict := boundedRank_descends (packet.objects.map entryRef) (reference_source_present packet.objects)
      (reference_present_recorded packet.objects) (rootDag_search_closed valid.toRootDag)
      (rootDag_search_acyclic valid.toRootDag) reachable searchEdge
    simpa only [List.length_map,generatedRank] using strict
  refine ⟨childMember,sorted_rank_index (generatedOrder_sorted packet.objects selector.expected) childMember member strict,?_⟩
  simpa only [generated_height_exact childMember] using strict

theorem generated_path_ok {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) {r : Ref}
    (member : r ∈ generatedOrder packet.objects selector.expected) :
    PathOK packet.objects selector.expected (generateRootWitness packet.objects selector.expected) r := by
  obtain ⟨n,walk⟩ := (generatedOrder_reachable valid.referenceSyntax).mp member
  obtain ⟨steps,found⟩ := discoverReferencePath_complete valid.referenceSyntax walk
  unfold PathOK
  rw [generated_path_exact member]
  simpa only [found,Option.getD_some] using discoverReferencePath_follows found

theorem generateRootWitness_conditions {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) :
    RootConditions packet selector (generateRootWitness packet.objects selector.expected) depth := by
  obtain ⟨entry,resolved⟩ := valid.rootResolved
  have rootMember := (generatedOrder_reachable valid.referenceSyntax).mpr ⟨0,Walk.refl resolved⟩
  exact ⟨valid.packetValid,valid.unique,valid.selected,rootMember,generatedOrder_nodup valid.unique selector.expected,
    (fun r member => generated_node_ok valid member),(fun r member => generated_path_ok valid member)⟩

theorem checkRoot_generated {packet : Packet} {selector : RootSelector} {depth : Nat}
    (valid : AdmissibleRoot packet selector depth) :
    checkRoot packet selector (generateRootWitness packet.objects selector.expected) depth=
      some (generatedOrder packet.objects selector.expected) :=
  checkRoot_iff.mpr ⟨generateRootWitness_conditions valid,rfl⟩

theorem every_finite_root_dag_has_checked_witness {packet : Packet} {selector : RootSelector}
    (valid : RootDag packet selector) :
    checkRoot packet selector (generateRootWitness packet.objects selector.expected) packet.objects.length=
      some (generatedOrder packet.objects selector.expected) :=
  checkRoot_generated (rootDag_cardinality_depth valid)


theorem checked_root_admissible {packet : Packet} {selector : RootSelector} {witness : RootWitness} {depth : Nat} {order : List Ref}
    (checked : checkRoot packet selector witness depth=some order) : AdmissibleRoot packet selector depth := by
  obtain ⟨conditions,sameOrder⟩ := checkRoot_iff.mp checked
  obtain ⟨packetValid,unique,selected,rootMember,nodup,nodes,paths⟩ := conditions
  have reached : ∀ r n, Walk packet.objects selector.expected r n → r ∈ witness.order := by
    intro r n walk
    rw [← sameOrder]
    exact (checked_root_reachability checked r).mpr ⟨n,walk⟩
  refine
    { toRootDag :=
        { packetValid := packetValid
          unique := unique
          selected := selected
          rootResolved := (node_resolves_and_depth (nodes _ rootMember)).1
          referenceSyntax := ?_
          childrenResolved := ?_
          acyclic := ?_ }
      withinDepth := ?_ }
  · intro r n walk parent resolved
    have node := nodes r (reached r n walk)
    unfold NodeOK at node
    rw [resolved] at node
    cases heightFound : lookupWitness witness.heights r with
    | none => simp [heightFound] at node
    | some value =>
      cases scanned : scanRefs parent.object.payload with
      | none => simp [heightFound,scanned] at node
      | some children => exact scanRefs_implies_well_formed scanned
  · intro r n walk child edge
    have member := (node_edge_closed (nodes r (reached r n walk)) edge).1
    exact (node_resolves_and_depth (nodes child member)).1
  · intro r n walk cycleLength positive
    exact checked_root_acyclic checked ((checked_root_reachability checked r).mpr ⟨n,walk⟩) positive
  · intro r n walk
    exact checked_root_depth checked walk

theorem generated_witness_iff_admissible (packet : Packet) (selector : RootSelector) (depth : Nat) :
    checkRoot packet selector (generateRootWitness packet.objects selector.expected) depth=
      some (generatedOrder packet.objects selector.expected) ↔ AdmissibleRoot packet selector depth :=
  ⟨checked_root_admissible,checkRoot_generated⟩

theorem admissible_iff_checked_witness (packet : Packet) (selector : RootSelector) (depth : Nat) :
    AdmissibleRoot packet selector depth ↔ ∃ witness order, checkRoot packet selector witness depth=some order :=
  ⟨fun valid => ⟨_,_,checkRoot_generated valid⟩,fun ⟨_,_,checked⟩ => checked_root_admissible checked⟩

theorem finite_root_dag_iff_generated_witness (packet : Packet) (selector : RootSelector) :
    RootDag packet selector ↔ checkRoot packet selector (generateRootWitness packet.objects selector.expected) packet.objects.length=
      some (generatedOrder packet.objects selector.expected) :=
  ⟨every_finite_root_dag_has_checked_witness,fun checked => (checked_root_admissible checked).toRootDag⟩

#print axioms checked_root_admissible
#print axioms generated_witness_iff_admissible
#print axioms admissible_iff_checked_witness
#print axioms finite_root_dag_iff_generated_witness

#print axioms rootDag_walk_search
#print axioms rootDag_cardinality_depth
#print axioms generated_node_ok
#print axioms generated_path_ok
#print axioms generateRootWitness_conditions
#print axioms checkRoot_generated
#print axioms every_finite_root_dag_has_checked_witness

#print axioms rootDag_search_closed
#print axioms rootDag_search_acyclic
#print axioms admissible_search_depth
#print axioms generatedOrder_perm
#print axioms generatedOrder_sorted
#print axioms generatedOrder_reachable
#print axioms generatedOrder_nodup
#print axioms generated_height_lookup
#print axioms generated_height_exact
#print axioms generated_path_exact
end SciCert.Wire.Graph
