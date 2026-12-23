import ReferenceBinding
namespace SciCert.Wire.Graph

/-- Independent typed dependency edge in the decoded payload, not a producer's
    adjacency list. Target existence is established by a complete Walk. -/
def Edge (entries : List Entry) (a b : Ref) : Prop :=
  ∃ parent, resolve entries a=some parent ∧ ReferenceNode parent.object.payload (refValue b) ∧ RefValid b

inductive Walk (entries : List Entry) : Ref → Ref → Nat → Prop
  | refl {r : Ref} {entry : Entry} (resolved : resolve entries r=some entry) : Walk entries r r 0
  | step {a b c : Ref} {n : Nat} (edge : Edge entries a b) (tail : Walk entries b c n) : Walk entries a c (n+1)

def followPath (entries : List Entry) (start : Ref) : List Ref → Option Ref
  | [] => match resolve entries start with | none => none | some _ => some start
  | next::tail => do
    let parent ← resolve entries start
    let refs ← scanRefs parent.object.payload
    if next ∈ refs then followPath entries next tail else none

theorem followPath_sound {entries : List Entry} {start target : Ref} {path : List Ref}
    (h : followPath entries start path=some target) : Walk entries start target path.length := by
  induction path generalizing start target with
  | nil =>
    cases found : resolve entries start with
    | none => simp [followPath,found] at h
    | some entry =>
      have same : start=target := by simpa [followPath,found] using h
      subst target; exact Walk.refl found
  | cons next tail ih =>
    cases parent : resolve entries start with
    | none => simp [followPath,parent] at h
    | some entry =>
      cases refs : scanRefs entry.object.payload with
      | none => simp [followPath,parent,refs] at h
      | some values =>
        by_cases member : next ∈ values
        · have rest : followPath entries next tail=some target := by simpa [followPath,parent,refs,member] using h
          have found := scanRefs_sound refs next member
          exact Walk.step ⟨entry,parent,found.1,found.2⟩ (ih rest)
        · simp [followPath,parent,refs,member] at h

structure RootWitness where
  order : List Ref
  paths : List (Ref × List Ref)
  heights : List (Ref × Nat)
  deriving Repr, DecidableEq

def lookupWitness {α : Type} : List (Ref × α) → Ref → Option α
  | [], _ => none
  | (key,value)::tail, ref => if key=ref then some value else lookupWitness tail ref

def height (w : RootWitness) (r : Ref) : Nat := (lookupWitness w.heights r).getD 0

def NodeOK (entries : List Entry) (w : RootWitness) (maxDepth : Nat) (r : Ref) : Prop :=
  match resolve entries r,lookupWitness w.heights r with
  | some entry,some depth =>
    depth < maxDepth ∧ match scanRefs entry.object.payload with
    | none => False
    | some refs => ∀ child ∈ refs,
      child ∈ w.order ∧ w.order.idxOf child < w.order.idxOf r ∧ height w child < depth
  | _,_ => False

instance (entries : List Entry) (w : RootWitness) (depth : Nat) (r : Ref) : Decidable (NodeOK entries w depth r) := by
  unfold NodeOK
  cases resolve entries r <;> cases lookupWitness w.heights r
  all_goals try infer_instance
  case some.some entry n =>
    dsimp only
    cases scanRefs entry.object.payload <;> dsimp only <;> infer_instance

def PathOK (entries : List Entry) (root : Ref) (w : RootWitness) (r : Ref) : Prop :=
  match lookupWitness w.paths r with
  | none => False
  | some path => followPath entries root path=some r

instance (entries : List Entry) (root : Ref) (w : RootWitness) (r : Ref) : Decidable (PathOK entries root w r) := by
  unfold PathOK
  cases lookupWitness w.paths r <;> infer_instance

def RootConditions (p : Packet) (selector : RootSelector) (w : RootWitness) (maxDepth : Nat) : Prop :=
  PacketValid p ∧ UniqueEntries p.objects ∧ selectRoot p selector=some selector.expected ∧
  selector.expected ∈ w.order ∧ w.order.Nodup ∧
  (∀ r ∈ w.order, NodeOK p.objects w maxDepth r) ∧
  (∀ r ∈ w.order, PathOK p.objects selector.expected w r)

instance (p : Packet) (selector : RootSelector) (w : RootWitness) (depth : Nat) : Decidable (RootConditions p selector w depth) := by
  unfold RootConditions
  infer_instance

def checkRoot (p : Packet) (selector : RootSelector) (w : RootWitness) (maxDepth : Nat := 4096) : Option (List Ref) :=
  if RootConditions p selector w maxDepth then some w.order else none

theorem checkRoot_iff {p : Packet} {selector : RootSelector} {w : RootWitness} {depth : Nat} {order : List Ref} :
    checkRoot p selector w depth=some order ↔ RootConditions p selector w depth ∧ order=w.order := by
  unfold checkRoot
  by_cases conditions : RootConditions p selector w depth <;> simp [conditions,eq_comm]

theorem node_resolves_and_depth {entries : List Entry} {w : RootWitness} {depth : Nat} {r : Ref}
    (valid : NodeOK entries w depth r) : (∃ entry, resolve entries r=some entry) ∧ height w r<depth := by
  unfold NodeOK at valid
  cases resolved : resolve entries r with
  | none => simp [resolved] at valid
  | some entry =>
    cases found : lookupWitness w.heights r with
    | none => simp [resolved,found] at valid
    | some n =>
      have upper : n<depth := by
        simp only [resolved,found] at valid
        exact valid.1
      exact ⟨⟨entry,rfl⟩,by simpa [height,found] using upper⟩

theorem node_edge_closed {entries : List Entry} {w : RootWitness} {depth : Nat} {a b : Ref}
    (valid : NodeOK entries w depth a) (edge : Edge entries a b) :
    b ∈ w.order ∧ w.order.idxOf b < w.order.idxOf a ∧ height w b < height w a := by
  obtain ⟨parent,resolved,occurs,allowed⟩ := edge
  unfold NodeOK at valid
  rw [resolved] at valid
  cases foundHeight : lookupWitness w.heights a with
  | none => simp [foundHeight] at valid
  | some n =>
    cases foundRefs : scanRefs parent.object.payload with
    | none => simp [foundHeight,foundRefs] at valid
    | some refs =>
      have all : ∀ child ∈ refs, child ∈ w.order ∧ w.order.idxOf child < w.order.idxOf a ∧ height w child<n := by
        simp only [foundHeight,foundRefs] at valid
        exact valid.2
      obtain ⟨actual,member,same,allowedChild⟩ := scanRefs_complete foundRefs (refValue b) occurs
      have equal : b=actual := refValue_injective same
      subst actual
      have facts := all b member
      simpa [height,foundHeight] using facts

theorem walk_closed_and_bounded {entries : List Entry} {w : RootWitness} {depth : Nat}
    (nodes : ∀ r ∈ w.order, NodeOK entries w depth r) {a b : Ref} {n : Nat}
    (walk : Walk entries a b n) (source : a ∈ w.order) : b ∈ w.order ∧ height w b+n ≤ height w a := by
  induction walk with
  | refl resolved => exact ⟨source,by omega⟩
  | step edge tail ih =>
    obtain ⟨via,position,bound⟩ := node_edge_closed (nodes _ source) edge
    obtain ⟨target,length⟩ := ih via
    exact ⟨target,by omega⟩

theorem checked_root_reachability {p : Packet} {selector : RootSelector} {w : RootWitness}
    {depth : Nat} {order : List Ref} (checked : checkRoot p selector w depth=some order) (r : Ref) :
    r ∈ order ↔ ∃ n, Walk p.objects selector.expected r n := by
  obtain ⟨⟨valid,unique,selected,rootMember,nodup,nodes,paths⟩,rfl⟩ := checkRoot_iff.mp checked
  constructor
  · intro member
    have path := paths r member
    unfold PathOK at path
    cases found : lookupWitness w.paths r with
    | none => simp [found] at path
    | some steps =>
      have followed : followPath p.objects selector.expected steps=some r := by simpa only [found] using path
      exact ⟨steps.length,followPath_sound followed⟩
  · rintro ⟨n,walk⟩
    exact (walk_closed_and_bounded nodes walk rootMember).1

theorem checked_root_acyclic {p : Packet} {selector : RootSelector} {w : RootWitness}
    {depth : Nat} {order : List Ref} (checked : checkRoot p selector w depth=some order)
    {r : Ref} (member : r ∈ order) {n : Nat} (positive : 0<n) : ¬ Walk p.objects r r n := by
  intro cycle
  obtain ⟨⟨valid,unique,selected,rootMember,nodup,nodes,paths⟩,rfl⟩ := checkRoot_iff.mp checked
  have bound := (walk_closed_and_bounded nodes cycle member).2
  omega

theorem checked_root_selector {p : Packet} {selector : RootSelector} {w : RootWitness}
    {depth : Nat} {order : List Ref} (checked : checkRoot p selector w depth=some order) :
    p.roots[selector.index]?=some selector.expected :=
  (selectRoot_iff.mp (checkRoot_iff.mp checked).1.2.2.1).1

theorem checked_root_depth {p : Packet} {selector : RootSelector} {w : RootWitness}
    {depth : Nat} {order : List Ref} (checked : checkRoot p selector w depth=some order)
    {r : Ref} {n : Nat} (walk : Walk p.objects selector.expected r n) : n+1 ≤ depth := by
  obtain ⟨⟨valid,unique,selected,rootMember,nodup,nodes,paths⟩,rfl⟩ := checkRoot_iff.mp checked
  have bound := (walk_closed_and_bounded nodes walk rootMember).2
  have upper := (node_resolves_and_depth (nodes _ rootMember)).2
  omega

#print axioms followPath_sound
#print axioms checkRoot_iff
#print axioms node_resolves_and_depth
#print axioms node_edge_closed
#print axioms walk_closed_and_bounded
#print axioms checked_root_reachability
#print axioms checked_root_acyclic
#print axioms checked_root_selector
#print axioms checked_root_depth
end SciCert.Wire.Graph
