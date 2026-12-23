import BoundedPaths
namespace SciCert.Wire.Graph

def maximumRank : List Nat → Nat
  | [] => 0
  | value::tail => max value (maximumRank tail)

theorem maximumRank_member {values : List Nat} {value : Nat} (member : value ∈ values) : value ≤ maximumRank values := by
  induction values with
  | nil => simp at member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same|inside
    · subst value; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih inside) (Nat.le_max_right _ _)

theorem maximumRank_zero_or_member (values : List Nat) : maximumRank values=0 ∨ maximumRank values ∈ values := by
  induction values with
  | nil => exact Or.inl rfl
  | cons head tail ih =>
    by_cases dominant : maximumRank tail ≤ head
    · exact Or.inr (by simp [maximumRank,Nat.max_eq_left dominant])
    · have upper : head ≤ maximumRank tail := by omega
      rcases ih with zero|member
      · exact False.elim (dominant (by omega))
      · exact Or.inr (by simp [maximumRank,Nat.max_eq_right upper,member])

def boundedRank {α : Type} (neighbors : α → Option (List α)) : Nat → α → Nat
  | 0, _ => 0
  | fuel+1, r => match neighbors r with
    | none => 0
    | some children => maximumRank (children.map (fun child => boundedRank neighbors fuel child+1))

def SearchReachable {α : Type} (present : α → Bool) (neighbors : α → Option (List α)) (root r : α) : Prop :=
  ∃ steps, VertexPath (SearchEdge neighbors) (fun r => present r=true) root steps r

def SearchClosed {α : Type} (present : α → Bool) (neighbors : α → Option (List α)) (root : α) : Prop :=
  ∀ r, SearchReachable present neighbors root r → ∀ child, SearchEdge neighbors r child → present child=true

def SearchAcyclic {α : Type} (present : α → Bool) (neighbors : α → Option (List α)) (root : α) : Prop :=
  ∀ r, SearchReachable present neighbors root r → ∀ cycle,
    VertexPath (SearchEdge neighbors) (fun r => present r=true) r cycle r → cycle=[]

def SearchDepth {α : Type} (present : α → Bool) (neighbors : α → Option (List α)) (root : α) (depth : Nat) : Prop :=
  ∀ r steps, VertexPath (SearchEdge neighbors) (fun r => present r=true) root steps r → steps.length<depth

theorem search_edge_reachable {α : Type} {present : α → Bool} {neighbors : α → Option (List α)} {root a b : α}
    (closed : SearchClosed present neighbors root) (source : SearchReachable present neighbors root a)
    (edge : SearchEdge neighbors a b) : SearchReachable present neighbors root b := by
  obtain ⟨before,path⟩ := source
  exact ⟨before++[b],vertexPath_append path (VertexPath.step edge (VertexPath.done (closed a ⟨before,path⟩ b edge)))⟩

theorem boundedRank_path {α : Type} {present : α → Bool} {neighbors : α → Option (List α)} {root : α}
    (closed : SearchClosed present neighbors root) (fuel : Nat) {r : α}
    (reachable : SearchReachable present neighbors root r) :
    ∃ target steps, VertexPath (SearchEdge neighbors) (fun r => present r=true) r steps target ∧ steps.length=boundedRank neighbors fuel r := by
  induction fuel generalizing r with
  | zero =>
    obtain ⟨before,path⟩ := reachable
    have live : present r=true := vertexPath_target_live (live:=fun r => present r=true) path
    exact ⟨r,[],VertexPath.done live,rfl⟩
  | succ fuel ih =>
    obtain ⟨before,path⟩ := reachable
    have live := vertexPath_target_live path
    cases found : neighbors r with
    | none => exact ⟨r,[],VertexPath.done live,by simp [boundedRank,found]⟩
    | some children =>
      rcases maximumRank_zero_or_member (children.map (fun child => boundedRank neighbors fuel child+1)) with zero|member
      · exact ⟨r,[],VertexPath.done live,by simp [boundedRank,found,zero]⟩
      · obtain ⟨child,located,same⟩ := List.mem_map.mp member
        have edge : SearchEdge neighbors r child := ⟨children,found,located⟩
        have childReachable := search_edge_reachable closed ⟨before,path⟩ edge
        obtain ⟨target,steps,childPath,length⟩ := ih childReachable
        exact ⟨target,child::steps,VertexPath.step edge childPath,by simp only [List.length_cons,length,boundedRank,found]; exact same⟩

theorem boundedRank_covers_path {α : Type} {present : α → Bool} {neighbors : α → Option (List α)}
    {fuel : Nat} {start target : α} {steps : List α}
    (path : VertexPath (SearchEdge neighbors) (fun r => present r=true) start steps target)
    (enough : steps.length ≤ fuel) : steps.length ≤ boundedRank neighbors fuel start := by
  induction fuel generalizing start steps with
  | zero => simp only [boundedRank]; omega
  | succ fuel ih =>
    cases path with
    | done live => simp [boundedRank]
    | @step start child target after edge rest =>
      obtain ⟨children,found,member⟩ := edge
      have shorter : after.length ≤ fuel := by simp only [List.length_cons] at enough; omega
      have childBound := ih rest shorter
      have maximumBound := maximumRank_member (List.mem_map.mpr ⟨child,member,rfl⟩ :
        boundedRank neighbors fuel child+1 ∈ children.map (fun next => boundedRank neighbors fuel next+1))
      simp only [boundedRank,found,List.length_cons]
      omega

theorem search_acyclic_path_bound {α : Type} [DecidableEq α] {present : α → Bool} {neighbors : α → Option (List α)}
    {root r : α} {steps : List α} (inventory : List α)
    (sources : ∀ a b, SearchEdge neighbors a b → present a=true)
    (recorded : ∀ a, present a=true → a ∈ inventory)
    (acyclic : SearchAcyclic present neighbors root)
    (path : VertexPath (SearchEdge neighbors) (fun r => present r=true) root steps r) : steps.length+1 ≤ inventory.length := by
  have unique := vertexPath_acyclic_nodup sources path (fun a member cycle loop => by
    obtain ⟨before,prefixPath⟩ := vertexPath_member_prefix sources path member
    exact acyclic a ⟨before,prefixPath⟩ cycle loop)
  simpa using (nodup_subset_length unique (fun a member => vertexPath_nodes_contained sources inventory recorded path member))

theorem boundedRank_below_depth {α : Type} {present : α → Bool} {neighbors : α → Option (List α)} {root r : α} {depth : Nat}
    (closed : SearchClosed present neighbors root) (within : SearchDepth present neighbors root depth)
    (reachable : SearchReachable present neighbors root r) (fuel : Nat) : boundedRank neighbors fuel r<depth := by
  obtain ⟨before,prefixPath⟩ := reachable
  obtain ⟨target,steps,path,length⟩ := boundedRank_path closed fuel ⟨before,prefixPath⟩
  have bound := within target (before++steps) (vertexPath_append prefixPath path)
  simp only [List.length_append,length] at bound
  omega

theorem boundedRank_descends {α : Type} [DecidableEq α] {present : α → Bool} {neighbors : α → Option (List α)} {root a b : α}
    (inventory : List α) (sources : ∀ a b, SearchEdge neighbors a b → present a=true)
    (recorded : ∀ r, present r=true → r ∈ inventory)
    (closed : SearchClosed present neighbors root) (acyclic : SearchAcyclic present neighbors root)
    (reachable : SearchReachable present neighbors root a) (edge : SearchEdge neighbors a b) :
    boundedRank neighbors inventory.length b < boundedRank neighbors inventory.length a := by
  obtain ⟨before,prefixPath⟩ := reachable
  have childReachable := search_edge_reachable closed ⟨before,prefixPath⟩ edge
  obtain ⟨target,steps,path,length⟩ := boundedRank_path closed inventory.length childReachable
  have extended := VertexPath.step edge path
  have whole := vertexPath_append prefixPath extended
  have bound := search_acyclic_path_bound inventory sources recorded acyclic whole
  have enough : (b::steps).length ≤ inventory.length := by
    simp only [List.length_append,List.length_cons] at bound ⊢
    omega
  have lower := boundedRank_covers_path extended enough
  simp only [List.length_cons,length] at lower
  omega


def maximumRankAcc : List Nat → Nat → Nat
  | [], acc => acc
  | value::tail, acc => maximumRankAcc tail (max acc value)

theorem maximumRankAcc_eq (values : List Nat) (acc : Nat) :
    maximumRankAcc values acc=max acc (maximumRank values) := by
  induction values generalizing acc with
  | nil => simp [maximumRankAcc,maximumRank]
  | cons head tail ih => simp [maximumRankAcc,maximumRank,ih,Nat.max_assoc]

def maximumRankFast (values : List Nat) : Nat := maximumRankAcc values 0

theorem maximumRankFast_eq (values : List Nat) : maximumRankFast values=maximumRank values := by
  simp [maximumRankFast,maximumRankAcc_eq]

#print axioms maximumRankAcc_eq
#print axioms maximumRankFast_eq

#print axioms maximumRank_member
#print axioms maximumRank_zero_or_member
#print axioms search_edge_reachable
#print axioms boundedRank_path
#print axioms boundedRank_covers_path
#print axioms search_acyclic_path_bound
#print axioms boundedRank_below_depth
#print axioms boundedRank_descends
end SciCert.Wire.Graph
