import RootGraph
namespace SciCert.Wire.Graph

/- General finite-path facts shared by typed dependency and digest-inventory
   graphs. No scientific or hash-validity meaning is assigned to these vertices. -/
inductive VertexPath {α : Type} (edge : α → α → Prop) (live : α → Prop) : α → List α → α → Prop
  | done {a : α} (present : live a) : VertexPath edge live a [] a
  | step {a b c : α} {tail : List α} (first : edge a b) (rest : VertexPath edge live b tail c) :
      VertexPath edge live a (b::tail) c

theorem vertexPath_source_live {α : Type} {edge : α → α → Prop} {live : α → Prop}
    (sources : ∀ a b, edge a b → live a) {a c : α} {steps : List α}
    (path : VertexPath edge live a steps c) : live a := by
  cases path with
  | done present => exact present
  | step first rest => exact sources _ _ first

theorem vertexPath_target_live {α : Type} {edge : α → α → Prop} {live : α → Prop}
    {a c : α} {steps : List α} (path : VertexPath edge live a steps c) : live c := by
  induction path with
  | done present => exact present
  | step first rest ih => exact ih

theorem vertexPath_append {α : Type} {edge : α → α → Prop} {live : α → Prop}
    {a b c : α} {left right : List α} (first : VertexPath edge live a left b)
    (second : VertexPath edge live b right c) : VertexPath edge live a (left++right) c := by
  induction first with
  | done present => exact second
  | step edge rest ih => exact VertexPath.step edge (ih second)

theorem vertexPath_member_prefix {α : Type} {edge : α → α → Prop} {live : α → Prop}
    (sources : ∀ a b, edge a b → live a) {a c r : α} {steps : List α}
    (path : VertexPath edge live a steps c) (member : r ∈ a::steps) :
    ∃ prefixSteps, VertexPath edge live a prefixSteps r := by
  induction path with
  | @done a present =>
    have same : r=a := by simpa using member
    subst r; exact ⟨[],VertexPath.done present⟩
  | @step a b c tail first rest ih =>
    rcases List.mem_cons.mp member with same|inside
    · subst r; exact ⟨[],VertexPath.done (sources _ _ first)⟩
    · obtain ⟨before,prefixPath⟩ := ih inside
      exact ⟨b::before,VertexPath.step first prefixPath⟩

theorem vertexPath_member_suffix {α : Type} {edge : α → α → Prop} {live : α → Prop}
    {a c r : α} {steps : List α} (path : VertexPath edge live a steps c) (member : r ∈ a::steps) :
    ∃ after, VertexPath edge live r after c ∧ (r::after).Sublist (a::steps) := by
  induction path with
  | @done a present =>
    have same : r=a := by simpa using member
    subst r; exact ⟨[],VertexPath.done present,List.Sublist.refl _⟩
  | @step a b c tail first rest ih =>
    rcases List.mem_cons.mp member with same|inside
    · subst r; exact ⟨b::tail,VertexPath.step first rest,List.Sublist.refl _⟩
    · obtain ⟨after,path,sublist⟩ := ih inside
      exact ⟨after,path,List.Sublist.cons _ sublist⟩

theorem vertexPath_simple {α : Type} [DecidableEq α] {edge : α → α → Prop} {live : α → Prop}
    {a c : α} {steps : List α} (path : VertexPath edge live a steps c) :
    ∃ simpleSteps, VertexPath edge live a simpleSteps c ∧ (a::simpleSteps).Nodup := by
  induction path with
  | done present => exact ⟨[],VertexPath.done present,by simp⟩
  | @step a b c tail first rest ih =>
    obtain ⟨simpleSteps,simplePath,nodup⟩ := ih
    by_cases repeated : a ∈ b::simpleSteps
    · obtain ⟨after,path,sublist⟩ := vertexPath_member_suffix simplePath repeated
      exact ⟨after,path,nodup.sublist sublist⟩
    · exact ⟨b::simpleSteps,VertexPath.step first simplePath,List.nodup_cons.mpr ⟨repeated,nodup⟩⟩

theorem vertexPath_acyclic_nodup {α : Type} {edge : α → α → Prop} {live : α → Prop}
    (sources : ∀ a b, edge a b → live a) {a c : α} {steps : List α}
    (path : VertexPath edge live a steps c)
    (acyclic : ∀ r ∈ a::steps, ∀ cycle, VertexPath edge live r cycle r → cycle=[]) :
    (a::steps).Nodup := by
  induction path with
  | done present => simp
  | @step a b c tail first rest ih =>
    have noRepeat : a ∉ b::tail := by
      intro repeated
      obtain ⟨before,prefixPath⟩ := vertexPath_member_prefix sources rest repeated
      have impossible := acyclic a (by simp) (b::before) (VertexPath.step first prefixPath)
      cases impossible
    exact List.nodup_cons.mpr ⟨noRepeat,ih (fun r member cycle h => acyclic r (by simp [member]) cycle h)⟩

theorem nodup_subset_length {α : Type} [DecidableEq α] {nodes inventory : List α}
    (unique : nodes.Nodup) (contained : ∀ r ∈ nodes, r ∈ inventory) : nodes.length ≤ inventory.length := by
  induction nodes generalizing inventory with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    have present := contained head (by simp)
    have rest : ∀ r ∈ tail, r ∈ inventory.erase head := by
      intro r member
      have different : r ≠ head := by intro same; subst r; exact fresh member
      exact (List.mem_erase_of_ne different).mpr (contained r (by simp [member]))
    have bound := ih unique rest
    have erased := List.length_erase_of_mem present
    simp only [List.length_cons] at *
    have positive : 0 < inventory.length := List.length_pos_iff.mpr (List.ne_nil_of_mem present)
    omega

theorem vertexPath_nodes_contained {α : Type} {edge : α → α → Prop} {live : α → Prop}
    (sources : ∀ a b, edge a b → live a) (inventory : List α)
    (recorded : ∀ r, live r → r ∈ inventory) {a c r : α} {steps : List α}
    (path : VertexPath edge live a steps c) (member : r ∈ a::steps) : r ∈ inventory := by
  obtain ⟨before,prefixPath⟩ := vertexPath_member_prefix sources path member
  exact recorded r (vertexPath_target_live prefixPath)

theorem vertexPath_simple_bound {α : Type} [DecidableEq α] {edge : α → α → Prop} {live : α → Prop}
    (sources : ∀ a b, edge a b → live a) (inventory : List α)
    (recorded : ∀ r, live r → r ∈ inventory) {a c : α} {steps : List α}
    (path : VertexPath edge live a steps c) :
    ∃ simpleSteps, VertexPath edge live a simpleSteps c ∧ simpleSteps.length+1 ≤ inventory.length := by
  obtain ⟨simpleSteps,simplePath,nodup⟩ := vertexPath_simple path
  exact ⟨simpleSteps,simplePath,by simpa using (nodup_subset_length nodup
    (fun r member => vertexPath_nodes_contained sources inventory recorded simplePath member))⟩

#print axioms vertexPath_source_live
#print axioms vertexPath_target_live
#print axioms vertexPath_append
#print axioms vertexPath_member_prefix
#print axioms vertexPath_member_suffix
#print axioms vertexPath_simple
#print axioms vertexPath_acyclic_nodup
#print axioms nodup_subset_length
#print axioms vertexPath_nodes_contained
#print axioms vertexPath_simple_bound
end SciCert.Wire.Graph
