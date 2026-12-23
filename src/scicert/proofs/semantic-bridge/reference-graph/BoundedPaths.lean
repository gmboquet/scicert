import FinitePaths
namespace SciCert.Wire.Graph

/-- Actual computed adjacency, with target existence checked at the path end. -/
def SearchEdge {α : Type} (neighbors : α → Option (List α)) (a b : α) : Prop :=
  ∃ children, neighbors a=some children ∧ b ∈ children

def firstPath {α : Type} (candidate : α → Option (List α)) : List α → Option (List α)
  | [] => none
  | child::tail => match candidate child with
    | some steps => some (child::steps)
    | none => firstPath candidate tail

theorem firstPath_sound {α : Type} {candidate : α → Option (List α)} {children steps : List α}
    (found : firstPath candidate children=some steps) :
    ∃ child ∈ children, ∃ after, candidate child=some after ∧ steps=child::after := by
  induction children with
  | nil => cases found
  | cons child tail ih =>
    cases chosen : candidate child with
    | none =>
      have rest : firstPath candidate tail=some steps := by simpa only [firstPath,chosen] using found
      obtain ⟨next,member,after,picked,same⟩ := ih rest
      exact ⟨next,by simp [member],after,picked,same⟩
    | some after =>
      have same : child::after=steps := by simpa only [firstPath,chosen,Option.some.injEq] using found
      exact ⟨child,by simp,after,chosen,same.symm⟩

theorem firstPath_complete {α : Type} {candidate : α → Option (List α)} {children : List α}
    {child : α} (member : child ∈ children) {after : List α} (chosen : candidate child=some after) :
    ∃ steps, firstPath candidate children=some steps := by
  induction children with
  | nil => simp at member
  | cons head tail ih =>
    cases first : candidate head with
    | some steps => exact ⟨head::steps,by simp only [firstPath,first]⟩
    | none =>
      rcases List.mem_cons.mp member with same|inside
      · subst child; rw [first] at chosen; cases chosen
      · obtain ⟨steps,rest⟩ := ih inside
        exact ⟨steps,by simpa only [firstPath,first] using rest⟩

def findBoundedPath {α : Type} [DecidableEq α] (present : α → Bool)
    (neighbors : α → Option (List α)) : Nat → α → α → Option (List α)
  | 0, start, target => if start=target ∧ present start=true then some [] else none
  | fuel+1, start, target =>
    if start=target ∧ present start=true then some [] else
    match neighbors start with
    | none => none
    | some children => firstPath (fun child => findBoundedPath present neighbors fuel child target) children

theorem findBoundedPath_sound {α : Type} [DecidableEq α] (present : α → Bool)
    (neighbors : α → Option (List α)) {fuel : Nat} {start target : α} {steps : List α}
    (found : findBoundedPath present neighbors fuel start target=some steps) :
    VertexPath (SearchEdge neighbors) (fun r => present r=true) start steps target := by
  induction fuel generalizing start steps with
  | zero =>
    by_cases done : start=target ∧ present start=true
    · have same : ([] : List α)=steps := by simpa only [findBoundedPath,if_pos done,Option.some.injEq] using found
      subst steps; obtain ⟨rfl,live⟩ := done; exact VertexPath.done live
    · simp only [findBoundedPath,if_neg done,reduceCtorEq] at found
  | succ fuel ih =>
    by_cases done : start=target ∧ present start=true
    · have same : ([] : List α)=steps := by simpa only [findBoundedPath,if_pos done,Option.some.injEq] using found
      subst steps; obtain ⟨rfl,live⟩ := done; exact VertexPath.done live
    · cases children : neighbors start with
      | none => simp only [findBoundedPath,if_neg done,children,reduceCtorEq] at found
      | some values =>
        have picked : firstPath (fun child => findBoundedPath present neighbors fuel child target) values=some steps := by
          simpa only [findBoundedPath,if_neg done,children] using found
        obtain ⟨child,member,after,childPath,rfl⟩ := firstPath_sound picked
        exact VertexPath.step ⟨values,children,member⟩ (ih childPath)

theorem findBoundedPath_complete_bounded {α : Type} [DecidableEq α] (present : α → Bool)
    (neighbors : α → Option (List α)) {fuel : Nat} {start target : α} {steps : List α}
    (path : VertexPath (SearchEdge neighbors) (fun r => present r=true) start steps target)
    (enough : steps.length ≤ fuel) : ∃ found, findBoundedPath present neighbors fuel start target=some found := by
  induction fuel generalizing start steps with
  | zero =>
    have empty : steps=[] := List.length_eq_zero_iff.mp (by omega)
    subst steps
    cases path with
    | done live => exact ⟨[],by simp only [findBoundedPath,live,and_self,if_true]⟩
  | succ fuel ih =>
    by_cases done : start=target ∧ present start=true
    · exact ⟨[],by simp only [findBoundedPath,if_pos done]⟩
    · cases path with
      | done live => exact False.elim (done ⟨rfl,live⟩)
      | @step start child target after edge rest =>
        obtain ⟨children,neighborsFound,member⟩ := edge
        have shorter : after.length ≤ fuel := by simp only [List.length_cons] at enough; omega
        obtain ⟨found,inner⟩ := ih rest shorter
        obtain ⟨result,picked⟩ := firstPath_complete (candidate:=fun child => findBoundedPath present neighbors fuel child target) member inner
        exact ⟨result,by simpa only [findBoundedPath,if_neg done,neighborsFound] using picked⟩

theorem findBoundedPath_complete_finite {α : Type} [DecidableEq α] (present : α → Bool)
    (neighbors : α → Option (List α)) (inventory : List α)
    (sources : ∀ a b, SearchEdge neighbors a b → present a=true)
    (recorded : ∀ r, present r=true → r ∈ inventory) {start target : α} {steps : List α}
    (path : VertexPath (SearchEdge neighbors) (fun r => present r=true) start steps target) :
    ∃ found, findBoundedPath present neighbors inventory.length start target=some found := by
  obtain ⟨simpleSteps,simplePath,bound⟩ := vertexPath_simple_bound sources inventory recorded path
  exact findBoundedPath_complete_bounded present neighbors simplePath (by omega)

#print axioms firstPath_sound
#print axioms firstPath_complete
#print axioms findBoundedPath_sound
#print axioms findBoundedPath_complete_bounded
#print axioms findBoundedPath_complete_finite
end SciCert.Wire.Graph
