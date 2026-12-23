import TypedPaths
import BoundedRank
namespace SciCert.Wire.Graph

/- Normalize dependency adjacency ONLY. Full source payloads, observation arrays,
   occurrence counts and canonical object preimages remain unchanged. Equality is
   on the complete Ref tuple, so kind/version mismatches cannot be erased. -/
theorem eraseDups_mem {α : Type} [DecidableEq α] (values : List α) (value : α) :
    value ∈ values.eraseDups ↔ value ∈ values := by
  have all : ∀ (fuel : Nat) (values : List α), values.length ≤ fuel → (value ∈ values.eraseDups ↔ value ∈ values) := by
    intro fuel
    induction fuel with
    | zero =>
      intro values bound
      have empty : values=[] := List.length_eq_zero_iff.mp (by omega)
      subst values; simp
    | succ fuel ih =>
      intro values bound
      cases values with
      | nil => simp
      | cons head tail =>
        have filtered : (tail.filter (fun b => !(b==head))).length ≤ fuel := by
          have smaller := List.length_filter_le (fun b => !(b==head)) tail
          simp only [List.length_cons] at bound
          omega
        rw [List.eraseDups_cons,List.mem_cons,ih _ filtered]
        simp only [List.mem_filter,List.mem_cons]
        by_cases same : value=head <;> simp [same]
  exact all values.length values (Nat.le_refl _)

theorem firstPath_filter_none {α : Type} [DecidableEq α] (candidate : α → Option (List α)) (skip : α)
    (absent : candidate skip=none) (values : List α) :
    firstPath candidate (values.filter (fun b => !(b==skip)))=firstPath candidate values := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head=skip
    · subst head; simpa only [List.filter_cons,BEq.rfl,Bool.not_true,Bool.false_eq_true,if_false,firstPath,absent] using ih
    · have different : (head==skip)=false := beq_eq_false_iff_ne.mpr same
      cases chosen : candidate head <;> simp [different,firstPath,chosen,ih]

theorem firstPath_eraseDups {α : Type} [DecidableEq α] (candidate : α → Option (List α)) (values : List α) :
    firstPath candidate values.eraseDups=firstPath candidate values := by
  have all : ∀ (fuel : Nat) (values : List α), values.length ≤ fuel → firstPath candidate values.eraseDups=firstPath candidate values := by
    intro fuel
    induction fuel with
    | zero =>
      intro values bound
      have empty : values=[] := List.length_eq_zero_iff.mp (by omega)
      subst values; rfl
    | succ fuel ih =>
      intro values bound
      cases values with
      | nil => rfl
      | cons head tail =>
        have filtered : (tail.filter (fun b => !(b==head))).length ≤ fuel := by
          have smaller := List.length_filter_le (fun b => !(b==head)) tail
          simp only [List.length_cons] at bound
          omega
        rw [List.eraseDups_cons]
        cases chosen : candidate head with
        | some steps => simp only [firstPath,chosen]
        | none =>
          simp only [firstPath,chosen]
          rw [ih _ filtered]
          exact firstPath_filter_none candidate head chosen tail
  exact all values.length values (Nat.le_refl _)

theorem maximumRank_le {values : List Nat} {upper : Nat} (bound : ∀ n ∈ values, n ≤ upper) : maximumRank values ≤ upper := by
  induction values with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    exact Nat.max_le.mpr ⟨bound head (by simp),ih (fun n member => bound n (by simp [member]))⟩

theorem maximumRank_map_eraseDups {α : Type} [DecidableEq α] (rank : α → Nat) (values : List α) :
    maximumRank (values.eraseDups.map rank)=maximumRank (values.map rank) := by
  apply Nat.le_antisymm
  · apply maximumRank_le
    intro n member
    obtain ⟨value,located,rfl⟩ := List.mem_map.mp member
    exact maximumRank_member (List.mem_map.mpr ⟨value,(eraseDups_mem values value).mp located,rfl⟩)
  · apply maximumRank_le
    intro n member
    obtain ⟨value,located,rfl⟩ := List.mem_map.mp member
    exact maximumRank_member (List.mem_map.mpr ⟨value,(eraseDups_mem values value).mpr located,rfl⟩)

def uniqueAdjacency {α : Type} [DecidableEq α] (neighbors : α → Option (List α)) (r : α) : Option (List α) :=
  (neighbors r).map List.eraseDups

theorem boundedRank_unique_eq {α : Type} [DecidableEq α] (neighbors : α → Option (List α)) (fuel : Nat) (r : α) :
    boundedRank (uniqueAdjacency neighbors) fuel r=boundedRank neighbors fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ fuel ih =>
    simp only [boundedRank,uniqueAdjacency]
    cases found : neighbors r with
    | none => rfl
    | some children =>
      simp only [Option.map_some,ih]
      exact maximumRank_map_eraseDups _ _

theorem findBoundedPath_unique_eq {α : Type} [DecidableEq α] (present : α → Bool) (neighbors : α → Option (List α))
    (fuel : Nat) (start target : α) :
    findBoundedPath present (uniqueAdjacency neighbors) fuel start target=findBoundedPath present neighbors fuel start target := by
  induction fuel generalizing start target with
  | zero => rfl
  | succ fuel ih =>
    simp only [findBoundedPath]
    by_cases done : start=target ∧ present start=true
    · simp only [if_pos done]
    · simp only [if_neg done,uniqueAdjacency]
      cases found : neighbors start with
      | none => rfl
      | some children =>
        simp only [Option.map_some,ih]
        exact firstPath_eraseDups _ _

#print axioms eraseDups_mem
#print axioms firstPath_filter_none
#print axioms firstPath_eraseDups
#print axioms maximumRank_le
#print axioms maximumRank_map_eraseDups
#print axioms boundedRank_unique_eq
#print axioms findBoundedPath_unique_eq
end SciCert.Wire.Graph
