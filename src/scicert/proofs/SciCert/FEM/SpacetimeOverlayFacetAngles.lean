import SciCert.FEM.SpacetimeOverlayFacetRoster

/-! The runtime anchor is the first vertex in the strict sheared order.
All other vertices are to its right, and the consecutive supporting
edges make their ray slopes strictly increasing. -/
namespace SciCert.FEM.SpacetimeOverlayFacetAngles

open Set
open SciCert.FEM.SpacetimeOverlay
  (Point Plane facetHull facetVertexLE feasibleVertices facetVertices facetVertices_nodup mem_facetVertices)
open SciCert.FEM.SpacetimeOverlayGeometry (Position position regionOfPlanes)
open SciCert.FEM.SpacetimeOverlayVertices (onPlane onPlane_position feasibleVertices_eq_extremePoints)
open SciCert.FEM.SpacetimeOverlayBoundary (onPlane_convex)
open SciCert.FEM.SpacetimeOverlayChains (facet_chain_shear)
open SciCert.FEM.SpacetimeOverlayChainSupport (facet_runtime_boundary_support)
open SciCert.FEM.SpacetimeOverlayFacetCoordinates
  (facetCoordinates facetCoordinates_position facetCoordinates_injOn_plane planarTurn planarTurn_position
    planarTurn_cycle planarTurn_swap_last planarTurn_on_segment segment_has_level planarTurn_vertical)
open SciCert.FEM.SpacetimeOverlayFacetRoster
  (vertexHull position_mem_vertexHull facet_runtime_roster planarTurn_nonneg_on_vertexHull)

noncomputable section

def anchorSlope (anchor p : ℝ × ℝ) : ℝ :=
  (p.2 - anchor.2) / (p.1 - anchor.1)

theorem anchorSlope_le_iff {anchor a b : ℝ × ℝ} (eastA : anchor.1 < a.1) (eastB : anchor.1 < b.1) :
    anchorSlope anchor a ≤ anchorSlope anchor b ↔ 0 ≤ planarTurn anchor a b := by
  unfold anchorSlope planarTurn
  rw [div_le_div_iff₀ (sub_pos.mpr eastA) (sub_pos.mpr eastB), sub_nonneg,
    mul_comm (b.2 - anchor.2) (a.1 - anchor.1)]

theorem anchorSlope_lt_iff {anchor a b : ℝ × ℝ} (eastA : anchor.1 < a.1) (eastB : anchor.1 < b.1) :
    anchorSlope anchor a < anchorSlope anchor b ↔ 0 < planarTurn anchor a b := by
  unfold anchorSlope planarTurn
  rw [div_lt_div_iff₀ (sub_pos.mpr eastA) (sub_pos.mpr eastB), sub_pos,
    mul_comm (b.2 - anchor.2) (a.1 - anchor.1)]

private theorem distinct_levels (level : Point → ℝ) {rows : List Point}
    (order : rows.Pairwise fun a b => level a < level b) :
    Set.InjOn level {p | p ∈ rows} := by
  induction rows with
  | nil => simp [Set.InjOn]
  | cons first rest ih =>
    obtain ⟨beforeRest, sortedRest⟩ := List.pairwise_cons.mp order
    intro a aUsed b bUsed same
    rcases List.mem_cons.mp aUsed with rfl | aLater <;> rcases List.mem_cons.mp bUsed with rfl | bLater
    · rfl
    · exact ((beforeRest b bLater).ne same).elim
    · exact ((beforeRest a aLater).ne same.symm).elim
    · exact ih sortedRest aLater bLater same

private theorem increasing_tight_turn_ne {planes : List Plane} {plane : Plane}
    (amount : ℚ) (normal : plane.normal ≠ ⟨0, 0, 0⟩) {a b c : Point}
    (aIn : a ∈ facetVertices (feasibleVertices planes) plane)
    (bIn : b ∈ facetVertices (feasibleVertices planes) plane)
    (cIn : c ∈ facetVertices (feasibleVertices planes) plane) :
    let projectPosition := facetCoordinates plane.normal amount
    let pa := projectPosition (position a)
    let pb := projectPosition (position b)
    let pc := projectPosition (position c)
    pa.1 < pb.1 → pb.1 < pc.1 → planarTurn pa pb pc ≠ 0 := by
  let coordinates := facetCoordinates plane.normal amount
  let level := (LinearMap.fst ℝ ℝ ℝ).comp coordinates
  let pa := coordinates (position a)
  let pb := coordinates (position b)
  let pc := coordinates (position c)
  change pa.1 < pb.1 → pb.1 < pc.1 → planarTurn pa pb pc ≠ 0
  intro ab bc collinear
  obtain ⟨q, onChord, sameLevel⟩ :=
    segment_has_level level (a := position a) (b := position c) (value := pb.1) ab.le bc.le
  have onLine : planarTurn pa pc pb = 0 := by rw [planarTurn_swap_last, collinear, neg_zero]
  have paPc := ab.trans bc
  have zero := planarTurn_vertical (p := pb) (q := coordinates q)
    sameLevel.symm (planarTurn_on_segment coordinates onChord)
  change planarTurn pa pc pb = (pc.1 - pa.1) * (pb.2 - (coordinates q).2) at zero
  rw [onLine] at zero
  have sameHeight : (coordinates q).2 = pb.2 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp zero.symm).resolve_left (sub_pos.mpr paPc).ne')).symm
  have tight (p : Point) (used : p ∈ facetVertices (feasibleVertices planes) plane) :
      onPlane plane (position p) := (onPlane_position plane p).mpr (mem_facetVertices.mp used).2
  have qTight := (onPlane_convex plane).segment_subset (tight a aIn) (tight c cIn) onChord
  have same := facetCoordinates_injOn_plane amount normal qTight (tight b bIn) (Prod.ext sameLevel sameHeight)
  have aNe : position a ≠ position b := by
    intro equal
    exact ab.ne (congrArg (fun p => (coordinates p).1) equal)
  have cNe : position c ≠ position b := by
    intro equal
    exact bc.ne (congrArg (fun p => (coordinates p).1) equal.symm)
  have inside : position b ∈ openSegment ℝ (position a) (position c) :=
    mem_openSegment_of_ne_left_right aNe cNe (same ▸ onChord)
  have extreme (p : Point) (used : p ∈ facetVertices (feasibleVertices planes) plane) :
      position p ∈ (regionOfPlanes planes).extremePoints ℝ := by
    rw [← feasibleVertices_eq_extremePoints]
    exact ⟨p, (mem_facetVertices.mp used).1, rfl⟩
  have mustEqual := (mem_extremePoints_iff_left.mp (extreme b bIn)).2
  exact aNe (mustEqual _ (extreme a aIn).1 _ (extreme c cIn).1 inside)

theorem facet_runtime_angular_order (planes : List Plane) (plane : Plane)
    (normal : plane.normal ≠ ⟨0, 0, 0⟩) (enough : 3 ≤ (facetVertices (feasibleVertices planes) plane).length) :
    let vertices := facetVertices (feasibleVertices planes) plane
    ∃ (amount : ℚ) (anchor : Point) (tail : List Point),
      let coordinates := facetCoordinates plane.normal amount
      let base := coordinates (position anchor)
      facetHull plane.normal vertices = anchor :: tail ∧ 2 ≤ tail.length ∧
      (∀ p ∈ tail, base.1 < (coordinates (position p)).1) ∧
      (tail.Pairwise fun a b =>
        anchorSlope base (coordinates (position a)) < anchorSlope base (coordinates (position b))) ∧
      (((anchor :: tail) ++ [anchor]).IsChain fun a b => ∀ q ∈ vertexHull (anchor :: tail),
        0 ≤ planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates q)) := by
  let vertices := facetVertices (feasibleVertices planes) plane
  let rows := vertices.mergeSort (facetVertexLE plane.normal)
  have two : 2 ≤ vertices.length := le_trans (by decide) enough
  obtain ⟨anchor, sortedAnchor, cycleAnchor, closed⟩ := facet_runtime_boundary_support planes plane normal two
  obtain ⟨tail, cycle⟩ := List.head?_eq_some_iff.mp cycleAnchor
  have hullPermutation : (anchor :: tail).Perm vertices :=
    cycle ▸ facet_runtime_roster planes plane normal two
  have unique : (anchor :: tail).Nodup := hullPermutation.nodup_iff.mpr (facetVertices_nodup planes plane)
  have ⟨notAnchor, uniqueTail⟩ := List.nodup_cons.mp unique
  have tailSize : 2 ≤ tail.length := by
    have size := hullPermutation.length_eq
    simp only [List.length_cons] at size
    change 3 ≤ vertices.length at enough
    omega
  have anchorUsed : anchor ∈ vertices := hullPermutation.mem_iff.mp List.mem_cons_self
  have vertex (p : Point) (used : p ∈ tail) : p ∈ vertices :=
    hullPermutation.mem_iff.mp (List.mem_cons_of_mem _ used)
  have row (p : Point) (used : p ∈ tail) : p ∈ rows := List.mem_mergeSort.mpr (vertex p used)
  obtain ⟨amount, order⟩ := facet_chain_shear planes plane normal
  let coordinates := facetCoordinates plane.normal amount
  let level := fun p : Point => (coordinates (position p)).1
  let base := coordinates (position anchor)
  have sorted : rows.Pairwise fun a b => level a < level b := by
    refine List.Pairwise.imp ?_ order
    intro a b ordered
    simp only [level, coordinates, facetCoordinates_position]
    exact_mod_cast ordered
  have east (p : Point) (used : p ∈ tail) : base.1 < (coordinates (position p)).1 := by
    obtain ⟨rest, start⟩ := List.head?_eq_some_iff.mp sortedAnchor
    have startRows : rows = anchor :: rest := start
    have after : p ∈ rest := by
      have found := row p used
      rw [startRows] at found
      exact (List.mem_cons.mp found).resolve_left (fun equal => notAnchor (equal ▸ used))
    rw [startRows] at sorted
    exact (List.pairwise_cons.mp sorted).1 p after
  have realClosed : ((anchor :: tail) ++ [anchor]).IsChain fun a b => ∀ q ∈ vertexHull (anchor :: tail),
      0 ≤ planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates q) := by
    rw [cycle] at closed
    refine List.IsChain.imp ?_ closed
    intro a b support q qIn
    refine planarTurn_nonneg_on_vertexHull coordinates a b (fun p used => ?_) qIn
    simp only [coordinates, planarTurn_position]
    exact_mod_cast support p (hullPermutation.mem_iff.mp used)
  have realEdges := (List.IsChain.left_of_append realClosed).tail
  have adjacent : tail.IsChain fun a b =>
      anchorSlope base (coordinates (position a)) < anchorSlope base (coordinates (position b)) := by
    apply List.isChain_iff_getElem.mpr
    intro i next
    let a := tail[i]'(by omega)
    let b := tail[i + 1]'next
    have aIn : a ∈ tail := List.getElem_mem (by omega)
    have bIn : b ∈ tail := List.getElem_mem next
    have different : a ≠ b := (List.pairwise_iff_getElem.mp uniqueTail) i (i + 1) (by omega) next (by omega)
    have abLevels : level a ≠ level b := fun equal =>
      different (distinct_levels level sorted (row a aIn) (row b bIn) equal)
    have strict : planarTurn base (coordinates (position a)) (coordinates (position b)) ≠ 0 := by
      intro zero
      rcases lt_or_gt_of_ne abLevels with ab | ba
      · exact increasing_tight_turn_ne amount normal anchorUsed (vertex a aIn) (vertex b bIn)
          (east a aIn) ab zero
      · have reverseZero : planarTurn base (coordinates (position b)) (coordinates (position a)) = 0 := by
          rw [planarTurn_swap_last, zero, neg_zero]
        exact increasing_tight_turn_ne amount normal anchorUsed (vertex b bIn) (vertex a aIn)
          (east b bIn) ba reverseZero
    have support := List.IsChain.getElem realEdges i next (position anchor) (position_mem_vertexHull List.mem_cons_self)
    rw [planarTurn_cycle] at support
    exact (anchorSlope_lt_iff (east a aIn) (east b bIn)).mpr (lt_of_le_of_ne support (Ne.symm strict))
  let increasing := fun a b : Point =>
    anchorSlope base (coordinates (position a)) < anchorSlope base (coordinates (position b))
  letI : Trans increasing increasing increasing := ⟨fun left right => left.trans right⟩
  exact ⟨amount, anchor, tail, cycle, tailSize, east, List.IsChain.pairwise (R := increasing) adjacent, realClosed⟩

end

#print axioms anchorSlope_le_iff
#print axioms anchorSlope_lt_iff
#print axioms facet_runtime_angular_order

end SciCert.FEM.SpacetimeOverlayFacetAngles
