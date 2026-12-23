import SciCert.FEM.SpacetimeOverlayPlanarTriangle

/-! The actual fixed-anchor fan triangulates each retained supporting
face. The exact edge order chooses the triangle for a ray and confines
each pairwise overlap to a segment from the common anchor. -/
namespace SciCert.FEM.SpacetimeOverlayFacetFanProof

open Set MeasureTheory
open scoped ENNReal
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron ClippedFacet FanSimplex facets facets_spec feasibleVertices facetVertices
    facetFan facetFan_getElem facetFan_length_cons facetFan_vertices mem_facetVertices tetrahedron? intersectionVolume)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position position_zero regionOfPlanes regionOfPlanes_append tetrahedronRegion tetrahedron_planes_nonzero)
open SciCert.FEM.SpacetimeOverlayVertices (onPlane onPlane_position)
open SciCert.FEM.SpacetimeOverlayBoundary (onPlane_convex)
open SciCert.FEM.SpacetimeOverlayVolume (tetrahedronRegion_compact)
open SciCert.FEM.SpacetimeOverlayFan (IntersectionFanPartition intersection_volume_of_fan_partition)
open SciCert.FEM.SpacetimeOverlayTriangulation
  (FacetTriangulation triangleRegion intersectionFanPartition_of_facet_triangulations)
open SciCert.FEM.SpacetimeOverlayChainSupport (distinct_endpoints)
open SciCert.FEM.SpacetimeOverlayFacetCoordinates
  (facetCoordinates facetCoordinates_injOn_plane planarTurn planarTurn_cycle planarTurn_swap_last)
open SciCert.FEM.SpacetimeOverlayFacetRoster
  (vertexHull position_mem_vertexHull tight_of_vertexHull adjacent_level_bracket facet_runtime_roster retained_facet_hull_eq)
open SciCert.FEM.SpacetimeOverlayFacetAngles
  (anchorSlope anchorSlope_le_iff anchorSlope_lt_iff facet_runtime_angular_order)
open SciCert.FEM.SpacetimeOverlayPlanarTriangle (mem_triangle_of_turns triangle_ray_bounds triangle_on_upper_ray)

noncomputable section

private theorem east_of_anchor_of_mem_hull (coordinates : Position →ₗ[ℝ] ℝ × ℝ)
    {anchor : Point} {tail : List Point} (hasTail : tail ≠ [])
    (east : ∀ v ∈ tail, (coordinates (position anchor)).1 < (coordinates (position v)).1)
    {p : Position} (inside : p ∈ vertexHull (anchor :: tail)) (offAnchor : p ≠ position anchor) :
    (coordinates (position anchor)).1 < (coordinates p).1 := by
  have roster : {v : Point | v ∈ anchor :: tail} = insert anchor {v : Point | v ∈ tail} := by
    ext v
    simp only [Set.mem_setOf_eq, List.mem_cons, Set.mem_insert_iff]
  have nonempty : (position '' {v : Point | v ∈ tail}).Nonempty :=
    ⟨position (tail.head hasTail), tail.head hasTail, List.head_mem hasTail, rfl⟩
  rw [vertexHull, roster, Set.image_insert_eq, convexHull_insert nonempty, convexJoin_singleton_left] at inside
  obtain ⟨q, qIn, along⟩ := Set.mem_iUnion₂.mp inside
  let level := (LinearMap.fst ℝ ℝ ℝ).comp coordinates
  have qEast : (coordinates (position anchor)).1 < (coordinates q).1 := by
    have convex : Convex ℝ (level ⁻¹' Ioi ((coordinates (position anchor)).1)) :=
      (convex_Ioi (𝕜 := ℝ) _).linear_preimage level
    have included : position '' {v : Point | v ∈ tail} ⊆ level ⁻¹' Ioi ((coordinates (position anchor)).1) := by
      rintro _ ⟨v, used, rfl⟩
      exact east v used
    exact convexHull_min included convex qIn
  obtain ⟨s, t, _, nonnegativeT, total, combination⟩ := along
  have positiveT : 0 < t := by
    by_contra! nonpositive
    have tZero : t = 0 := le_antisymm nonpositive nonnegativeT
    have sOne : s = 1 := by linarith only [total, tZero]
    exact offAnchor (by simpa only [tZero, sOne, one_smul, zero_smul, add_zero] using combination.symm)
  rw [← combination, show s = 1 - t by linarith only [total]]
  simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  have increase := mul_pos positiveT (sub_pos.mpr qEast)
  nlinarith only [increase]

private theorem triangle_subset_roster_hull {center anchor : Point} {tail : List Point} {piece : FanSimplex}
    (used : piece ∈ facetFan center (anchor :: tail)) : triangleRegion piece ⊆ vertexHull (anchor :: tail) := by
  obtain ⟨base, first, second, _⟩ := facetFan_vertices used
  unfold triangleRegion vertexHull
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro p listed
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at listed
  rcases listed with rfl | rfl | rfl
  · exact position_mem_vertexHull base
  · exact position_mem_vertexHull first
  · exact position_mem_vertexHull second

private theorem adjacent_fan_piece (center anchor : Point) {tail earlier later : List Point} {a b : Point}
    (shape : tail = earlier ++ a :: b :: later) :
    (⟨anchor, a, b, center⟩ : FanSimplex) ∈ facetFan center (anchor :: tail) := by
  let i := earlier.length
  have valid : i < (facetFan center (anchor :: tail)).length := by
    rw [facetFan_length_cons, shape]
    simp only [i, List.length_append, List.length_cons]
    omega
  have first : tail[i]'(by rw [facetFan_length_cons] at valid; omega) = a :=
    List.getElem_of_append shape rfl
  have shifted : tail = (earlier ++ [a]) ++ b :: later := by
    simp only [shape, List.append_assoc, List.singleton_append]
  have second : tail[1 + i]'(by rw [facetFan_length_cons] at valid; omega) = b :=
    List.getElem_of_append shifted (by simp [i, Nat.add_comm])
  exact List.mem_iff_getElem.mpr ⟨i, valid, by rw [facetFan_getElem center anchor tail valid, first, second]⟩

theorem ordered_fan_covers {coordinates : Position →ₗ[ℝ] ℝ × ℝ} {region : Set Position}
    (injective : Set.InjOn coordinates region) (convex : Convex ℝ region)
    (center anchor : Point) (tail : List Point) (size : 2 ≤ tail.length)
    (contained : vertexHull (anchor :: tail) ⊆ region)
    (east : ∀ p ∈ tail, (coordinates (position anchor)).1 < (coordinates (position p)).1)
    (ordered : tail.Pairwise fun a b => anchorSlope (coordinates (position anchor)) (coordinates (position a)) <
      anchorSlope (coordinates (position anchor)) (coordinates (position b)))
    (boundary : ((anchor :: tail) ++ [anchor]).IsChain fun a b => ∀ p ∈ vertexHull (anchor :: tail),
      0 ≤ planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates p)) :
    vertexHull (anchor :: tail) = ⋃ piece ∈ facetFan center (anchor :: tail), triangleRegion piece := by
  let base := coordinates (position anchor)
  let slope := fun v : Point => anchorSlope base (coordinates (position v))
  have hasTail : tail ≠ [] := by intro empty; simp [empty] at size
  have unique : tail.Nodup := ordered.imp fun compare equal =>
    compare.ne (congrArg slope equal)
  obtain ⟨first, last, startAt, endAt, different⟩ := distinct_endpoints size unique
  have firstUsed := List.mem_of_head? startAt
  have lastUsed := List.mem_of_getLast? endAt
  obtain ⟨afterFirst, startShape⟩ := List.head?_eq_some_iff.mp startAt
  obtain ⟨beforeLast, endShape⟩ := List.getLast?_eq_some_iff.mp endAt
  have firstSupport : ∀ p ∈ vertexHull (anchor :: tail),
      0 ≤ planarTurn base (coordinates (position first)) (coordinates p) :=
    (List.isChain_iff_forall_rel_of_append_cons_cons.mp boundary) (a := anchor) (b := first)
      (l₁ := []) (l₂ := afterFirst ++ [anchor])
      (by simp only [startShape, List.nil_append, List.cons_append])
  have lastSupport : ∀ p ∈ vertexHull (anchor :: tail),
      0 ≤ planarTurn (coordinates (position last)) base (coordinates p) :=
    (List.isChain_iff_forall_rel_of_append_cons_cons.mp boundary)
      (a := last) (b := anchor) (l₁ := anchor :: beforeLast) (l₂ := []) (by simp [endShape, List.append_assoc])
  have innerEdges : tail.IsChain fun a b => ∀ p ∈ vertexHull (anchor :: tail),
      0 ≤ planarTurn (coordinates (position a)) (coordinates (position b)) (coordinates p) :=
    (List.IsChain.left_of_append boundary).tail
  apply Subset.antisymm
  · intro p inside
    by_cases atAnchor : p = position anchor
    · have nonempty : 0 < (facetFan center (anchor :: tail)).length := by rw [facetFan_length_cons]; omega
      let piece := (facetFan center (anchor :: tail))[0]'nonempty
      have fromAnchor : piece.base = anchor := by simp only [piece, facetFan_getElem center anchor tail nonempty]
      refine Set.mem_iUnion₂.mpr ⟨piece, List.getElem_mem nonempty, ?_⟩
      rw [atAnchor, triangleRegion, fromAnchor]
      exact subset_convexHull ℝ _ (by simp)
    · have pEast := east_of_anchor_of_mem_hull coordinates hasTail east inside atAnchor
      have lower := (anchorSlope_le_iff (east first firstUsed) pEast).mpr (firstSupport p inside)
      have lastTurn := lastSupport p inside
      rw [planarTurn_cycle (coordinates p) (coordinates (position last)) base,
        planarTurn_cycle base (coordinates p) (coordinates (position last))] at lastTurn
      have upper := (anchorSlope_le_iff pEast (east last lastUsed)).mpr lastTurn
      obtain ⟨earlier, a, b, later, shape, low, high, _⟩ :=
        adjacent_level_bracket slope ordered startAt endAt different lower upper
      have aUsed : a ∈ tail := by rw [shape]; simp
      have bUsed : b ∈ tail := by rw [shape]; simp
      have turnPositive : 0 < planarTurn base (coordinates (position a)) (coordinates (position b)) := by
        apply (anchorSlope_lt_iff (east a aUsed) (east b bUsed)).mp
        rw [shape] at ordered
        exact (List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 b List.mem_cons_self
      have toLeft := (anchorSlope_le_iff (east a aUsed) pEast).mp low
      have toRight := (anchorSlope_le_iff pEast (east b bUsed)).mp high
      have edge := List.isChain_iff_forall_rel_of_append_cons_cons.mp innerEdges shape
      refine Set.mem_iUnion₂.mpr ⟨⟨anchor, a, b, center⟩, adjacent_fan_piece center anchor shape, ?_⟩
      exact mem_triangle_of_turns injective convex (contained (position_mem_vertexHull List.mem_cons_self))
        (contained (position_mem_vertexHull (List.mem_cons_of_mem _ aUsed)))
        (contained (position_mem_vertexHull (List.mem_cons_of_mem _ bUsed))) (contained inside)
        turnPositive toLeft toRight (edge p inside)
  · intro p inside
    obtain ⟨piece, used, inTriangle⟩ := Set.mem_iUnion₂.mp inside
    exact triangle_subset_roster_hull used inTriangle

theorem ordered_fan_shared_edges (coordinates : Position →ₗ[ℝ] ℝ × ℝ)
    (center anchor : Point) (tail : List Point)
    (east : ∀ p ∈ tail, (coordinates (position anchor)).1 < (coordinates (position p)).1)
    (ordered : tail.Pairwise fun a b => anchorSlope (coordinates (position anchor)) (coordinates (position a)) <
      anchorSlope (coordinates (position anchor)) (coordinates (position b))) :
    (facetFan center (anchor :: tail)).Pairwise fun first second =>
      ∃ a b : Position, triangleRegion first ∩ triangleRegion second ⊆ segment ℝ a b := by
  let base := coordinates (position anchor)
  let slope := fun v : Point => anchorSlope base (coordinates (position v))
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj earlier
  have iNext : 1 + i < tail.length := by rw [facetFan_length_cons] at hi; omega
  have jNext : 1 + j < tail.length := by rw [facetFan_length_cons] at hj; omega
  let a := tail[i]'(by omega)
  let b := tail[1 + i]'iNext
  let c := tail[j]'(by omega)
  let d := tail[1 + j]'jNext
  have aEast := east a (List.getElem_mem (by omega))
  have bEast := east b (List.getElem_mem iNext)
  have cEast := east c (List.getElem_mem (by omega))
  have dEast := east d (List.getElem_mem jNext)
  have firstPositive : 0 < planarTurn base (coordinates (position a)) (coordinates (position b)) :=
    (anchorSlope_lt_iff aEast bEast).mp
      (List.pairwise_iff_getElem.mp ordered i (1 + i) (by omega) iNext (by omega))
  have secondPositive : 0 < planarTurn base (coordinates (position c)) (coordinates (position d)) :=
    (anchorSlope_lt_iff cEast dEast).mp
      (List.pairwise_iff_getElem.mp ordered j (1 + j) (by omega) jNext (by omega))
  have beforeOrAt : slope b ≤ slope c := by
    by_cases adjacent : 1 + i = j
    · have equal : b = c := by simp only [b, c, adjacent]
      rw [equal] <;> exact le_rfl
    · exact (List.pairwise_iff_getElem.mp ordered (1 + i) j iNext (by omega) (by omega)).le
  have firstPiece : (facetFan center (anchor :: tail))[i]'hi = ⟨anchor, a, b, center⟩ :=
    facetFan_getElem center anchor tail hi
  have secondPiece : (facetFan center (anchor :: tail))[j]'hj = ⟨anchor, c, d, center⟩ :=
    facetFan_getElem center anchor tail hj
  rw [firstPiece, secondPiece]
  refine ⟨position anchor, position b, ?_⟩
  intro p both
  by_cases atAnchor : p = position anchor
  · rw [atAnchor]
    exact left_mem_segment ℝ _ _
  · have firstUsed : (⟨anchor, a, b, center⟩ : FanSimplex) ∈ facetFan center (anchor :: tail) :=
      firstPiece ▸ List.getElem_mem hi
    have covered : p ∈ vertexHull (anchor :: tail) := triangle_subset_roster_hull firstUsed both.1
    have hasTail : tail ≠ [] := by intro empty; simp [empty] at iNext
    have pEast := east_of_anchor_of_mem_hull coordinates hasTail east covered atAnchor
    have upper := (triangle_ray_bounds coordinates firstPositive.le both.1).2
    have lower := (triangle_ray_bounds coordinates secondPositive.le both.2).1
    have upperSlope := (anchorSlope_le_iff pEast bEast).mpr upper
    have lowerSlope := (anchorSlope_le_iff cEast pEast).mpr lower
    have slopeEqual : anchorSlope base (coordinates p) = slope b :=
      le_antisymm upperSlope (beforeOrAt.trans lowerSlope)
    have back := (anchorSlope_le_iff bEast pEast).mp slopeEqual.ge
    have nonpositive : planarTurn base (coordinates p) (coordinates (position b)) ≤ 0 := by
      rw [planarTurn_swap_last]
      exact neg_nonpos.mpr back
    exact triangle_on_upper_ray coordinates firstPositive both.1 (le_antisymm nonpositive upper)

/-- All retained faces use their actual runtime polygon and exact fan. -/
theorem retained_facet_triangulates {planes : List Plane} {center : Point} {face : ClippedFacet}
    (compact : IsCompact (regionOfPlanes planes)) (used : face ∈ facets planes (feasibleVertices planes))
    (normal : face.plane.normal ≠ ⟨0, 0, 0⟩) : FacetTriangulation planes center face := by
  obtain ⟨_, exactVertices, exactHull, size⟩ := facets_spec planes (feasibleVertices planes) used
  rw [exactVertices] at size
  obtain ⟨amount, anchor, tail, shape, tailSize, east, ordered, boundary⟩ :=
    facet_runtime_angular_order planes face.plane normal size
  have hullShape : face.hull = anchor :: tail := by rw [exactHull, exactVertices, shape]
  have roster : (anchor :: tail).Perm (facetVertices (feasibleVertices planes) face.plane) :=
    shape ▸ facet_runtime_roster planes face.plane normal (le_trans (by decide) size)
  have contained : vertexHull (anchor :: tail) ⊆ {p : Position | onPlane face.plane p} := by
    intro p inside
    exact tight_of_vertexHull (fun v member => (onPlane_position face.plane v).mpr
      (mem_facetVertices.mp (roster.mem_iff.mp member)).2) inside
  constructor
  · rw [retained_facet_hull_eq compact used normal, hullShape]
    exact ordered_fan_covers (facetCoordinates_injOn_plane amount normal) (onPlane_convex face.plane)
      center anchor tail tailSize contained east ordered boundary
  · rw [hullShape]
    exact ordered_fan_shared_edges (facetCoordinates face.plane.normal amount) center anchor tail east ordered

theorem exact_intersectionFanPartition {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right) :
    IntersectionFanPartition left right := by
  have compact : IsCompact (regionOfPlanes (left.planes ++ right.planes)) := by
    rw [regionOfPlanes_append]
    exact (tetrahedronRegion_compact leftAccepted).inter (tetrahedronRegion_compact rightAccepted)
  apply intersectionFanPartition_of_facet_triangulations leftAccepted rightAccepted
  dsimp only
  intro _ face used
  have listed := (facets_spec _ _ used).1
  have realNormal : position face.plane.normal ≠ 0 := by
    rcases List.mem_append.mp listed with fromLeft | fromRight
    · exact tetrahedron_planes_nonzero leftAccepted face.plane fromLeft
    · exact tetrahedron_planes_nonzero rightAccepted face.plane fromRight
  have normal : face.plane.normal ≠ ⟨0, 0, 0⟩ := fun zero =>
    realNormal (by rw [zero, position_zero])
  exact retained_facet_triangulates compact used normal

theorem exact_intersection_volume {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) =
      ENNReal.ofReal (intersectionVolume left right : ℝ) :=
  intersection_volume_of_fan_partition (exact_intersectionFanPartition leftAccepted rightAccepted)

end

#print axioms ordered_fan_covers
#print axioms ordered_fan_shared_edges
#print axioms retained_facet_triangulates
#print axioms exact_intersectionFanPartition
#print axioms exact_intersection_volume

end SciCert.FEM.SpacetimeOverlayFacetFanProof
