import SciCert.FEM.SpacetimeOverlayCones
import Mathlib.Analysis.Convex.Join

/-! Lift a triangulation of each retained polygon to the actual flattened
list of runtime tetrahedra. Only the within-face triangulation remains a
premise. The whole-face cones, null overlaps and early exits are derived
from the original tetrahedra. -/
namespace SciCert.FEM.SpacetimeOverlayTriangulation

open Set MeasureTheory
open scoped ENNReal
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron FanSimplex ClippedFacet facets facets_spec feasibleVertices vertexMean
    facetFan facetFan_vertices intersectionFan intersectionVolume tetrahedron?)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position combination simplexRegion simplexRegion_subset_convex tetrahedronRegion
    tetrahedron_planes_nonzero regionOfPlanes regionOfPlanes_convex regionOfPlanes_append)
open SciCert.FEM.SpacetimeOverlayBoundary (supportingFace frontier_regionOfPlanes_iff clipped_vertexMean_interior)
open SciCert.FEM.SpacetimeOverlayCones
  (radialCone mem_radialCone radialCone_inter_subset facetCone clipped_facetCones_partition full_clip_fan_guards)
open SciCert.FEM.SpacetimeOverlayFan (fanSimplexRegion fanRegion IntersectionFanPartition intersection_volume_of_fan_partition)
open SciCert.FEM.SpacetimeOverlayPolytope
  (vertexPosition volume_convexHull_few_vertices fan_partition_of_lower_dimensional_clip)

noncomputable section

def triangleRegion (piece : FanSimplex) : Set Position :=
  convexHull ℝ {position piece.base, position piece.first, position piece.second}

/-- Each face obligation is indexed by the actual fan occurrences, so a
repeated positive-area triangle cannot pass the overlap requirement. -/
structure FacetTriangulation (planes : List Plane) (center : Point) (face : ClippedFacet) : Prop where
  covers : supportingFace planes face.plane = ⋃ piece ∈ facetFan center face.hull, triangleRegion piece
  sharedEdges : (facetFan center face.hull).Pairwise fun first second =>
    ∃ a b : Position, triangleRegion first ∩ triangleRegion second ⊆ segment ℝ a b

private theorem simplexRegion_convex (a b c d : Point) : Convex ℝ (simplexRegion a b c d) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨u₁, v₁, w₁, z₁, total₁, hu₁, hv₁, hw₁, hz₁, rfl⟩
    _ ⟨u₂, v₂, w₂, z₂, total₂, hu₂, hv₂, hw₂, hz₂, rfl⟩ s t hs ht total
  refine ⟨s * u₁ + t * u₂, s * v₁ + t * v₂, s * w₁ + t * w₂, s * z₁ + t * z₂, ?_,
    add_nonneg (mul_nonneg hs hu₁) (mul_nonneg ht hu₂),
    add_nonneg (mul_nonneg hs hv₁) (mul_nonneg ht hv₂),
    add_nonneg (mul_nonneg hs hw₁) (mul_nonneg ht hw₂),
    add_nonneg (mul_nonneg hs hz₁) (mul_nonneg ht hz₂), ?_⟩
  · linear_combination s * total₁ + t * total₂ + total
  · funext i
    simp only [combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem simplexRegion_eq_hull (a b c d : Point) :
    simplexRegion a b c d = convexHull ℝ {position d, position a, position b, position c} := by
  apply Subset.antisymm
  · exact simplexRegion_subset_convex (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
  · apply convexHull_min _ (simplexRegion_convex a b c d)
    intro p vertex
    simp only [mem_insert_iff, mem_singleton_iff] at vertex
    rcases vertex with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, 0, 1, by norm_num, le_rfl, le_rfl, le_rfl, zero_le_one, by simp [combination]⟩
    · exact ⟨1, 0, 0, 0, by norm_num, zero_le_one, le_rfl, le_rfl, le_rfl, by simp [combination]⟩
    · exact ⟨0, 1, 0, 0, by norm_num, le_rfl, zero_le_one, le_rfl, le_rfl, by simp [combination]⟩
    · exact ⟨0, 0, 1, 0, by norm_num, le_rfl, le_rfl, zero_le_one, le_rfl, by simp [combination]⟩

theorem fanSimplexRegion_eq_cone (piece : FanSimplex) :
    fanSimplexRegion piece = radialCone (position piece.center) (triangleRegion piece) := by
  unfold fanSimplexRegion
  rw [simplexRegion_eq_hull, convexHull_insert (Set.insert_nonempty _ _), convexJoin_singleton_left] <;> rfl

private theorem radialCone_mono {center : Position} {first second : Set Position} (h : first ⊆ second) :
    radialCone center first ⊆ radialCone center second := by
  intro p inFirst
  obtain ⟨endpoint, boundary, onSegment⟩ := mem_radialCone.mp inFirst
  exact mem_radialCone.mpr ⟨endpoint, h boundary, onSegment⟩

private theorem radialCone_segment_null (center a b : Position) :
    volume (radialCone center (segment ℝ a b)) = 0 := by
  have hull : radialCone center (segment ℝ a b) = convexHull ℝ {center, a, b} := by
    rw [convexHull_insert (Set.insert_nonempty _ _), convexJoin_singleton_left, convexHull_pair] <;> rfl
  let vertices : Fin 3 → Position := ![center, a, b]
  have contained : ({center, a, b} : Set Position) ⊆ Set.range vertices := by
    intro p listed
    simp only [mem_insert_iff, mem_singleton_iff] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [hull]
  exact measure_mono_null (convexHull_mono contained) (volume_convexHull_few_vertices vertices (by decide))

private theorem facet_piece_eq_cone {center : Point} {hull : List Point} {piece : FanSimplex}
    (used : piece ∈ facetFan center hull) :
    fanSimplexRegion piece = radialCone (position center) (triangleRegion piece) := by
  rw [fanSimplexRegion_eq_cone, (facetFan_vertices used).2.2.2]

private theorem triangle_subset_face {planes : List Plane} {center : Point} {face : ClippedFacet}
    (triangulates : FacetTriangulation planes center face) {piece : FanSimplex}
    (used : piece ∈ facetFan center face.hull) :
    triangleRegion piece ⊆ supportingFace planes face.plane := by
  rw [triangulates.covers]
  exact fun _ present => Set.mem_iUnion₂.mpr ⟨piece, used, present⟩

private theorem facet_cone_eq_simplex_union {planes : List Plane} {center : Point} {face : ClippedFacet}
    (triangulates : FacetTriangulation planes center face) :
    radialCone (position center) (supportingFace planes face.plane) =
      ⋃ piece ∈ facetFan center face.hull, fanSimplexRegion piece := by
  rw [triangulates.covers]
  ext p
  constructor
  · intro covered
    obtain ⟨q, faces, along⟩ := mem_radialCone.mp covered
    obtain ⟨piece, used, triangle⟩ := Set.mem_iUnion₂.mp faces
    apply Set.mem_iUnion₂.mpr
    refine ⟨piece, used, ?_⟩
    rw [facet_piece_eq_cone used]
    exact mem_radialCone.mpr ⟨q, triangle, along⟩
  · intro covered
    obtain ⟨piece, used, cone⟩ := Set.mem_iUnion₂.mp covered
    rw [facet_piece_eq_cone used] at cone
    obtain ⟨q, triangle, along⟩ := mem_radialCone.mp cone
    exact mem_radialCone.mpr ⟨q, Set.mem_iUnion₂.mpr ⟨piece, used, triangle⟩, along⟩

private theorem facet_fan_pairwise_disjoint {planes : List Plane} {center : Point} {face : ClippedFacet}
    (inside : position center ∈ interior (regionOfPlanes planes)) (listed : face.plane ∈ planes)
    (nonzero : position face.plane.normal ≠ 0) (triangulates : FacetTriangulation planes center face) :
    (facetFan center face.hull).Pairwise fun p q => AEDisjoint volume (fanSimplexRegion p) (fanSimplexRegion q) := by
  apply triangulates.sharedEdges.imp_of_mem
  intro p q first second meeting
  obtain ⟨a, b, shared⟩ := meeting
  have frontierFace : supportingFace planes face.plane ⊆ frontier (regionOfPlanes planes) := by
    intro x facePoint
    exact frontier_regionOfPlanes_iff.mpr ⟨facePoint.1, face.plane, listed, nonzero, facePoint.2⟩
  rw [facet_piece_eq_cone first, facet_piece_eq_cone second]
  have overlap := radialCone_inter_subset (regionOfPlanes_convex planes) inside
    ((triangle_subset_face triangulates first).trans frontierFace)
    ((triangle_subset_face triangulates second).trans frontierFace)
  have boundaryNull : volume (radialCone (position center) (triangleRegion p ∩ triangleRegion q)) = 0 :=
    measure_mono_null (radialCone_mono shared) (radialCone_segment_null _ a b)
  exact measure_mono_null overlap (measure_union_null (measure_singleton _) boundaryNull)

private theorem iUnion_list_getElem {α : Type*} (rows : List α) (region : α → Set Position) :
    (⋃ i : Fin rows.length, region rows[i.val]) = ⋃ row ∈ rows, region row := by
  ext p
  constructor
  · intro covered
    obtain ⟨i, present⟩ := Set.mem_iUnion.mp covered
    exact Set.mem_iUnion₂.mpr ⟨_, List.getElem_mem i.isLt, present⟩
  · intro covered
    obtain ⟨row, used, present⟩ := Set.mem_iUnion₂.mp covered
    obtain ⟨i, within, same⟩ := List.mem_iff_getElem.mp used
    refine Set.mem_iUnion.mpr ⟨⟨i, within⟩, ?_⟩
    change p ∈ region (rows[i]'within)
    rw [same]
    exact present

private theorem fan_union_eq_facetCones {planes : List Plane} {center : Point} {fan : List FanSimplex}
    (flattened : fan = (facets planes (feasibleVertices planes)).flatMap fun face => facetFan center face.hull)
    (triangulates : ∀ face ∈ facets planes (feasibleVertices planes), FacetTriangulation planes center face) :
    (⋃ i, fanRegion fan i) = ⋃ i, facetCone planes (position center) i := by
  calc
    (⋃ i, fanRegion fan i) = ⋃ piece ∈ fan, fanSimplexRegion piece :=
      iUnion_list_getElem fan fanSimplexRegion
    _ = ⋃ face ∈ facets planes (feasibleVertices planes), ⋃ piece ∈ facetFan center face.hull,
        fanSimplexRegion piece := by
      rw [flattened]
      ext p
      simp only [Set.mem_iUnion₂, List.mem_flatMap]
      constructor
      · rintro ⟨piece, ⟨face, used, inFacet⟩, hit⟩
        exact ⟨face, used, piece, inFacet, hit⟩
      · rintro ⟨face, used, piece, inFacet, hit⟩
        exact ⟨piece, ⟨face, used, inFacet⟩, hit⟩
    _ = ⋃ face ∈ facets planes (feasibleVertices planes), radialCone (position center) (supportingFace planes face.plane) :=
      Set.iUnion₂_congr fun face used => (facet_cone_eq_simplex_union (triangulates face used)).symm
    _ = ⋃ i, facetCone planes (position center) i := by
      simp only [facetCone]
      exact (iUnion_list_getElem (facets planes (feasibleVertices planes))
        (fun face => radialCone (position center) (supportingFace planes face.plane))).symm

private theorem flattened_fan_pairwise_disjoint {planes : List Plane} {center : Point} {fan : List FanSimplex}
    (flattened : fan = (facets planes (feasibleVertices planes)).flatMap fun face => facetFan center face.hull)
    (inside : position center ∈ interior (regionOfPlanes planes))
    (normals : ∀ plane ∈ planes, position plane.normal ≠ 0)
    (facetPairs : Pairwise fun i j =>
      AEDisjoint volume (facetCone planes (position center) i) (facetCone planes (position center) j))
    (triangulates : ∀ face ∈ facets planes (feasibleVertices planes), FacetTriangulation planes center face) :
    Pairwise fun i j => AEDisjoint volume (fanRegion fan i) (fanRegion fan j) := by
  have piecePairs : fan.Pairwise (fun p q => AEDisjoint volume (fanSimplexRegion p) (fanSimplexRegion q)) := by
    rw [flattened, List.pairwise_flatMap]
    constructor
    · intro face used
      have planeListed := (facets_spec _ _ used).1
      exact facet_fan_pairwise_disjoint inside planeListed (normals _ planeListed) (triangulates face used)
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj ascending p usedP q usedQ
      let faces := facets planes (feasibleVertices planes)
      let iA : Fin faces.length := ⟨i, hi⟩
      let iB : Fin faces.length := ⟨j, hj⟩
      have distinct : iA ≠ iB := fun same => ascending.ne (congrArg Fin.val same)
      have separation : AEDisjoint volume (facetCone planes (position center) iA)
          (facetCone planes (position center) iB) := facetPairs distinct
      have localA := triangulates faces[i] (List.getElem_mem hi)
      have localB := triangulates faces[j] (List.getElem_mem hj)
      rw [facet_piece_eq_cone usedP, facet_piece_eq_cone usedQ]
      exact separation.mono (radialCone_mono (triangle_subset_face localA usedP))
        (radialCone_mono (triangle_subset_face localB usedQ))
  intro i j different
  have unequal : i.val ≠ j.val := fun same => different (Fin.ext same)
  rcases lt_or_gt_of_ne unequal with ascending | descending
  · exact List.pairwise_iff_getElem.mp piecePairs _ _ i.isLt j.isLt ascending
  · exact (List.pairwise_iff_getElem.mp piecePairs _ _ j.isLt i.isLt descending).symm

theorem intersectionFanPartition_of_facet_triangulations {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (triangulates :
      let planes := left.planes ++ right.planes
      affineSpan ℝ (Set.range (vertexPosition planes)) = ⊤ →
        ∀ face ∈ facets planes (feasibleVertices planes),
          FacetTriangulation planes (vertexMean (feasibleVertices planes)) face) :
    IntersectionFanPartition left right := by
  let planes := left.planes ++ right.planes
  let center := vertexMean (feasibleVertices planes)
  by_cases full : affineSpan ℝ (Set.range (vertexPosition planes)) = ⊤
  · obtain ⟨spatial, enough⟩ := full_clip_fan_guards leftAccepted rightAccepted full
    obtain ⟨wholeFaces, differentCones⟩ := clipped_facetCones_partition leftAccepted rightAccepted full
    have nonemptyFan :
        intersectionFan left right = (facets planes (feasibleVertices planes)).flatMap
          (fun face => facetFan center face.hull) := by
      have count : ¬ ((feasibleVertices (left.planes ++ right.planes)).length < 4) := Nat.not_lt_of_ge enough
      simp [intersectionFan, spatial, count, planes, center]
    have inside : position center ∈ interior (regionOfPlanes planes) := by
      change position center ∈ interior (regionOfPlanes (left.planes ++ right.planes))
      rw [regionOfPlanes_append]
      exact clipped_vertexMean_interior leftAccepted rightAccepted full
    have normals : ∀ plane ∈ planes, position plane.normal ≠ 0 := by
      intro plane listed
      rcases List.mem_append.mp listed with fromLeft | fromRight
      · exact tetrahedron_planes_nonzero leftAccepted plane fromLeft
      · exact tetrahedron_planes_nonzero rightAccepted plane fromRight
    have fanUnion := fan_union_eq_facetCones nonemptyFan (triangulates full)
    rw [← fanUnion] at wholeFaces
    exact ⟨wholeFaces, flattened_fan_pairwise_disjoint nonemptyFan inside normals differentCones (triangulates full)⟩
  · exact fan_partition_of_lower_dimensional_clip leftAccepted rightAccepted full

theorem intersection_volume_of_facet_triangulations {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (triangulates :
      let planes := left.planes ++ right.planes
      affineSpan ℝ (Set.range (vertexPosition planes)) = ⊤ →
        ∀ face ∈ facets planes (feasibleVertices planes),
          FacetTriangulation planes (vertexMean (feasibleVertices planes)) face) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) =
      ENNReal.ofReal (intersectionVolume left right : ℝ) :=
  intersection_volume_of_fan_partition
    (intersectionFanPartition_of_facet_triangulations leftAccepted rightAccepted triangulates)

end

#print axioms fanSimplexRegion_eq_cone
#print axioms intersectionFanPartition_of_facet_triangulations
#print axioms intersection_volume_of_facet_triangulations

end SciCert.FEM.SpacetimeOverlayTriangulation
