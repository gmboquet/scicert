import SciCert.FEM.SpacetimeOverlayTriangulation
import Mathlib.Data.List.Basic

/-! The projected turn filter is exact on tight vertices. In particular,
three distinct tight vertices in lexicographic order cannot have zero turn.
The two monotone chains therefore retain every vertex of a triangular face. -/
namespace SciCert.FEM.SpacetimeOverlayHull

open Set MeasureTheory
open scoped ENNReal
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron FanSimplex ClippedFacet ProjectedLE projectedTurn project facetVertexLE sorted_facetVertices
    turn extendHull facetHull add scale dot feasibleVertices facetVertices mem_facetVertices
    facetVertices_nodup facets facets_spec facetFan project_injective_on_plane tetrahedron? intersectionVolume)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position position_zero position_injective position_affine_mix tetrahedronRegion tetrahedron_planes_nonzero
    regionOfPlanes regionOfPlanes_append)
open SciCert.FEM.SpacetimeOverlayVertices (feasibleVertices_eq_extremePoints)
open SciCert.FEM.SpacetimeOverlayBoundary (supportingFace supportingFace_eq_convexHull)
open SciCert.FEM.SpacetimeOverlayVolume (tetrahedronRegion_compact)
open SciCert.FEM.SpacetimeOverlayTriangulation
  (FacetTriangulation triangleRegion intersection_volume_of_facet_triangulations)

noncomputable section

private theorem first_le_of_projectedLE {a b : ℚ × ℚ} (ordered : ProjectedLE a b) : a.1 ≤ b.1 :=
  ordered.elim le_of_lt (fun equal => equal.1.le)

private theorem second_lt_of_equal_first {a b : ℚ × ℚ} (ordered : ProjectedLE a b)
    (first : a.1 = b.1) (distinct : a ≠ b) : a.2 < b.2 := by
  rcases ordered with lower | ⟨_, second⟩
  · exact (lower.ne first).elim
  · exact lt_of_le_of_ne second (fun same => distinct (Prod.ext first same))

/-- If an ordered projected triple has zero determinant, its middle point
is strictly between the other two points. The interpolation is rational. -/
theorem projected_zero_turn_between {a b c : ℚ × ℚ}
    (ab : ProjectedLE a b) (bc : ProjectedLE b c) (distinctAB : a ≠ b) (distinctBC : b ≠ c)
    (zero : projectedTurn a b c = 0) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ b = (1 - t) • a + t • c := by
  have xAB := first_le_of_projectedLE ab
  have xBC := first_le_of_projectedLE bc
  by_cases vertical : a.1 = c.1
  · have sameAB : a.1 = b.1 := le_antisymm xAB (by simpa only [vertical] using xBC)
    have sameBC : b.1 = c.1 := sameAB.symm.trans vertical
    have yAB := second_lt_of_equal_first ab sameAB distinctAB
    have yBC := second_lt_of_equal_first bc sameBC distinctBC
    have positiveWidth : 0 < c.2 - a.2 := sub_pos.mpr (yAB.trans yBC)
    let t := (b.2 - a.2) / (c.2 - a.2)
    refine ⟨t, div_pos (sub_pos.mpr yAB) positiveWidth,
      (div_lt_one₀ positiveWidth).mpr (sub_lt_sub_right yBC _), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [← sameAB, ← vertical]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
      field_simp [positiveWidth.ne'] <;> ring
  · have positiveWidth : 0 < c.1 - a.1 := sub_pos.mpr (lt_of_le_of_ne (xAB.trans xBC) vertical)
    have strictlyAB : a.1 < b.1 := by
      apply lt_of_le_of_ne xAB
      intro same
      have value : (b.2 - a.2) * (c.1 - a.1) = 0 := by
        unfold projectedTurn at zero
        rw [← same, sub_self, zero_mul, zero_sub] at zero
        exact neg_eq_zero.mp zero
      have second := (sub_eq_zero.mp ((mul_eq_zero.mp value).resolve_right positiveWidth.ne')).symm
      exact distinctAB (Prod.ext same second)
    have strictlyBC : b.1 < c.1 := by
      apply lt_of_le_of_ne xBC
      intro same
      have value : (c.1 - a.1) * (c.2 - b.2) = 0 := by
        unfold projectedTurn at zero
        rw [same] at zero
        linear_combination zero
      have second := (sub_eq_zero.mp ((mul_eq_zero.mp value).resolve_left positiveWidth.ne')).symm
      exact distinctBC (Prod.ext same second)
    let t := (b.1 - a.1) / (c.1 - a.1)
    refine ⟨t, div_pos (sub_pos.mpr strictlyAB) positiveWidth,
      (div_lt_one₀ positiveWidth).mpr (sub_lt_sub_right strictlyBC _), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
      field_simp [positiveWidth.ne'] <;> ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
      unfold projectedTurn at zero
      field_simp [positiveWidth.ne'] <;> linear_combination -zero

private theorem project_add_scale (normal a b : Point) (u v : ℚ) :
    project normal (add (scale u a) (scale v b)) = u • project normal a + v • project normal b := by
  by_cases x : normal.x ≠ 0 <;> by_cases y : normal.y ≠ 0 <;>
    simp [project, add, scale, x, y, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

private theorem dot_add_scale (normal a b : Point) (u v : ℚ) :
    dot normal (add (scale u a) (scale v b)) = u * dot normal a + v * dot normal b := by
  simp only [dot, add, scale]
  ring

theorem ordered_facet_turn_nonzero {planes : List Plane} {plane : Plane} {a b c : Point}
    (normal : plane.normal ≠ ⟨0, 0, 0⟩)
    (aOn : a ∈ facetVertices (feasibleVertices planes) plane)
    (bOn : b ∈ facetVertices (feasibleVertices planes) plane)
    (cOn : c ∈ facetVertices (feasibleVertices planes) plane)
    (ab : ProjectedLE (project plane.normal a) (project plane.normal b))
    (bc : ProjectedLE (project plane.normal b) (project plane.normal c))
    (distinctAB : a ≠ b) (distinctBC : b ≠ c) : turn (project plane.normal) a b c ≠ 0 := by
  obtain ⟨aVertex, aTight⟩ := mem_facetVertices.mp aOn
  obtain ⟨bVertex, bTight⟩ := mem_facetVertices.mp bOn
  obtain ⟨cVertex, cTight⟩ := mem_facetVertices.mp cOn
  have projectedAB : project plane.normal a ≠ project plane.normal b := fun equal =>
    distinctAB (project_injective_on_plane normal aTight bTight equal)
  have projectedBC : project plane.normal b ≠ project plane.normal c := fun equal =>
    distinctBC (project_injective_on_plane normal bTight cTight equal)
  intro zero
  obtain ⟨t, positive, belowOne, projected⟩ :=
    projected_zero_turn_between ab bc projectedAB projectedBC zero
  let middle := add (scale (1 - t) a) (scale t c)
  have onPlane : dot plane.normal middle = plane.offset := by
    simp only [middle, dot_add_scale, aTight, cTight]
    ring
  have bEq : b = middle := project_injective_on_plane normal bTight onPlane (by
    change project plane.normal b = project plane.normal (add (scale (1 - t) a) (scale t c))
    rw [project_add_scale]
    exact projected)
  have realTPositive : 0 < (t : ℝ) := by exact_mod_cast positive
  have realTLt : (t : ℝ) < 1 := by exact_mod_cast belowOne
  have between : position b ∈ openSegment ℝ (position a) (position c) := by
    refine ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr realTLt, realTPositive, by ring, ?_⟩
    rw [bEq]
    exact (position_affine_mix a c t).symm
  have isExtreme (p : Point) (retained : p ∈ feasibleVertices planes) :
      position p ∈ (regionOfPlanes planes).extremePoints ℝ := by
    rw [← feasibleVertices_eq_extremePoints]
    exact ⟨p, retained, rfl⟩
  have bExtreme := (mem_extremePoints_iff_left.mp (isExtreme b bVertex)).2
  exact distinctAB (position_injective (bExtreme _ (isExtreme a aVertex).1 _ (isExtreme c cVertex).1 between))

private theorem turn_reverse (projection : Point → ℚ × ℚ) (a b c : Point) :
    turn projection c b a = -turn projection a b c := by
  simp only [turn, projectedTurn]
  ring

/-- With three sorted noncollinear points, the two actual stack passes
return all vertices in cyclic order, starting with the first sorted point. -/
theorem facetHull_of_sorted_triangle (normal : Point) (vertices : List Point) {a b c : Point}
    (sorted : vertices.mergeSort (facetVertexLE normal) = [a, b, c])
    (nonzero : turn (project normal) a b c ≠ 0) :
    facetHull normal vertices = if 0 < turn (project normal) a b c then [a, b, c] else [a, c, b] := by
  have reversed := turn_reverse (project normal) a b c
  by_cases positive : 0 < turn (project normal) a b c
  · have discardReverse : turn (project normal) c b a ≤ 0 := by
      rw [reversed]
      exact neg_nonpos.mpr positive.le
    simp [facetHull, sorted, extendHull, positive, not_le_of_gt positive, discardReverse] <;> rfl
  · have negative : turn (project normal) a b c < 0 := lt_of_le_of_ne (le_of_not_gt positive) nonzero
    have keepReverse : ¬ turn (project normal) c b a ≤ 0 := by
      rw [reversed]
      exact not_le_of_gt (neg_pos.mpr negative)
    simp [facetHull, sorted, extendHull, positive, negative.le, keepReverse] <;> rfl

private theorem triangulates_of_triangle_hull {planes : List Plane} {center a b c : Point} {face : ClippedFacet}
    (realFace : supportingFace planes face.plane = convexHull ℝ {position a, position b, position c})
    (hull : face.hull = [a, b, c]) : FacetTriangulation planes center face := by
  have singleton : facetFan center face.hull = [⟨a, b, c, center⟩] := by
    rw [hull] <;> rfl
  constructor
  · rw [realFace, singleton]
    ext p
    constructor
    · intro inside
      exact Set.mem_iUnion₂.mpr ⟨⟨a, b, c, center⟩, by simp, inside⟩
    · intro inside
      obtain ⟨piece, listed, inTriangle⟩ := Set.mem_iUnion₂.mp inside
      have same : piece = (⟨a, b, c, center⟩ : FanSimplex) := by simpa using listed
      simpa only [same, triangleRegion] using inTriangle
  · rw [singleton]
    exact List.pairwise_singleton _ _

theorem retained_triangular_facet_triangulates {planes : List Plane} {center : Point} {face : ClippedFacet}
    (compact : IsCompact (regionOfPlanes planes))
    (used : face ∈ facets planes (feasibleVertices planes))
    (normal : face.plane.normal ≠ ⟨0, 0, 0⟩)
    (three : face.vertices.length = 3) : FacetTriangulation planes center face := by
  obtain ⟨listed, exactVertices, exactHull, _⟩ := facets_spec planes (feasibleVertices planes) used
  have permutation := List.mergeSort_perm face.vertices (facetVertexLE face.plane.normal)
  obtain ⟨a, b, c, sorted⟩ := List.length_eq_three.mp (permutation.length_eq.trans three)
  have ordered := sorted_facetVertices face.plane.normal face.vertices
  rw [sorted] at ordered
  have noDuplicates : ([a, b, c] : List Point).Nodup := by
    rw [← sorted, permutation.nodup_iff, exactVertices]
    exact facetVertices_nodup planes face.plane
  have distinctAB : a ≠ b := fun equal => (List.nodup_cons.mp noDuplicates).1 (by simp [equal])
  have distinctBC : b ≠ c := fun equal =>
    (List.nodup_cons.mp (List.nodup_cons.mp noDuplicates).2).1 (by simp [equal])
  have ab : ProjectedLE (project face.plane.normal a) (project face.plane.normal b) :=
    (List.pairwise_cons.mp ordered).1 b (by simp)
  have bc : ProjectedLE (project face.plane.normal b) (project face.plane.normal c) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 c (by simp)
  have usedVertex (p : Point) (atTriangle : p ∈ [a, b, c]) :
      p ∈ facetVertices (feasibleVertices planes) face.plane := by
    rw [← exactVertices, ← permutation.mem_iff, sorted]
    exact atTriangle
  have nonzero := ordered_facet_turn_nonzero normal
    (usedVertex a (by simp)) (usedVertex b (by simp)) (usedVertex c (by simp)) ab bc distinctAB distinctBC
  have hull := exactHull.trans (facetHull_of_sorted_triangle face.plane.normal face.vertices sorted nonzero)
  have verticesAsSet : {p : Point | p ∈ face.vertices} = {a, b, c} := by
    ext p
    change p ∈ face.vertices ↔ p ∈ ({a, b, c} : Set Point)
    rw [← permutation.mem_iff, sorted]
    simp
  have realFace : supportingFace planes face.plane = convexHull ℝ {position a, position b, position c} := by
    rw [supportingFace_eq_convexHull compact listed, ← exactVertices, verticesAsSet]
    simp only [Set.image_insert_eq, Set.image_singleton]
  by_cases positive : 0 < turn (project face.plane.normal) a b c
  · exact triangulates_of_triangle_hull realFace (by simpa only [if_pos positive] using hull)
  · have reordered : ({position a, position b, position c} : Set Position) = {position a, position c, position b} := by
      ext p
      simp only [mem_insert_iff, mem_singleton_iff, or_comm, or_left_comm, or_assoc]
    exact triangulates_of_triangle_hull
      (realFace.trans (congrArg (convexHull ℝ) reordered))
      (by simpa only [if_neg positive] using hull)

/-- The exact intersection measure follows for clips whose retained
supporting faces all have three tight vertices. -/
theorem intersection_volume_of_triangular_facets {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (triangular :
      let planes := left.planes ++ right.planes
      ∀ face ∈ facets planes (feasibleVertices planes), face.vertices.length = 3) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) =
      ENNReal.ofReal (intersectionVolume left right : ℝ) := by
  let planes := left.planes ++ right.planes
  have compact : IsCompact (regionOfPlanes planes) := by
    change IsCompact (regionOfPlanes (left.planes ++ right.planes))
    rw [regionOfPlanes_append]
    exact (tetrahedronRegion_compact leftAccepted).inter (tetrahedronRegion_compact rightAccepted)
  apply intersection_volume_of_facet_triangulations leftAccepted rightAccepted
  dsimp only
  intro _ face listed
  have planeListed := (facets_spec planes (feasibleVertices planes) listed).1
  have realNonzero : position face.plane.normal ≠ 0 := by
    rcases List.mem_append.mp planeListed with fromLeft | fromRight
    · exact tetrahedron_planes_nonzero leftAccepted face.plane fromLeft
    · exact tetrahedron_planes_nonzero rightAccepted face.plane fromRight
  have normalNonzero : face.plane.normal ≠ ⟨0, 0, 0⟩ := fun zero =>
    realNonzero (by rw [zero, position_zero])
  exact retained_triangular_facet_triangulates compact listed normalNonzero (triangular face listed)

end

#print axioms projected_zero_turn_between
#print axioms ordered_facet_turn_nonzero
#print axioms facetHull_of_sorted_triangle
#print axioms retained_triangular_facet_triangulates
#print axioms intersection_volume_of_triangular_facets

end SciCert.FEM.SpacetimeOverlayHull
