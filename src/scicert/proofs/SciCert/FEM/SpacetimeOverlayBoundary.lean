import SciCert.FEM.SpacetimeOverlayPolytope
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Boundary faces of the clipped polytope are determined by their exact
tight vertex lists. In the full-dimensional case the common cone center
lies strictly inside every halfspace with a nonzero normal. -/
namespace SciCert.FEM.SpacetimeOverlayBoundary

open Set MeasureTheory
open scoped BigOperators Topology
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron feasibleVertices facets facetVertices facets_represents mem_facetVertices vertexMean
    tetrahedron?)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position realDot halfspace regionOfPlanes mem_regionOfPlanes regionOfPlanes_closed
    regionOfPlanes_convex regionOfPlanes_append tetrahedronRegion position_vertexMean vertexMean_mem_convex)
open SciCert.FEM.SpacetimeOverlayVertices
  (onPlane onPlane_position feasibleVertices_real_iff feasibleVertices_eq_extremePoints)
open SciCert.FEM.SpacetimeOverlayPolytope
  (vertexPosition vertexPosition_range clipped_region_eq_convexHull volume_convexHull_few_vertices)

noncomputable section

def planeEvaluation (plane : Plane) : Position →ₗ[ℝ] ℝ where
  toFun := realDot (position plane.normal)
  map_add' x y := by
    simp only [realDot, Pi.add_apply]
    ring
  map_smul' c x := by
    simp only [realDot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem planeEvaluation_continuous (plane : Plane) : Continuous (planeEvaluation plane) :=
  LinearMap.continuous_of_finiteDimensional _

theorem onPlane_convex (plane : Plane) : Convex ℝ {p : Position | onPlane plane p} := by
  change Convex ℝ ((planeEvaluation plane) ⁻¹' ({(plane.offset : ℝ)} : Set ℝ))
  exact (convex_singleton (𝕜 := ℝ) (plane.offset : ℝ)).linear_preimage (planeEvaluation plane)

private theorem realDot_self_pos {normal : Position} (nonzero : normal ≠ 0) :
    0 < realDot normal normal := by
  have existsAxis : ∃ i, normal i ≠ 0 := by
    by_contra! all
    apply nonzero
    funext i
    exact all i
  obtain ⟨i, axis⟩ := existsAxis
  unfold realDot
  fin_cases i
  · change normal 0 ≠ 0 at axis
    linarith [mul_self_pos.mpr axis, mul_self_nonneg (normal 1), mul_self_nonneg (normal 2)]
  · change normal 1 ≠ 0 at axis
    linarith [mul_self_nonneg (normal 0), mul_self_pos.mpr axis, mul_self_nonneg (normal 2)]
  · change normal 2 ≠ 0 at axis
    linarith [mul_self_nonneg (normal 0), mul_self_nonneg (normal 1), mul_self_pos.mpr axis]

theorem strict_at_interior {plane : Plane} {p : Position} (normal : position plane.normal ≠ 0)
    (inside : p ∈ interior (halfspace plane)) :
    planeEvaluation plane p < (plane.offset : ℝ) := by
  let n := position plane.normal
  let line : ℝ → Position := fun t => p + t • n
  have continuousLine : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have near : line ⁻¹' interior (halfspace plane) ∈ 𝓝 (0 : ℝ) :=
    (isOpen_interior.preimage continuousLine).mem_nhds (by simpa [line] using inside)
  obtain ⟨radius, positive, neighborhood⟩ := Metric.mem_nhds_iff.mp near
  have within : radius / 2 ∈ Metric.ball (0 : ℝ) radius := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos positive)]
    linarith
  have bound : line (radius / 2) ∈ halfspace plane := interior_subset (neighborhood within)
  change planeEvaluation plane (p + (radius / 2) • n) ≤ (plane.offset : ℝ) at bound
  rw [map_add, map_smul] at bound
  change planeEvaluation plane p + (radius / 2) * realDot n n ≤ (plane.offset : ℝ) at bound
  linarith [mul_pos (half_pos positive) (realDot_self_pos normal)]

private theorem interior_of_strict_planes {planes : List Plane} {p : Position}
    (feasible : p ∈ regionOfPlanes planes)
    (strict : ∀ plane ∈ planes, position plane.normal ≠ 0 → planeEvaluation plane p < (plane.offset : ℝ)) :
    p ∈ interior (regionOfPlanes planes) := by
  classical
  let nonzeroPlanes := planes.toFinset.filter fun plane => position plane.normal ≠ 0
  let neighborhood := ⋂ plane ∈ nonzeroPlanes, {x : Position | planeEvaluation plane x < (plane.offset : ℝ)}
  have isOpenNeighborhood : IsOpen neighborhood :=
    isOpen_biInter_finset fun plane _ => isOpen_lt (planeEvaluation_continuous plane) continuous_const
  have contained : neighborhood ⊆ regionOfPlanes planes := by
    intro q hq
    apply mem_regionOfPlanes.mpr
    intro plane listed
    change realDot (position plane.normal) q ≤ (plane.offset : ℝ)
    by_cases normalZero : position plane.normal = 0
    · have bound : realDot (position plane.normal) p ≤ (plane.offset : ℝ) :=
        mem_regionOfPlanes.mp feasible plane listed
      simpa [normalZero, realDot] using bound
    · have member : plane ∈ nonzeroPlanes :=
        Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr listed, normalZero⟩
      have below : planeEvaluation plane q < (plane.offset : ℝ) := Set.mem_iInter₂.mp hq plane member
      exact below.le
  apply interior_maximal contained isOpenNeighborhood
  apply Set.mem_iInter₂.mpr
  intro plane member
  obtain ⟨listed, normal⟩ := Finset.mem_filter.mp member
  exact strict plane (List.mem_toFinset.mp listed) normal

theorem frontier_regionOfPlanes_iff {planes : List Plane} {p : Position} :
    p ∈ frontier (regionOfPlanes planes) ↔
      p ∈ regionOfPlanes planes ∧ ∃ plane ∈ planes, position plane.normal ≠ 0 ∧ onPlane plane p := by
  rw [frontier, (regionOfPlanes_closed planes).closure_eq]
  constructor
  · intro boundary
    refine ⟨boundary.1, ?_⟩
    by_contra noTight
    apply boundary.2
    apply interior_of_strict_planes boundary.1
    intro plane listed normal
    have le : planeEvaluation plane p ≤ (plane.offset : ℝ) := mem_regionOfPlanes.mp boundary.1 plane listed
    exact lt_of_le_of_ne le (fun tight => noTight ⟨plane, listed, normal, tight⟩)
  · rintro ⟨feasible, plane, listed, normal, tight⟩
    refine ⟨feasible, ?_⟩
    intro interiorPoint
    have contained : regionOfPlanes planes ⊆ halfspace plane := fun _ inside =>
      mem_regionOfPlanes.mp inside plane listed
    exact (strict_at_interior normal (interior_mono contained interiorPoint)).ne tight

def supportingFace (planes : List Plane) (plane : Plane) : Set Position :=
  regionOfPlanes planes ∩ {p | onPlane plane p}

private theorem supportingFace_exposed {planes : List Plane} {plane : Plane} (listed : plane ∈ planes) :
    IsExposed ℝ (regionOfPlanes planes) (supportingFace planes plane) := by
  rintro ⟨w, witness⟩
  refine ⟨⟨planeEvaluation plane, planeEvaluation_continuous plane⟩, ?_⟩
  ext p
  constructor
  · intro face
    refine ⟨face.1, fun q feasible => ?_⟩
    change planeEvaluation plane q ≤ planeEvaluation plane p
    rw [show planeEvaluation plane p = (plane.offset : ℝ) from face.2]
    exact mem_regionOfPlanes.mp feasible plane listed
  · intro maximum
    refine ⟨maximum.1, ?_⟩
    have upstream : planeEvaluation plane w ≤ planeEvaluation plane p := maximum.2 w witness.1
    rw [show planeEvaluation plane w = (plane.offset : ℝ) from witness.2] at upstream
    exact le_antisymm (mem_regionOfPlanes.mp maximum.1 plane listed) upstream

/-- The tight vertices retained by the rational filter generate the entire
supporting face, including edges and singleton faces. -/
theorem supportingFace_eq_convexHull {planes : List Plane} {plane : Plane}
    (compact : IsCompact (regionOfPlanes planes)) (listed : plane ∈ planes) :
    supportingFace planes plane = convexHull ℝ (position '' {p | p ∈ facetVertices (feasibleVertices planes) plane}) := by
  have exposed := supportingFace_exposed listed
  have faceConvex : Convex ℝ (supportingFace planes plane) :=
    (regionOfPlanes_convex planes).inter (onPlane_convex plane)
  have equals : supportingFace planes plane ∩ position '' {p | p ∈ feasibleVertices planes} =
      position '' {p | p ∈ facetVertices (feasibleVertices planes) plane} := by
    ext p
    constructor
    · rintro ⟨atFace, ⟨vertex, used, rfl⟩⟩
      exact ⟨vertex, mem_facetVertices.mpr ⟨used, (onPlane_position plane vertex).mp atFace.2⟩, rfl⟩
    · rintro ⟨vertex, used, rfl⟩
      obtain ⟨present, tight⟩ := mem_facetVertices.mp used
      have retained : position vertex ∈ position '' {p | p ∈ feasibleVertices planes} :=
        ⟨vertex, present, rfl⟩
      exact ⟨⟨(feasibleVertices_real_iff.mp retained).1, (onPlane_position plane vertex).mpr tight⟩, retained⟩
  have realHull := closure_convexHull_extremePoints (exposed.isCompact compact) faceConvex
  rw [exposed.isExtreme.extremePoints_eq, ← feasibleVertices_eq_extremePoints, equals] at realHull
  have finite := (List.finite_toSet (facetVertices (feasibleVertices planes) plane)).image position
  rwa [finite.isClosed_convexHull.closure_eq, eq_comm] at realHull

theorem supportingFace_represented {planes : List Plane} {plane : Plane}
    (compact : IsCompact (regionOfPlanes planes)) (listed : plane ∈ planes)
    (large : 3 ≤ (facetVertices (feasibleVertices planes) plane).length) :
    ∃ face ∈ facets planes (feasibleVertices planes),
      supportingFace planes plane = convexHull ℝ (position '' {p | p ∈ face.vertices}) := by
  obtain ⟨face, retained, exactRoster⟩ := facets_represents planes (feasibleVertices planes) listed large
  exact ⟨face, retained, by rw [exactRoster, supportingFace_eq_convexHull compact listed]⟩

/-- The cones over omitted edges, singleton faces and empty faces have
zero three-dimensional measure for any choice of center. -/
theorem supportingFace_cones_null_of_few_vertices {planes : List Plane} {plane : Plane}
    (compact : IsCompact (regionOfPlanes planes)) (listed : plane ∈ planes)
    (few : (facetVertices (feasibleVertices planes) plane).length < 3) (center : Position) :
    volume (⋃ p ∈ supportingFace planes plane, segment ℝ center p) = 0 := by
  let tight := facetVertices (feasibleVertices planes) plane
  let points := center :: tight.map position
  let generator : Fin points.length → Position := fun i => points[i.val]
  have small : points.length < 4 := by
    have count : tight.length < 3 := few
    simp only [points, List.length_cons, List.length_map]
    omega
  have centerIn : center ∈ convexHull ℝ (Set.range generator) :=
    subset_convexHull ℝ _ ⟨⟨0, by simp [points]⟩, rfl⟩
  have faceIn : supportingFace planes plane ⊆ convexHull ℝ (Set.range generator) := by
    rw [supportingFace_eq_convexHull compact listed]
    apply convexHull_mono
    rintro _ ⟨p, retained, rfl⟩
    obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp retained
    have inPoints : i + 1 < points.length := by
      change i < tight.length at bound
      simp only [points, List.length_cons, List.length_map]
      omega
    refine ⟨⟨i + 1, inPoints⟩, ?_⟩
    simpa only [generator, points, List.getElem_cons_succ, List.getElem_map, tight] using congrArg position same
  exact measure_mono_null
    (Set.iUnion₂_subset fun _ member => (convex_convexHull ℝ _).segment_subset centerIn (faceIn member))
    (volume_convexHull_few_vertices generator small)

private theorem evaluation_vertexMean (plane : Plane) (vertices : List Point) :
    planeEvaluation plane (position (vertexMean vertices)) = (1 / (vertices.length : ℝ)) *
      ∑ i : Fin vertices.length, planeEvaluation plane (position vertices[i.val]) := by
  rw [position_vertexMean, ← Fin.sum_univ_fun_getElem vertices position, map_smul, map_sum] <;> rfl

private theorem vertexMean_interior {planes : List Plane}
    (hull : regionOfPlanes planes = convexHull ℝ (position '' {p | p ∈ feasibleVertices planes}))
    (full : (interior (regionOfPlanes planes)).Nonempty) :
    position (vertexMean (feasibleVertices planes)) ∈ interior (regionOfPlanes planes) := by
  obtain ⟨interiorPoint, interiorMem⟩ := full
  let vertices := feasibleVertices planes
  have hasHull : (convexHull ℝ (position '' {p | p ∈ vertices})).Nonempty := by
    rw [← hull]
    exact ⟨interiorPoint, interior_subset interiorMem⟩
  have nonempty : 0 < vertices.length := by
    obtain ⟨_, vertex, listed, _⟩ := convexHull_nonempty_iff.mp hasHull
    obtain ⟨i, bound, _⟩ := List.mem_iff_getElem.mp listed
    exact Nat.zero_lt_of_lt bound
  have feasible (p : Point) (used : p ∈ vertices) : position p ∈ regionOfPlanes planes := by
    rw [hull]
    exact subset_convexHull ℝ _ ⟨p, used, rfl⟩
  have positive : 0 < (vertices.length : ℝ) := by exact_mod_cast nonempty
  apply interior_of_strict_planes (vertexMean_mem_convex (regionOfPlanes_convex planes) vertices nonempty feasible)
  intro plane listed normal
  have clipHalfspace : regionOfPlanes planes ⊆ halfspace plane := fun _ hp =>
    mem_regionOfPlanes.mp hp plane listed
  have below := strict_at_interior normal (interior_mono clipHalfspace interiorMem)
  have oneStrict : ∃ p ∈ vertices, planeEvaluation plane (position p) < (plane.offset : ℝ) := by
    by_contra none
    have allTight : position '' {p | p ∈ vertices} ⊆ {q | onPlane plane q} := by
      rintro _ ⟨p, used, rfl⟩
      exact le_antisymm (mem_regionOfPlanes.mp (feasible p used) plane listed)
        (le_of_not_gt fun strictly => none ⟨p, used, strictly⟩)
    have contained : regionOfPlanes planes ⊆ {q | onPlane plane q} := by
      rw [hull]
      exact convexHull_min allTight (onPlane_convex plane)
    exact below.ne (contained (interior_subset interiorMem))
  obtain ⟨p, retained, strict⟩ := oneStrict
  obtain ⟨i, bound, same⟩ := List.mem_iff_getElem.mp retained
  have sum_lt : (∑ j : Fin vertices.length, planeEvaluation plane (position vertices[j.val])) <
      ∑ _j : Fin vertices.length, (plane.offset : ℝ) :=
    Finset.sum_lt_sum
      (fun j _ => mem_regionOfPlanes.mp (feasible _ (List.getElem_mem j.isLt)) plane listed)
      ⟨⟨i, bound⟩, Finset.mem_univ _, by simpa only [same] using strict⟩
  have scaled := mul_lt_mul_of_pos_left sum_lt (div_pos zero_lt_one positive)
  have constantSum : (∑ _j : Fin vertices.length, (plane.offset : ℝ)) =
      (vertices.length : ℝ) * (plane.offset : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [constantSum, ← mul_assoc, one_div_mul_cancel positive.ne', one_mul] at scaled
  change planeEvaluation plane (position (vertexMean vertices)) < (plane.offset : ℝ)
  rw [evaluation_vertexMean]
  exact scaled

theorem clipped_vertexMean_interior {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (full : affineSpan ℝ (Set.range (vertexPosition (left.planes ++ right.planes))) = ⊤) :
    position (vertexMean (feasibleVertices (left.planes ++ right.planes))) ∈
      interior (tetrahedronRegion left ∩ tetrahedronRegion right) := by
  let planes := left.planes ++ right.planes
  have region : regionOfPlanes planes = tetrahedronRegion left ∩ tetrahedronRegion right :=
    regionOfPlanes_append _ _
  have hull := region.trans (clipped_region_eq_convexHull leftAccepted rightAccepted)
  rw [vertexPosition_range] at hull full
  rw [← region]
  apply vertexMean_interior hull
  rw [hull]
  exact interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr full

end

#print axioms frontier_regionOfPlanes_iff
#print axioms supportingFace_eq_convexHull
#print axioms supportingFace_represented
#print axioms supportingFace_cones_null_of_few_vertices
#print axioms clipped_vertexMean_interior

end SciCert.FEM.SpacetimeOverlayBoundary
