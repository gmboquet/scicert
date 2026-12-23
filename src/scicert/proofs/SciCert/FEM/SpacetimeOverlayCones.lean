import SciCert.FEM.SpacetimeOverlayBoundary
import Mathlib.Data.List.Nodup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Abel

/-! Radial coverage and uniqueness from the interior of a compact convex
clip. The overlap of two boundary cones can occur only at the center or
along the cone over the intersection of their boundary sets. -/
namespace SciCert.FEM.SpacetimeOverlayCones

open Set MeasureTheory
open scoped Topology
open SciCert.FEM.SpacetimeOverlay
  (Point Plane Tetrahedron ClippedFacet facets facetVertices facets_spec facets_vertices_nodup
    feasibleVertices vertexMean tetrahedron? boxesMeet intersectionVolume intersectionFan)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position halfspace tetrahedronRegion tetrahedron_planes_nonzero
    regionOfPlanes mem_regionOfPlanes regionOfPlanes_convex regionOfPlanes_append)
open SciCert.FEM.SpacetimeOverlayVertices (onPlane onPlane_position)
open SciCert.FEM.SpacetimeOverlayVolume (tetrahedronRegion_compact)
open SciCert.FEM.SpacetimeOverlayFan (intersection_volume_of_fan_partition fan_partition_of_boxes_disjoint)
open SciCert.FEM.SpacetimeOverlayPolytope (vertexPosition fan_partition_of_few_vertices)
open SciCert.FEM.SpacetimeOverlayBoundary
  (planeEvaluation strict_at_interior supportingFace frontier_regionOfPlanes_iff supportingFace_eq_convexHull
    supportingFace_represented supportingFace_cones_null_of_few_vertices clipped_vertexMean_interior)

noncomputable section

def radialCone (center : Position) (face : Set Position) : Set Position :=
  ⋃ p ∈ face, segment ℝ center p

theorem mem_radialCone {center p : Position} {face : Set Position} :
    p ∈ radialCone center face ↔ ∃ endpoint ∈ face, p ∈ segment ℝ center endpoint := by
  simp [radialCone]

private theorem last_point_on_ray {clip : Set Position} (compact : IsCompact clip)
    (center direction : Position) (nonzero : direction ≠ 0) (start : ℝ) (nonnegative : 0 ≤ start)
    (inside : center + start • direction ∈ clip) :
    ∃ step : ℝ, start ≤ step ∧ center + step • direction ∈ frontier clip := by
  let ray : ℝ → Position := fun t => center + t • direction
  let reachable := Ici (0 : ℝ) ∩ ray ⁻¹' clip
  have continuousRay : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have closed : IsClosed reachable := isClosed_Ici.inter (compact.isClosed.preimage continuousRay)
  have startMem : start ∈ reachable := ⟨nonnegative, inside⟩
  have bounded : BddAbove reachable := by
    obtain ⟨radius, within⟩ := compact.isBounded.subset_ball center
    refine ⟨radius / ‖direction‖, ?_⟩
    intro t available
    have bound : dist (center + t • direction) center < radius := within available.2
    have displacement : center + t • direction - center = t • direction := by abel
    rw [dist_eq_norm, displacement, norm_smul, Real.norm_eq_abs, abs_of_nonneg available.1] at bound
    exact (le_div_iff₀ (norm_pos_iff.mpr nonzero)).mpr bound.le
  have endpoint : sSup reachable ∈ reachable := closed.csSup_mem ⟨start, startMem⟩ bounded
  refine ⟨sSup reachable, le_csSup bounded startMem, ?_⟩
  rw [frontier, compact.isClosed.closure_eq]
  refine ⟨endpoint.2, ?_⟩
  intro interiorPoint
  have neighborhood : ray ⁻¹' interior clip ∈ 𝓝 (sSup reachable) :=
    (isOpen_interior.preimage continuousRay).mem_nhds interiorPoint
  obtain ⟨ε, positive, around⟩ := Metric.mem_nhds_iff.mp neighborhood
  have small : sSup reachable + ε / 2 ∈ Metric.ball (sSup reachable) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos positive)]
    linarith
  have rayInterior : ray (sSup reachable + ε / 2) ∈ interior clip := around small
  have rayInside : ray (sSup reachable + ε / 2) ∈ clip := interior_subset rayInterior
  have tooFar : sSup reachable + ε / 2 ∈ reachable :=
    ⟨add_nonneg endpoint.1 (half_pos positive).le, rayInside⟩
  have largest := le_csSup bounded tooFar
  linarith

/-- Extend each ray from an interior center until it reaches the frontier.
The intervening segment remains in the compact convex clip. -/
theorem clip_eq_frontier_cone {clip : Set Position} {center : Position}
    (compact : IsCompact clip) (convex : Convex ℝ clip) (interiorCenter : center ∈ interior clip) :
    clip = radialCone center (frontier clip) := by
  have centerIn : center ∈ clip := interior_subset interiorCenter
  apply Subset.antisymm
  · intro p feasible
    by_cases atCenter : p = center
    · subst p
      let direction : Position := fun _ => 1
      have nonzero : direction ≠ 0 := by
        intro zero
        have axis := congrFun zero (0 : Fin 3)
        exact one_ne_zero axis
      have initial : center + (0 : ℝ) • direction ∈ clip := by simpa using centerIn
      obtain ⟨t, _, onBoundary⟩ := last_point_on_ray compact center direction nonzero 0 le_rfl initial
      exact mem_radialCone.mpr ⟨_, onBoundary, left_mem_segment ℝ _ _⟩
    · let direction := p - center
      have initial : center + (1 : ℝ) • direction ∈ clip := by
        change center + (1 : ℝ) • (p - center) ∈ clip
        rw [one_smul, add_comm, sub_add_cancel]
        exact feasible
      obtain ⟨t, atLeastOne, onBoundary⟩ := last_point_on_ray compact center direction
        (sub_ne_zero.mpr atCenter) 1 zero_le_one initial
      have positive : 0 < t := zero_lt_one.trans_le atLeastOne
      refine mem_radialCone.mpr ⟨_, onBoundary, 1 - 1 / t, 1 / t,
        sub_nonneg.mpr ((div_le_one₀ positive).mpr atLeastOne), (div_pos zero_lt_one positive).le,
        by ring, ?_⟩
      funext i
      simp only [direction, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [positive.ne'] <;> ring
  · intro p inCone
    obtain ⟨endpoint, boundary, between⟩ := mem_radialCone.mp inCone
    have endpointIn : endpoint ∈ clip := frontier_subset_iff_isClosed.mpr compact.isClosed boundary
    exact convex.segment_subset centerIn endpointIn between

private theorem segment_displacement {a b : ℝ} {center endpoint point : Position}
    (total : a + b = 1) (reconstruct : a • center + b • endpoint = point) :
    point - center = b • (endpoint - center) := by
  rw [← reconstruct]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (center i) * total

private theorem shorter_ray_in_openSegment {center longer shorter : Position} {a b : ℝ}
    (positive : 0 < a) (strict : a < b)
    (radial : a • (longer - center) = b • (shorter - center)) :
    shorter ∈ openSegment ℝ center longer := by
  have bPositive : 0 < b := positive.trans strict
  refine ⟨1 - a / b, a / b, sub_pos.mpr ((div_lt_one₀ bPositive).mpr strict),
    div_pos positive bPositive, by ring, ?_⟩
  funext i
  have coordinate := congrFun radial i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at coordinate ⊢
  field_simp [bPositive.ne'] <;> linear_combination coordinate

/-- A point distinct from the center determines a unique frontier point on
its radial segment. -/
theorem frontier_endpoint_unique {clip : Set Position} {center point p q : Position}
    (convex : Convex ℝ clip) (interiorCenter : center ∈ interior clip)
    (pFrontier : p ∈ frontier clip) (qFrontier : q ∈ frontier clip)
    (pSegment : point ∈ segment ℝ center p) (qSegment : point ∈ segment ℝ center q)
    (offCenter : point ≠ center) : p = q := by
  obtain ⟨_, a, _, aNonnegative, pTotal, pReconstruct⟩ := pSegment
  obtain ⟨_, b, _, bNonnegative, qTotal, qReconstruct⟩ := qSegment
  have pStep := segment_displacement pTotal pReconstruct
  have qStep := segment_displacement qTotal qReconstruct
  have aNonzero : a ≠ 0 := fun zero => offCenter (sub_eq_zero.mp (by simpa [zero] using pStep))
  have bNonzero : b ≠ 0 := fun zero => offCenter (sub_eq_zero.mp (by simpa [zero] using qStep))
  have equalRay := pStep.symm.trans qStep
  rcases lt_trichotomy a b with less | same | greater
  · have near : q ∈ interior clip := convex.openSegment_interior_closure_subset_interior interiorCenter
      (frontier_subset_closure pFrontier)
      (shorter_ray_in_openSegment (lt_of_le_of_ne aNonnegative aNonzero.symm) less equalRay)
    exact (qFrontier.2 near).elim
  · rw [same] at equalRay
    funext i
    have coordinate := congrFun equalRay i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at coordinate
    have shift := mul_left_cancel₀ bNonzero coordinate
    linarith
  · have near : p ∈ interior clip := convex.openSegment_interior_closure_subset_interior interiorCenter
      (frontier_subset_closure qFrontier)
      (shorter_ray_in_openSegment (lt_of_le_of_ne bNonnegative bNonzero.symm) greater equalRay.symm)
    exact (pFrontier.2 near).elim

theorem radialCone_inter_subset {clip first second : Set Position} {center : Position}
    (convex : Convex ℝ clip) (interiorCenter : center ∈ interior clip)
    (firstBoundary : first ⊆ frontier clip) (secondBoundary : second ⊆ frontier clip) :
    radialCone center first ∩ radialCone center second ⊆ {center} ∪ radialCone center (first ∩ second) := by
  rintro point ⟨firstCone, secondCone⟩
  by_cases atCenter : point = center
  · exact .inl (mem_singleton_iff.mpr atCenter)
  · obtain ⟨p, pFace, pSegment⟩ := mem_radialCone.mp firstCone
    obtain ⟨q, qFace, qSegment⟩ := mem_radialCone.mp secondCone
    have same := frontier_endpoint_unique convex interiorCenter (firstBoundary pFace) (secondBoundary qFace)
      pSegment qSegment atCenter
    exact .inr (mem_radialCone.mpr ⟨p, ⟨pFace, same.symm ▸ qFace⟩, pSegment⟩)

private theorem normalized_plane_eq_one {plane : Plane} {center p : Position}
    (gap : (plane.offset : ℝ) - planeEvaluation plane center ≠ 0) :
    planeEvaluation plane (p - center) / ((plane.offset : ℝ) - planeEvaluation plane center) = 1 ↔
      onPlane plane p := by
  rw [div_eq_iff gap, one_mul, map_sub, sub_left_inj] <;> rfl

private theorem face_subset_frontier {planes : List Plane} {plane : Plane} (listed : plane ∈ planes)
    (nonzero : position plane.normal ≠ 0) : supportingFace planes plane ⊆ frontier (regionOfPlanes planes) := by
  intro _ member
  exact frontier_regionOfPlanes_iff.mpr ⟨member.1, plane, listed, nonzero, member.2⟩

/-- Distinct tight vertex rosters give distinct supporting hyperplanes.
On two simultaneous boundary planes the linear evaluations of the ray
displacement, normalized by the center-to-plane gaps, coincide. -/
private theorem supporting_cones_disjoint {planes : List Plane} {center : Position} {a b : Plane}
    (interiorCenter : center ∈ interior (regionOfPlanes planes))
    (aListed : a ∈ planes) (bListed : b ∈ planes)
    (aNormal : position a.normal ≠ 0) (bNormal : position b.normal ≠ 0)
    (distinct : facetVertices (feasibleVertices planes) a ≠ facetVertices (feasibleVertices planes) b) :
    AEDisjoint volume (radialCone center (supportingFace planes a)) (radialCone center (supportingFace planes b)) := by
  let gapA := (a.offset : ℝ) - planeEvaluation a center
  let gapB := (b.offset : ℝ) - planeEvaluation b center
  have gapPositive (plane : Plane) (listed : plane ∈ planes) (normal : position plane.normal ≠ 0) :
      0 < (plane.offset : ℝ) - planeEvaluation plane center := by
    have within : regionOfPlanes planes ⊆ halfspace plane := fun _ member =>
      mem_regionOfPlanes.mp member plane listed
    exact sub_pos.mpr (strict_at_interior normal (interior_mono within interiorCenter))
  have liveA : gapA ≠ 0 := (gapPositive a aListed aNormal).ne'
  have liveB : gapB ≠ 0 := (gapPositive b bListed bNormal).ne'
  let difference : Position →ₗ[ℝ] ℝ := gapA⁻¹ • planeEvaluation a - gapB⁻¹ • planeEvaluation b
  have evaluates (q : Position) :
      difference q = planeEvaluation a q / gapA - planeEvaluation b q / gapB := by
    simp only [difference, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have differenceNonzero : difference ≠ 0 := by
    intro zero
    apply distinct
    unfold facetVertices
    apply List.filter_congr
    intro p _
    apply Bool.eq_iff_iff.mpr
    have atPoint : difference (position p - center) = 0 := by simp [zero]
    have same := sub_eq_zero.mp ((evaluates (position p - center)).symm.trans atPoint)
    have sameTight : onPlane a (position p) ↔ onPlane b (position p) := by
      rw [← normalized_plane_eq_one liveA, ← normalized_plane_eq_one liveB]
      rw [same]
    simpa only [decide_eq_true_eq, ← onPlane_position] using sameTight
  have kernelProper : LinearMap.ker difference ≠ ⊤ := fun top =>
    differenceNonzero (LinearMap.ker_eq_top.mp top)
  have kernelNull : volume (↑(LinearMap.ker difference) : Set Position) = 0 :=
    Measure.addHaar_submodule volume _ kernelProper
  have planeNull :
      volume ((fun p : Position => p - center) ⁻¹' (↑(LinearMap.ker difference) : Set Position)) = 0 := by
    simpa only [sub_eq_add_neg, measure_preimage_add_right] using kernelNull
  have sharedNull : volume (radialCone center (supportingFace planes a ∩ supportingFace planes b)) = 0 := by
    apply measure_mono_null _ planeNull
    intro p member
    obtain ⟨q, faces, ⟨_, t, _, _, total, together⟩⟩ := mem_radialCone.mp member
    have qa : planeEvaluation a (q - center) / gapA = 1 := (normalized_plane_eq_one liveA).mpr faces.1.2
    have qb : planeEvaluation b (q - center) / gapB = 1 := (normalized_plane_eq_one liveB).mpr faces.2.2
    have atEndpoint : difference (q - center) = 0 := by rw [evaluates, qa, qb, sub_self]
    change p - center ∈ LinearMap.ker difference
    apply LinearMap.mem_ker.mpr
    rw [segment_displacement total together, map_smul, atEndpoint, smul_zero]
  exact measure_mono_null
    (radialCone_inter_subset (regionOfPlanes_convex planes) interiorCenter
      (face_subset_frontier aListed aNormal) (face_subset_frontier bListed bNormal))
    (measure_union_null (measure_singleton center) sharedNull)

def facetCone (planes : List Plane) (center : Position) (i : Fin (facets planes (feasibleVertices planes)).length) :
    Set Position :=
  let facet := (facets planes (feasibleVertices planes))[i.val]
  radialCone center (supportingFace planes facet.plane)

private theorem region_ae_eq_facetCones (planes : List Plane) {center : Position}
    (compact : IsCompact (regionOfPlanes planes)) (interiorCenter : center ∈ interior (regionOfPlanes planes)) :
    regionOfPlanes planes =ᵐ[volume] (⋃ i, facetCone planes center i) := by
  let omitted : Fin planes.length → Set Position := fun i =>
    let plane := planes[i.val]
    if (facetVertices (feasibleVertices planes) plane).length < 3 then radialCone center (supportingFace planes plane)
    else ∅
  have omittedNull : volume (⋃ i, omitted i) = 0 := by
    apply measure_iUnion_null
    intro i
    let plane := planes[i.val]
    have listed : plane ∈ planes := List.getElem_mem i.isLt
    change volume (if (facetVertices (feasibleVertices planes) plane).length < 3 then
      radialCone center (supportingFace planes plane) else ∅) = 0
    by_cases few : (facetVertices (feasibleVertices planes) plane).length < 3
    · have null : volume (radialCone center (supportingFace planes plane)) = 0 :=
        supportingFace_cones_null_of_few_vertices compact listed few center
      simpa only [if_pos few] using null
    · simp only [if_neg few, measure_empty]
  have covering : regionOfPlanes planes ⊆ (⋃ i, facetCone planes center i) ∪ (⋃ i, omitted i) := by
    intro p feasible
    have inCone : p ∈ radialCone center (frontier (regionOfPlanes planes)) := by
      rw [← clip_eq_frontier_cone compact (regionOfPlanes_convex planes) interiorCenter]
      exact feasible
    obtain ⟨q, onFrontier, between⟩ := mem_radialCone.mp inCone
    obtain ⟨qInside, plane, listed, _, onPlaneQ⟩ := frontier_regionOfPlanes_iff.mp onFrontier
    have qFace : q ∈ supportingFace planes plane := ⟨qInside, onPlaneQ⟩
    by_cases few : (facetVertices (feasibleVertices planes) plane).length < 3
    · obtain ⟨i, bound, original⟩ := List.mem_iff_getElem.mp listed
      have present : p ∈ omitted ⟨i, bound⟩ := by
        change p ∈ (if (facetVertices (feasibleVertices planes) planes[i]).length < 3 then
          radialCone center (supportingFace planes planes[i]) else ∅)
        rw [original, if_pos few]
        exact mem_radialCone.mpr ⟨q, qFace, between⟩
      exact .inr (Set.mem_iUnion.mpr ⟨_, present⟩)
    · obtain ⟨face, retained, realFace⟩ :=
        supportingFace_represented compact listed (Nat.le_of_not_gt few)
      obtain ⟨originalPlane, roster, _, _⟩ := facets_spec planes (feasibleVertices planes) retained
      have sameFace : supportingFace planes face.plane = supportingFace planes plane := by
        rw [supportingFace_eq_convexHull compact originalPlane, ← roster, ← realFace]
      obtain ⟨i, bound, selected⟩ := List.mem_iff_getElem.mp retained
      have present : p ∈ facetCone planes center ⟨i, bound⟩ := by
        unfold facetCone
        dsimp only
        rw [selected, sameFace]
        exact mem_radialCone.mpr ⟨q, qFace, between⟩
      exact .inl (Set.mem_iUnion.mpr ⟨_, present⟩)
  have contained : (⋃ i, facetCone planes center i) ⊆ regionOfPlanes planes := by
    intro p member
    obtain ⟨i, present⟩ := Set.mem_iUnion.mp member
    obtain ⟨_, face, between⟩ := mem_radialCone.mp present
    exact (regionOfPlanes_convex planes).segment_subset (interior_subset interiorCenter) face.1 between
  exact ae_eq_set.mpr ⟨measure_mono_null (fun _ outside => (covering outside.1).resolve_left outside.2) omittedNull,
    by rw [Set.diff_eq_empty.mpr contained, measure_empty]⟩

private theorem facetCones_pairwise_disjoint (planes : List Plane) {center : Position}
    (interiorCenter : center ∈ interior (regionOfPlanes planes))
    (normals : ∀ plane ∈ planes, position plane.normal ≠ 0) :
    Pairwise fun i j => AEDisjoint volume (facetCone planes center i) (facetCone planes center j) := by
  intro i j different
  let faces := facets planes (feasibleVertices planes)
  let faceA := faces[i.val]
  let faceB := faces[j.val]
  obtain ⟨listA, verticesA, _, _⟩ := facets_spec planes (feasibleVertices planes) (List.getElem_mem i.isLt)
  obtain ⟨listB, verticesB, _, _⟩ := facets_spec planes (feasibleVertices planes) (List.getElem_mem j.isLt)
  have differentRoster :
      facetVertices (feasibleVertices planes) faceA.plane ≠ facetVertices (feasibleVertices planes) faceB.plane := by
    intro same
    apply different
    have rosterEq : faceA.vertices = faceB.vertices := verticesA.trans (same.trans verticesB.symm)
    have indexA : i.val < (faces.map ClippedFacet.vertices).length := by
      rw [List.length_map]
      exact i.isLt
    have indexB : j.val < (faces.map ClippedFacet.vertices).length := by
      rw [List.length_map]
      exact j.isLt
    have mapped : (faces.map ClippedFacet.vertices)[i.val]'indexA = (faces.map ClippedFacet.vertices)[j.val]'indexB := by
      simpa only [List.getElem_map] using rosterEq
    exact Fin.ext ((facets_vertices_nodup planes (feasibleVertices planes)).getElem_inj_iff.mp mapped)
  exact supporting_cones_disjoint interiorCenter listA listB (normals _ listA) (normals _ listB) differentRoster

/-- For a full-dimensional accepted clip the runtime's whole retained
facets already give a radial partition up to volume zero. Triangulation
within each facet is a separate geometric obligation. -/
theorem clipped_facetCones_partition {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (full : affineSpan ℝ (Set.range (vertexPosition (left.planes ++ right.planes))) = ⊤) :
    let planes := left.planes ++ right.planes
    let center := position (vertexMean (feasibleVertices planes))
    ((tetrahedronRegion left ∩ tetrahedronRegion right : Set Position) =ᵐ[volume] (⋃ i, facetCone planes center i)) ∧
      Pairwise fun i j => AEDisjoint volume (facetCone planes center i) (facetCone planes center j) := by
  let planes := left.planes ++ right.planes
  let center := position (vertexMean (feasibleVertices planes))
  have clipRegion : regionOfPlanes planes = tetrahedronRegion left ∩ tetrahedronRegion right :=
    regionOfPlanes_append _ _
  have compact : IsCompact (regionOfPlanes planes) := by
    rw [clipRegion]
    exact (tetrahedronRegion_compact leftAccepted).inter (tetrahedronRegion_compact rightAccepted)
  have interiorCenter : center ∈ interior (regionOfPlanes planes) := by
    rw [clipRegion]
    exact clipped_vertexMean_interior leftAccepted rightAccepted full
  have normals : ∀ plane ∈ planes, position plane.normal ≠ 0 := by
    intro plane listed
    rcases List.mem_append.mp listed with fromLeft | fromRight
    · exact tetrahedron_planes_nonzero leftAccepted plane fromLeft
    · exact tetrahedron_planes_nonzero rightAccepted plane fromRight
  have covers := region_ae_eq_facetCones planes compact interiorCenter
  rw [clipRegion] at covers
  exact ⟨covers, facetCones_pairwise_disjoint planes interiorCenter normals⟩

theorem full_clip_fan_guards {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (full : affineSpan ℝ (Set.range (vertexPosition (left.planes ++ right.planes))) = ⊤) :
    boxesMeet left right = true ∧ 4 ≤ (feasibleVertices (left.planes ++ right.planes)).length := by
  have positive : 0 < volume (tetrahedronRegion left ∩ tetrahedronRegion right) :=
    Measure.measure_pos_of_nonempty_interior volume ⟨_, clipped_vertexMean_interior leftAccepted rightAccepted full⟩
  constructor
  · cases box : boxesMeet left right with
    | false =>
      have volumeEq := intersection_volume_of_fan_partition
        (fan_partition_of_boxes_disjoint leftAccepted rightAccepted box)
      have null : volume (tetrahedronRegion left ∩ tetrahedronRegion right) = 0 := by
        rw [volumeEq]
        simp [intersectionVolume, intersectionFan, box]
      exact (positive.ne' null).elim
    | true => rfl
  · by_cases few : (feasibleVertices (left.planes ++ right.planes)).length < 4
    · have volumeEq := intersection_volume_of_fan_partition
        (fan_partition_of_few_vertices leftAccepted rightAccepted few)
      have null : volume (tetrahedronRegion left ∩ tetrahedronRegion right) = 0 := by
        rw [volumeEq]
        simp [intersectionVolume, intersectionFan, few]
      exact (positive.ne' null).elim
    · exact Nat.le_of_not_gt few

end

#print axioms clip_eq_frontier_cone
#print axioms frontier_endpoint_unique
#print axioms radialCone_inter_subset
#print axioms clipped_facetCones_partition
#print axioms full_clip_fan_guards

end SciCert.FEM.SpacetimeOverlayCones
