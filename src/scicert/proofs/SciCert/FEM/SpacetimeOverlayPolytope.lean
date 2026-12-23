import SciCert.FEM.SpacetimeOverlayFan
import SciCert.FEM.SpacetimeOverlayVertices
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! The real clipped region of two accepted tetrahedra is the convex hull
of the runtime vertex list. A hull with fewer than four vertices lies in a
strict affine subspace of physical space-time. -/
namespace SciCert.FEM.SpacetimeOverlayPolytope

open Set MeasureTheory
open SciCert.FEM.SpacetimeOverlay (Plane Point Tetrahedron feasibleVertices tetrahedron? intersectionFan)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position regionOfPlanes regionOfPlanes_convex regionOfPlanes_append tetrahedronRegion)
open SciCert.FEM.SpacetimeOverlayVertices (feasibleVertices_eq_extremePoints)
open SciCert.FEM.SpacetimeOverlayVolume (tetrahedronRegion_compact)
open SciCert.FEM.SpacetimeOverlayFan (IntersectionFanPartition fan_partition_of_empty fan_partition_of_null_clip)

noncomputable section

def vertexPosition (planes : List Plane) (index : Fin (feasibleVertices planes).length) : Position :=
  position ((feasibleVertices planes)[index.val])

theorem vertexPosition_range (planes : List Plane) :
    Set.range (vertexPosition planes) = position '' {p | p ∈ feasibleVertices planes} := by
  ext x
  constructor
  · rintro ⟨index, rfl⟩
    exact ⟨_, List.getElem_mem index.isLt, rfl⟩
  · rintro ⟨p, retained, rfl⟩
    obtain ⟨index, bound, exactPoint⟩ := List.mem_iff_getElem.mp retained
    exact ⟨⟨index, bound⟩, congrArg position exactPoint⟩

private theorem region_eq_convexHull (planes : List Plane)
    (compact : IsCompact (regionOfPlanes planes)) :
    regionOfPlanes planes = convexHull ℝ (Set.range (vertexPosition planes)) := by
  have extremePoints :
      (regionOfPlanes planes).extremePoints ℝ = Set.range (vertexPosition planes) :=
    (feasibleVertices_eq_extremePoints planes).symm.trans (vertexPosition_range planes).symm
  have finite : (Set.range (vertexPosition planes)).Finite := Set.finite_range _
  have hull := closure_convexHull_extremePoints compact (regionOfPlanes_convex planes)
  rw [extremePoints, finite.isClosed_convexHull.closure_eq] at hull
  exact hull.symm

theorem clipped_region_eq_convexHull {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right) :
    tetrahedronRegion left ∩ tetrahedronRegion right =
      convexHull ℝ (Set.range (vertexPosition (left.planes ++ right.planes))) := by
  have compact : IsCompact (regionOfPlanes left.planes ∩ regionOfPlanes right.planes) :=
    (tetrahedronRegion_compact leftAccepted).inter (tetrahedronRegion_compact rightAccepted)
  change (regionOfPlanes left.planes ∩ regionOfPlanes right.planes) = _
  rw [← regionOfPlanes_append]
  apply region_eq_convexHull
  rw [regionOfPlanes_append]
  exact compact

theorem volume_convexHull_few_vertices {n : ℕ} (points : Fin n → Position) (few : n < 4) :
    volume (convexHull ℝ (Set.range points)) = 0 := by
  cases n with
  | zero => simp [Set.range_eq_empty, convexHull_empty]
  | succ n =>
    have proper : affineSpan ℝ (Set.range points) ≠ ⊤ := by
      intro full
      have directions : vectorSpan ℝ (Set.range points) = ⊤ :=
        AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Position Position full
      have dimension := finrank_vectorSpan_range_add_one_le ℝ points
      rw [directions] at dimension
      have fullDimension : Module.finrank ℝ Position = 3 := by
        change Module.finrank ℝ (Fin 3 → ℝ) = 3
        simp
      rw [finrank_top, fullDimension, Fintype.card_fin] at dimension
      omega
    exact measure_mono_null (convexHull_subset_affineSpan _)
      (Measure.addHaar_affineSubspace volume _ proper)

/-- The early zero-volume branch is sound for any two accepted tetrahedra
whose exact clipping enumerates fewer than four vertices. -/
theorem fan_partition_of_few_vertices {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (few : (feasibleVertices (left.planes ++ right.planes)).length < 4) :
    IntersectionFanPartition left right := by
  have empty : intersectionFan left right = [] := by simp [intersectionFan, few]
  have null : volume (tetrahedronRegion left ∩ tetrahedronRegion right) = 0 := by
    rw [clipped_region_eq_convexHull leftAccepted rightAccepted]
    exact volume_convexHull_few_vertices _ few
  exact fan_partition_of_empty empty null

/-- Every lower-dimensional clip has a null fan, including coplanar clips
whose vertex count bypasses the early zero branch. -/
theorem fan_partition_of_lower_dimensional_clip {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (proper : affineSpan ℝ (Set.range (vertexPosition (left.planes ++ right.planes))) ≠ ⊤) :
    IntersectionFanPartition left right := by
  apply fan_partition_of_null_clip
  rw [clipped_region_eq_convexHull leftAccepted rightAccepted]
  exact measure_mono_null (convexHull_subset_affineSpan _)
    (Measure.addHaar_affineSubspace volume _ proper)

end

#print axioms clipped_region_eq_convexHull
#print axioms fan_partition_of_few_vertices
#print axioms fan_partition_of_lower_dimensional_clip

end SciCert.FEM.SpacetimeOverlayPolytope
