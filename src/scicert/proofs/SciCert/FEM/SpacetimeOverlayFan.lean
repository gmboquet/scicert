import SciCert.FEM.SpacetimeOverlayVolume
import Mathlib.Data.Rat.BigOperators

/-! Interpret the actual list of rational fan pieces as a measurable union.
Indices retain the summand multiplicity, including any zero-volume pieces. -/
namespace SciCert.FEM.SpacetimeOverlayFan

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal
open SciCert.FEM.SpacetimeOverlay
  (Point FanSimplex Tetrahedron lower upper boxesMeet intersectionFan intersectionVolume tetrahedron? simplexVolume
    intersectionFan_support feasibleVertices feasibleVertices_spec vertexMean)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position cast_dot realDot simplexRegion simplexRegion_subset_convex vertexMean_mem_convex
    regionOfPlanes mem_regionOfPlanes regionOfPlanes_convex regionOfPlanes_append tetrahedronRegion
    tetrahedron_region_of_accept)
open SciCert.FEM.SpacetimeOverlayVolume (simplexRegion_measurable simplex_volume)

def fanSimplexRegion (piece : FanSimplex) : Set Position :=
  simplexRegion piece.base piece.first piece.second piece.center

def fanRegion (fan : List FanSimplex) (index : Fin fan.length) : Set Position :=
  fanSimplexRegion fan[index.val]

private theorem fanRegion_measurable (fan : List FanSimplex) (index : Fin fan.length) :
    MeasurableSet (fanRegion fan index) :=
  simplexRegion_measurable _ _ _ _

theorem fan_volume (fan : List FanSimplex)
    (separate : Pairwise fun i j => AEDisjoint volume (fanRegion fan i) (fanRegion fan j)) :
    volume (⋃ i, fanRegion fan i) = ENNReal.ofReal ((fan.map FanSimplex.volume).sum : ℝ) := by
  have positive (i : Fin fan.length) : 0 ≤ (fan[i.val].volume : ℝ) := by
    exact_mod_cast (FanSimplex.volume_nonneg fan[i.val])
  calc
    volume (⋃ i, fanRegion fan i) = ∑ i, volume (fanRegion fan i) := by
      rw [measure_iUnion₀ separate (fun i => (fanRegion_measurable fan i).nullMeasurableSet), tsum_fintype]
    _ = ∑ i : Fin fan.length, ENNReal.ofReal (fan[i.val].volume : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact simplex_volume _ _ _ _
    _ = ENNReal.ofReal (∑ i : Fin fan.length, (fan[i.val].volume : ℝ)) :=
      (ENNReal.ofReal_sum_of_nonneg fun i _ => positive i).symm
    _ = ENNReal.ofReal ((fan.map FanSimplex.volume).sum : ℝ) := by
      rw [← Rat.cast_sum, Fin.sum_univ_fun_getElem]

/-- Geometric obligation for the computed fan. Shared faces may overlap on
null sets. Empty fans consequently require a null intersection. -/
structure IntersectionFanPartition (left right : Tetrahedron) : Prop where
  covers :
    (tetrahedronRegion left ∩ tetrahedronRegion right : Set Position) =ᵐ[volume]
      (⋃ i, fanRegion (intersectionFan left right) i)
  disjoint : Pairwise fun i j => AEDisjoint volume
    (fanRegion (intersectionFan left right) i) (fanRegion (intersectionFan left right) j)

theorem intersection_volume_of_fan_partition {left right : Tetrahedron}
    (partition : IntersectionFanPartition left right) :
    volume (tetrahedronRegion left ∩ tetrahedronRegion right) =
      ENNReal.ofReal (intersectionVolume left right : ℝ) :=
  (measure_congr partition.covers).trans (fan_volume (intersectionFan left right) partition.disjoint)

theorem fan_partition_of_empty {left right : Tetrahedron} (empty : intersectionFan left right = [])
    (null : volume (tetrahedronRegion left ∩ tetrahedronRegion right) = 0) :
    IntersectionFanPartition left right := by
  have noPieces (fan : List FanSimplex) (nil : fan = []) :
      (⋃ i, fanRegion fan i) = ∅ ∧
        Pairwise (fun i j => AEDisjoint volume (fanRegion fan i) (fanRegion fan j)) := by
    subst fan
    haveI : IsEmpty (Fin ([] : List FanSimplex).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨Set.iUnion_of_empty _, fun i _ _ => Fin.elim0 i⟩
  obtain ⟨unionEmpty, disjoint⟩ := noPieces _ empty
  refine ⟨?_, disjoint⟩
  rw [unionEmpty]
  exact ae_eq_empty.mpr null

private def boundingBox (element : Tetrahedron) : Set Position :=
  Set.Icc (position element.lo) (position element.hi)

private theorem position_lower (a b : Point) (i : Fin 3) :
    position (lower a b) i = min (position a i) (position b i) := by
  fin_cases i <;> simp [position, lower, Matrix.cons_val_two]

private theorem position_upper (a b : Point) (i : Fin 3) :
    position (upper a b) i = max (position a i) (position b i) := by
  fin_cases i <;> simp [position, upper, Matrix.cons_val_two]

private theorem tetrahedron_subset_box {a b c d : Point} {element : Tetrahedron}
    (accepted : tetrahedron? a b c d = some element) :
    tetrahedronRegion element ⊆ boundingBox element := by
  have bounds : element.lo = lower (lower a b) (lower c d) ∧
      element.hi = upper (upper a b) (upper c d) := by
    by_cases positive : 0 < simplexVolume a b c d
    · simp [tetrahedron?, guard, positive] at accepted
      subst element
      exact ⟨rfl, rfl⟩
    · simp [tetrahedron?, guard, positive] at accepted
  have loAt (i : Fin 3) : position element.lo i =
      min (min (position a i) (position b i)) (min (position c i) (position d i)) := by
    rw [bounds.1]
    simp only [position_lower]
  have hiAt (i : Fin 3) : position element.hi i =
      max (max (position a i) (position b i)) (max (position c i) (position d i)) := by
    rw [bounds.2]
    simp only [position_upper]
  have first : position a ∈ boundingBox element :=
    ⟨fun i => by simp [loAt, min_le_iff], fun i => by simp [hiAt, le_max_iff]⟩
  have second : position b ∈ boundingBox element :=
    ⟨fun i => by simp [loAt, min_le_iff], fun i => by simp [hiAt, le_max_iff]⟩
  have third : position c ∈ boundingBox element :=
    ⟨fun i => by simp [loAt, min_le_iff], fun i => by simp [hiAt, le_max_iff]⟩
  have fourth : position d ∈ boundingBox element :=
    ⟨fun i => by simp [loAt, min_le_iff], fun i => by simp [hiAt, le_max_iff]⟩
  rw [tetrahedron_region_of_accept accepted]
  exact simplexRegion_subset_convex (convex_Icc _ _) first second third fourth

private theorem boxes_gap (left right : Tetrahedron) (skipped : boxesMeet left right = false) :
    ∃ i : Fin 3, position right.hi i ≤ position left.lo i ∨ position left.hi i ≤ position right.lo i := by
  classical
  unfold boxesMeet at skipped
  have separated : right.hi.x ≤ left.lo.x ∨ left.hi.x ≤ right.lo.x ∨
      right.hi.y ≤ left.lo.y ∨ left.hi.y ≤ right.lo.y ∨
      right.hi.t ≤ left.lo.t ∨ left.hi.t ≤ right.lo.t := by
    simpa only [not_and_or, not_lt] using of_decide_eq_false skipped
  rcases separated with gap | gap | gap | gap | gap | gap
  · exact ⟨0, .inl (show (right.hi.x : ℝ) ≤ (left.lo.x : ℝ) by exact_mod_cast gap)⟩
  · exact ⟨0, .inr (show (left.hi.x : ℝ) ≤ (right.lo.x : ℝ) by exact_mod_cast gap)⟩
  · exact ⟨1, .inl (show (right.hi.y : ℝ) ≤ (left.lo.y : ℝ) by exact_mod_cast gap)⟩
  · exact ⟨1, .inr (show (left.hi.y : ℝ) ≤ (right.lo.y : ℝ) by exact_mod_cast gap)⟩
  · exact ⟨2, .inl (show (right.hi.t : ℝ) ≤ (left.lo.t : ℝ) by exact_mod_cast gap)⟩
  · exact ⟨2, .inr (show (left.hi.t : ℝ) ≤ (right.lo.t : ℝ) by exact_mod_cast gap)⟩

private theorem separated_boxes_null {left right : Tetrahedron} {i : Fin 3}
    (gap : position right.hi i ≤ position left.lo i) :
    volume (boundingBox left ∩ boundingBox right) = 0 := by
  have sliceNull : volume ((Function.eval i : Position → ℝ) ⁻¹' ({position left.lo i} : Set ℝ)) = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin 3 => (volume : Measure ℝ)) (measure_singleton _)
  apply measure_mono_null _ sliceNull
  intro p inBoth
  have lowerBound : position left.lo i ≤ p i := inBoth.1.1 i
  have upperBound : p i ≤ position right.hi i := inBoth.2.2 i
  exact Set.mem_singleton_iff.mpr (le_antisymm (upperBound.trans gap) lowerBound)

/-- The bounding-box shortcut covers both a positive gap and boundary
contact on any registered coordinate axis. -/
theorem fan_partition_of_boxes_disjoint {a b c d e f g h : Point} {left right : Tetrahedron}
    (leftAccepted : tetrahedron? a b c d = some left) (rightAccepted : tetrahedron? e f g h = some right)
    (skipped : boxesMeet left right = false) : IntersectionFanPartition left right := by
  have empty : intersectionFan left right = [] := by simp [intersectionFan, skipped]
  obtain ⟨i, gap | gap⟩ := boxes_gap left right skipped
  · exact fan_partition_of_empty empty (measure_mono_null
      (Set.inter_subset_inter (tetrahedron_subset_box leftAccepted) (tetrahedron_subset_box rightAccepted))
      (separated_boxes_null gap))
  · have null : volume (boundingBox left ∩ boundingBox right) = 0 := by
      rw [Set.inter_comm]
      exact separated_boxes_null gap
    exact fan_partition_of_empty empty (measure_mono_null
      (Set.inter_subset_inter (tetrahedron_subset_box leftAccepted) (tetrahedron_subset_box rightAccepted)) null)

/-- Every emitted tetrahedron lies in the clip. Its three facet vertices
are feasible, and the common center is the mean of feasible vertices. -/
theorem intersectionFan_region_subset (left right : Tetrahedron) (index : Fin (intersectionFan left right).length) :
    fanRegion (intersectionFan left right) index ⊆ tetrahedronRegion left ∩ tetrahedronRegion right := by
  let planes := left.planes ++ right.planes
  let vertices := feasibleVertices planes
  let piece := (intersectionFan left right)[index.val]
  have present : piece ∈ intersectionFan left right := List.getElem_mem index.isLt
  obtain ⟨count, center, base, first, second, _⟩ := intersectionFan_support left right present
  have feasible (p : Point) (listed : p ∈ vertices) : position p ∈ regionOfPlanes planes := by
    apply mem_regionOfPlanes.mpr
    intro plane original
    have exactBound := (feasibleVertices_spec.mp listed).1 plane original
    change realDot (position plane.normal) (position p) ≤ (plane.offset : ℝ)
    rw [← cast_dot]
    exact_mod_cast exactBound
  have convex := regionOfPlanes_convex planes
  have centerInside : position piece.center ∈ regionOfPlanes planes := by
    rw [center]
    exact vertexMean_mem_convex convex vertices ((by decide : 0 < 4).trans_le count) feasible
  change simplexRegion piece.base piece.first piece.second piece.center ⊆
    regionOfPlanes left.planes ∩ regionOfPlanes right.planes
  rw [← regionOfPlanes_append]
  exact simplexRegion_subset_convex convex (feasible _ base) (feasible _ first) (feasible _ second) centerInside

theorem fan_partition_of_null_clip {left right : Tetrahedron}
    (null : volume (tetrahedronRegion left ∩ tetrahedronRegion right) = 0) :
    IntersectionFanPartition left right := by
  have unionNull : volume (⋃ i, fanRegion (intersectionFan left right) i) = 0 :=
    measure_mono_null (Set.iUnion_subset (intersectionFan_region_subset left right)) null
  refine ⟨(ae_eq_empty.mpr null).trans (ae_eq_empty.mpr unionNull).symm, ?_⟩
  intro i j _
  exact measure_mono_null (Set.inter_subset_left.trans (intersectionFan_region_subset left right i)) null

end

#print axioms fan_volume
#print axioms intersection_volume_of_fan_partition
#print axioms fan_partition_of_boxes_disjoint
#print axioms intersectionFan_region_subset
#print axioms fan_partition_of_null_clip

end SciCert.FEM.SpacetimeOverlayFan
