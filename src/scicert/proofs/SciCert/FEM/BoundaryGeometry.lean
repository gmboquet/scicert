import SciCert.FEM.RT0Assembly
import Mathlib.Analysis.Normed.Operator.Banach

/-! Actual physical boundary traces derived from finite vertex geometry.
No boundary-position, trace-zero or compact-test equation is supplied as an
axiom. Strict separation of one facet vertex excludes every strict barycentric
facet point from another cell; continuity handles the closed facet. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

def barycenter (n : Nat) : Coordinates n := fun _ => ((n : ℝ)+1)⁻¹

theorem barycentric_barycenter (n : Nat) (i : Fin (n+1)) :
    barycentric (barycenter n) i=((n : ℝ)+1)⁻¹ := by
  refine Fin.cases ?_ (fun _ => rfl) i
  change 1-(∑ _ : Fin n,((n : ℝ)+1)⁻¹)=_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have positive : (0 : ℝ)<(n : ℝ)+1 := by positivity
  field_simp
  ring

theorem barycentric_combo {n : Nat} (x y : Coordinates n) (t : ℝ) (i : Fin (n+1)) :
    barycentric ((1-t) • x+t • y) i=(1-t)*barycentric x i+t*barycentric y i := by
  refine Fin.cases ?_ (fun _ => rfl) i
  simp only [barycentric,Fin.cases_zero,height,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem barycentric_approach_positive {n : Nat} {x : Coordinates n} (inside : x ∈ reference n)
    {t : ℝ} (positive : 0<t) (below : t ≤ 1) (i : Fin (n+1)) :
    0<barycentric ((1-t) • x+t • barycenter n) i := by
  rw [barycentric_combo,barycentric_barycenter]
  have original := (barycentric_nonnegative x).mp inside i
  have first := mul_nonneg (sub_nonneg.mpr below) original
  have second : 0<t*((n : ℝ)+1)⁻¹ := mul_pos positive (inv_pos.mpr (by positivity))
  linarith

theorem covector_surjective {n : Nat} (normal : Coordinates n →L[ℝ] ℝ) (nonzero : normal ≠ 0) :
    Function.Surjective normal := by
  obtain ⟨v,hv⟩ : ∃ v,normal v ≠ 0 := by
    by_contra missing
    push_neg at missing
    apply nonzero
    ext v
    exact missing v
  intro value
  refine ⟨(value/normal v) • v,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ value hv]

theorem covector_level_not_interior {n : Nat} (normal : Coordinates n →L[ℝ] ℝ)
    (nonzero : normal ≠ 0) (level : ℝ) (y : Coordinates n) (equal : normal y=level) :
    y ∉ interior {z | normal z ≤ level} := by
  have transport := normal.interior_preimage (covector_surjective normal nonzero) (Iic level)
  change interior {z | normal z ≤ level}=normal ⁻¹' interior (Iic level) at transport
  rw [transport,interior_Iic]
  change ¬normal y<level
  rw [equal]
  exact lt_irrefl _

def facetLevel {n : Nat} : Fin (n+2) → ℝ := Fin.cases 1 (fun _ => 0)

theorem facetNormal_nonzero {n : Nat} (face : Fin (n+2)) : facetNormal face ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) face
  · intro zero
    have value := congrArg (fun N : Coordinates (n+1) →L[ℝ] ℝ => N (Pi.single 0 1)) zero
    norm_num [facetNormal,referenceTopNormal_apply] at value
  · intro zero
    have value := congrArg (fun N : Coordinates (n+1) →L[ℝ] ℝ => N (Pi.single i 1)) zero
    norm_num [facetNormal,referenceBottomNormal_apply] at value

theorem facetNormal_referenceFacet {n : Nat} (face : Fin (n+2)) (x : Coordinates n) :
    facetNormal face (referenceFacet face x)=facetLevel face := by
  refine Fin.cases (referenceTopNormal_face 0 x) (fun i => referenceBottomNormal_face i x) face

theorem facetNormal_reference_bound {n : Nat} (face : Fin (n+2)) {x : Coordinates (n+1)}
    (inside : x ∈ reference (n+1)) : facetNormal face x ≤ facetLevel face := by
  refine Fin.cases ?_ (fun i => ?_) face
  · change referenceTopNormal (n+1) x ≤ 1
    rw [referenceTopNormal_apply]
    exact inside.2
  · exact neg_nonpos.mpr (inside.1 i)

theorem Cell.facetMap_not_interior {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2)) (x : Coordinates n) :
    cell.facetMap face x ∉ interior cell.domain := by
  let normal := cell.conormal (facetNormal face)
  let level := normal cell.origin+cell.jacobian*facetLevel face
  have bound : cell.domain ⊆ {y | normal y ≤ level} := by
    rintro _ ⟨z,hz,rfl⟩
    change cell.conormal (facetNormal face) (cell.map z) ≤ _
    rw [cell.conormal_map]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (facetNormal_reference_bound face hz)
      cell.jacobian_positive.le) _
  have equal : normal (cell.facetMap face x)=level := by
    change cell.conormal (facetNormal face) (cell.map (referenceFacet face x))=_
    rw [cell.conormal_map,facetNormal_referenceFacet]
  intro inside
  exact covector_level_not_interior normal (cell.conormal_nonzero _ (facetNormal_nonzero face))
    level _ equal (interior_mono bound inside)

theorem referenceFacet_mem {n : Nat} (face : Fin (n+2)) {x : Coordinates n} (inside : x ∈ reference n) :
    referenceFacet face x ∈ reference (n+1) := by
  refine Fin.cases ?_ (fun i => ?_) face
  · exact (insert_mem_reference 0 (height x) x).mpr ⟨inside,height_nonnegative inside,le_rfl⟩
  · exact (insert_mem_reference i 0 x).mpr ⟨inside,le_rfl,height_nonnegative inside⟩

theorem Cell.facetMap_mem {n : Nat} (cell : Cell (n+1)) (face : Fin (n+2))
    {x : Coordinates n} (inside : x ∈ reference n) : cell.facetMap face x ∈ cell.domain :=
  ⟨referenceFacet face x,referenceFacet_mem face inside,rfl⟩

/-- A finite witness for a retained facet against another cell. The strict
inequality is at one of the actual facet vertices, not an arbitrary cell vertex. -/
structure FacetExclusion {n : Nat} (left : Cell (n+1)) (face : Fin (n+2)) (right : Cell (n+1)) where
  separation : CellSeparation left right
  strict_vertex : ∃ k,separation.normal (left.facetVertex face k)<separation.level

theorem FacetExclusion.strict_points_outside {n : Nat} {left right : Cell (n+1)} {face : Fin (n+2)}
    (exclusion : FacetExclusion left face right) (x : Coordinates n)
    (positive : ∀ k,0<barycentric x k) : left.facetMap face x ∉ right.domain := by
  have vertexBounds (k : Fin (n+1)) : exclusion.separation.normal (left.facetVertex face k) ≤
      exclusion.separation.level := by
    rw [left.facetVertex_source]
    exact exclusion.separation.left_vertices _
  have strict : exclusion.separation.normal (left.facetMap face x)<exclusion.separation.level := by
    rw [left.facetMap_barycentric,map_sum]
    simp only [map_smul,smul_eq_mul]
    have total : (∑ k : Fin (n+1),barycentric x k*exclusion.separation.level)=exclusion.separation.level := by
      rw [← Finset.sum_mul,barycentric_sum,one_mul]
    rw [← total]
    apply Finset.sum_lt_sum
    · intro k _
      exact mul_le_mul_of_nonneg_left (vertexBounds k) (positive k).le
    · obtain ⟨k,hk⟩ := exclusion.strict_vertex
      exact ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left hk (positive k)⟩
  intro member
  have lower := right.covector_ge_of_vertices _ _ exclusion.separation.right_vertices _ member
  exact (not_lt_of_ge lower) strict

structure RationalFacetExclusion {n : Nat}
    (left right : Fin (n+2) → Fin (n+1) → ℚ) (face : Fin (n+2)) where
  separation : RationalSeparation left right
  strict_vertex : ∃ k,(∑ i,separation.normal i*left (facetVertexIndex face k) i)<separation.level

def RationalSeparation.symm {n : Nat} {left right : Fin (n+1) → Fin n → ℚ}
    (separation : RationalSeparation left right) : RationalSeparation right left where
  normal := fun i => -separation.normal i
  nonzero := by
    obtain ⟨i,hi⟩ := separation.nonzero
    exact ⟨i,neg_ne_zero.mpr hi⟩
  level := -separation.level
  left_vertices j := by
    simp only [neg_mul,Finset.sum_neg_distrib]
    exact neg_le_neg (separation.right_vertices j)
  right_vertices j := by
    simp only [neg_mul,Finset.sum_neg_distrib]
    exact neg_le_neg (separation.left_vertices j)

def RationalFacetExclusion.toReal {n : Nat} {left right : Fin (n+2) → Fin (n+1) → ℚ} {face : Fin (n+2)}
    (exclusion : RationalFacetExclusion left right face)
    (left_nondegenerate : (rationalEdges left).det ≠ 0)
    (right_nondegenerate : (rationalEdges right).det ≠ 0) :
    FacetExclusion (Cell.ofRationalVertices left left_nondegenerate) face
      (Cell.ofRationalVertices right right_nondegenerate) where
  separation := exclusion.separation.toReal left_nondegenerate right_nondegenerate
  strict_vertex := by
    obtain ⟨k,hk⟩ := exclusion.strict_vertex
    refine ⟨k,?_⟩
    rw [Cell.facetVertex_source,Cell.ofRationalVertices_vertex]
    change covector _ (fun i => (left (facetVertexIndex face k) i : ℝ)) < _
    rw [rational_covector_apply]
    change ((∑ i,exclusion.separation.normal i*left (facetVertexIndex face k) i : ℚ) : ℝ)<
      (exclusion.separation.level : ℝ)
    exact_mod_cast hk

theorem not_interior_union_of_closed {E : Type*} [TopologicalSpace E] {left right : Set E}
    (closed : IsClosed right) {p : E} (outside : p ∉ right) (boundary : p ∉ interior left) :
    p ∉ interior (left ∪ right) := by
  intro inside
  apply boundary
  apply mem_interior.mpr
  refine ⟨interior (left ∪ right) ∩ rightᶜ,?_,isOpen_interior.inter closed.isOpen_compl,inside,outside⟩
  intro y hy
  exact (interior_subset hy.1).resolve_right hy.2

structure MeshBoundary {n count : Nat} {mesh : SeparatedMesh (n+1) count} (pairing : FacetPairing mesh) where
  exclusion : ∀ slot,pairing.mate slot=slot → ∀ j,j ≠ slot.1 →
    FacetExclusion (mesh.cell slot.1) slot.2 (mesh.cell j)

theorem MeshBoundary.strict_facet_not_interior {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (slot : FacetSlot n count) (fixed : pairing.mate slot=slot) (x : Coordinates n)
    (positive : ∀ k,0<barycentric x k) : (mesh.cell slot.1).facetMap slot.2 x ∉ interior mesh.domain := by
  classical
  let others : Set (Coordinates (n+1)) := ⋃ j : {j : Fin count // j ≠ slot.1},(mesh.cell j.1).domain
  have closed : IsClosed others := (isCompact_iUnion fun j : {j : Fin count // j ≠ slot.1} =>
    (mesh.cell j.1).domain_compact).isClosed
  have outside : (mesh.cell slot.1).facetMap slot.2 x ∉ others := by
    intro member
    obtain ⟨j,member⟩ : ∃ j : {j : Fin count // j ≠ slot.1},
        (mesh.cell slot.1).facetMap slot.2 x ∈ (mesh.cell j.1).domain := mem_iUnion.mp member
    exact (boundary.exclusion slot fixed j.1 j.2).strict_points_outside x positive member
  have union : mesh.domain=(mesh.cell slot.1).domain ∪ others := by
    ext y
    simp only [SeparatedMesh.domain,others,mem_iUnion,mem_union]
    constructor
    · rintro ⟨j,hj⟩
      by_cases same : j=slot.1
      · exact Or.inl (same ▸ hj)
      · exact Or.inr ⟨⟨j,same⟩,hj⟩
    · rintro (member | ⟨j,member⟩)
      · exact ⟨slot.1,member⟩
      · exact ⟨j.1,member⟩
  rw [union]
  exact not_interior_union_of_closed closed outside ((mesh.cell slot.1).facetMap_not_interior slot.2 x)

theorem MeshBoundary.facet_not_interior {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (slot : FacetSlot n count) (fixed : pairing.mate slot=slot)
    {x : Coordinates n} (inside : x ∈ reference n) :
    (mesh.cell slot.1).facetMap slot.2 x ∉ interior mesh.domain := by
  let path (t : ℝ) := (mesh.cell slot.1).facetMap slot.2 ((1-t) • x+t • barycenter n)
  have continuous : Continuous path := (mesh.cell slot.1).facetMap_continuous slot.2 |>.comp (by
    fun_prop)
  have closed : IsClosed (path ⁻¹' (interior mesh.domain)ᶜ) :=
    isOpen_interior.isClosed_compl.preimage continuous
  have subset : Ioc (0 : ℝ) 1 ⊆ path ⁻¹' (interior mesh.domain)ᶜ := by
    intro t ht
    exact boundary.strict_facet_not_interior slot fixed _
      (barycentric_approach_positive inside ht.1 ht.2)
  have zero : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by rw [closure_Ioc (by norm_num)];simp
  have result := closure_minimal subset closed zero
  simpa [path] using result

theorem MeshBoundary.facet_mem_frontier {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (slot : FacetSlot n count) (fixed : pairing.mate slot=slot)
    {x : Coordinates n} (inside : x ∈ reference n) :
    (mesh.cell slot.1).facetMap slot.2 x ∈ frontier mesh.domain := by
  rw [frontier]
  exact ⟨subset_closure (mem_iUnion.mpr ⟨slot.1,(mesh.cell slot.1).facetMap_mem slot.2 inside⟩),
    boundary.facet_not_interior slot fixed inside⟩

/-- Boundary trace is derived from actual support containment. The caller
supplies neither an evaluation equation nor a boundary-position assertion. -/
theorem MeshBoundary.zero_trace {n count : Nat} {mesh : SeparatedMesh (n+1) count}
    {pairing : FacetPairing mesh} (boundary : MeshBoundary pairing)
    (f : Coordinates (n+1) → ℝ) (supported : Function.support f ⊆ interior mesh.domain)
    (slot : FacetSlot n count) (fixed : pairing.mate slot=slot)
    {x : Coordinates n} (inside : x ∈ reference n) : f ((mesh.cell slot.1).facetMap slot.2 x)=0 := by
  by_contra nonzero
  exact boundary.facet_not_interior slot fixed inside (supported nonzero)

theorem FacetMatch.not_excluded {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace) : ¬Nonempty (FacetExclusion left leftFace right) := by
  rintro ⟨exclusion⟩
  obtain ⟨k,hk⟩ := exclusion.strict_vertex
  have vertexMember : simplexVertex (matching.permutation.symm k) ∈ reference n := by
    rw [barycentric_nonnegative]
    intro i
    rw [barycentric_simplexVertex]
    split_ifs <;> norm_num
  have member := right.facetMap_mem rightFace vertexMember
  change right.facetVertex rightFace (matching.permutation.symm k) ∈ right.domain at member
  rw [matching.vertices,matching.permutation.apply_symm_apply] at member
  have lower := right.covector_ge_of_vertices _ _ exclusion.separation.right_vertices _ member
  exact (not_lt_of_ge lower) hk

#print axioms barycentric_barycenter
#print axioms barycentric_combo
#print axioms barycentric_approach_positive
#print axioms covector_surjective
#print axioms covector_level_not_interior
#print axioms facetNormal_nonzero
#print axioms facetNormal_referenceFacet
#print axioms facetNormal_reference_bound
#print axioms Cell.facetMap_not_interior
#print axioms referenceFacet_mem
#print axioms Cell.facetMap_mem
#print axioms FacetExclusion.strict_points_outside
#print axioms RationalFacetExclusion.toReal
#print axioms RationalSeparation.symm
#print axioms not_interior_union_of_closed
#print axioms MeshBoundary.strict_facet_not_interior
#print axioms MeshBoundary.facet_not_interior
#print axioms MeshBoundary.facet_mem_frontier
#print axioms MeshBoundary.zero_trace
#print axioms FacetMatch.not_excluded
end
end SciCert.FEM.SimplexIntegration
