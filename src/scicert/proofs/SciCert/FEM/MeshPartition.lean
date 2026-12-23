import SciCert.FEM.AffinePiola

/-! Finite simplicial integration partitions derived from vertex separation.
Closed cells may meet on faces. Separation is checked on their actual vertices;
no producer-supplied disjointness or integration equation is assumed. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
noncomputable section

theorem Cell.covector_barycentric {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (x : Coordinates n) :
    normal (cell.map x) = (1-∑ i,x i)*normal (cell.vertex 0)+
      ∑ i,x i*normal (cell.vertex i.succ) := by
  have expansion := linear_apply_sum (normal.comp cell.linear.toContinuousLinearMap) x
  change normal (cell.linear x)=∑ i,x i*normal (cell.linear (Pi.single i 1)) at expansion
  change normal (cell.origin+cell.linear x)=
    (1-∑ i,x i)*normal cell.origin+
      ∑ i,x i*normal (cell.origin+cell.linear (Pi.single i 1))
  rw [map_add,expansion]
  simp_rw [map_add,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  ring

theorem Cell.covector_le_of_vertices {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (level : ℝ)
    (vertices : ∀ i,normal (cell.vertex i) ≤ level) :
    ∀ y ∈ cell.domain,normal y ≤ level := by
  rintro _ ⟨x,hx,rfl⟩
  rw [cell.covector_barycentric normal]
  have weights : 0 ≤ 1-∑ i,x i := sub_nonneg.mpr hx.2
  calc
    (1-∑ i,x i)*normal (cell.vertex 0)+∑ i,x i*normal (cell.vertex i.succ)
      ≤ (1-∑ i,x i)*level+∑ i,x i*level :=
        add_le_add (mul_le_mul_of_nonneg_left (vertices 0) weights)
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vertices i.succ) (hx.1 i))
    _ = level := by rw [← Finset.sum_mul];ring

theorem Cell.covector_ge_of_vertices {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (level : ℝ)
    (vertices : ∀ i,level ≤ normal (cell.vertex i)) :
    ∀ y ∈ cell.domain,level ≤ normal y := by
  have bounds := cell.covector_le_of_vertices (-normal) (-level) (by
    intro i
    simpa using neg_le_neg (vertices i))
  intro y hy
  simpa using neg_le_neg (bounds y hy)

/-- Every nontrivial affine covector level set is Lebesgue null, in every
finite dimension. This is an actual measure theorem, not a mesh label. -/
theorem covector_level_null {n : Nat} (normal : Coordinates n →L[ℝ] ℝ)
    (nonzero : normal ≠ 0) (level : ℝ) :
    (MeasureTheory.volume : Measure (Coordinates n)) {x | normal x=level}=0 := by
  have proper : LinearMap.ker normal.toLinearMap ≠ ⊤ := by
    intro full
    apply nonzero
    ext x
    have member : x ∈ LinearMap.ker normal.toLinearMap := by rw [full];trivial
    exact member
  by_cases inhabited : ∃ z,normal z=level
  · obtain ⟨z,hz⟩ := inhabited
    have translate : {x | normal x=level}=
        (fun x => x+ -z) ⁻¹' (LinearMap.ker normal.toLinearMap : Set (Coordinates n)) := by
      ext x
      change normal x=level ↔ normal (x+ -z)=0
      rw [map_add,map_neg,hz,add_neg_eq_zero]
    rw [translate,measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ proper
  · have empty : {x | normal x=level}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact inhabited ⟨x,hx⟩
    rw [empty,measure_empty]

theorem Cell.conormal_nonzero {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (nonzero : normal ≠ 0) :
    cell.conormal normal ≠ 0 := by
  intro zero
  apply nonzero
  ext v
  have value := congrArg (fun N : Coordinates n →L[ℝ] ℝ => N (cell.linear v)) zero
  change cell.jacobian*normal (cell.linear.symm (cell.linear v))=0 at value
  rw [cell.linear.symm_apply_apply] at value
  exact (mul_eq_zero.mp value).resolve_left (ne_of_gt cell.jacobian_positive)

theorem Cell.conormal_map {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (x : Coordinates n) :
    cell.conormal normal (cell.map x)=
      cell.conormal normal cell.origin+cell.jacobian*normal x := by
  change cell.conormal normal (cell.origin+cell.linear x)=_
  rw [map_add]
  congr 1
  change cell.jacobian*normal (cell.linear.symm (cell.linear x))=_
  rw [cell.linear.symm_apply_apply]

theorem Cell.level_image_null {n : Nat} (cell : Cell n)
    (normal : Coordinates n →L[ℝ] ℝ) (nonzero : normal ≠ 0) (level : ℝ) :
    (MeasureTheory.volume : Measure (Coordinates n)) (cell.map '' {x | normal x=level})=0 := by
  refine measure_mono_null ?_ (covector_level_null (cell.conormal normal)
    (cell.conormal_nonzero normal nonzero)
    (cell.conormal normal cell.origin+cell.jacobian*level))
  rintro y ⟨x,hx,rfl⟩
  change normal x=level at hx
  change cell.conormal normal (cell.map x)=cell.conormal normal cell.origin+cell.jacobian*level
  rw [cell.conormal_map,hx]

theorem Cell.bottom_facet_null {n : Nat} (cell : Cell (n+1)) (i : Fin (n+1)) :
    (MeasureTheory.volume : Measure (Coordinates (n+1))) (cell.map '' (bottomFace i '' reference n))=0 := by
  have nonzero : referenceBottomNormal i ≠ 0 := by
    intro zero
    have value := congrArg (fun N : Coordinates (n+1) →L[ℝ] ℝ => N (Pi.single i 1)) zero
    norm_num [referenceBottomNormal_apply] at value
  refine measure_mono_null ?_ (cell.level_image_null _ nonzero 0)
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨bottomFace i x,referenceBottomNormal_face i x,rfl⟩

theorem Cell.top_facet_null {n : Nat} (cell : Cell (n+1)) (i : Fin (n+1)) :
    (MeasureTheory.volume : Measure (Coordinates (n+1))) (cell.map '' (topFace i '' reference n))=0 := by
  have nonzero : referenceTopNormal (n+1) ≠ 0 := by
    intro zero
    have value := congrArg (fun N : Coordinates (n+1) →L[ℝ] ℝ => N (Pi.single 0 1)) zero
    norm_num [referenceTopNormal_apply] at value
  refine measure_mono_null ?_ (cell.level_image_null _ nonzero 1)
  rintro y ⟨z,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨topFace i x,referenceTopNormal_face i x,rfl⟩

/-- A finite witness: a nonzero normal, a level, and inequalities at the
two cells' finitely many vertices. Shared facets and unequal heights are allowed. -/
structure CellSeparation {n : Nat} (left right : Cell n) where
  normal : Coordinates n →L[ℝ] ℝ
  nonzero : normal ≠ 0
  level : ℝ
  left_vertices : ∀ i,normal (left.vertex i) ≤ level
  right_vertices : ∀ i,level ≤ normal (right.vertex i)

def CellSeparation.symm {n : Nat} {left right : Cell n}
    (separation : CellSeparation left right) : CellSeparation right left where
  normal := -separation.normal
  nonzero := neg_ne_zero.mpr separation.nonzero
  level := -separation.level
  left_vertices i := by simpa using neg_le_neg (separation.right_vertices i)
  right_vertices i := by simpa using neg_le_neg (separation.left_vertices i)

theorem CellSeparation.overlap_null {n : Nat} {left right : Cell n}
    (separation : CellSeparation left right) :
    (MeasureTheory.volume : Measure (Coordinates n)) (left.domain ∩ right.domain)=0 := by
  refine measure_mono_null ?_ (covector_level_null separation.normal separation.nonzero separation.level)
  intro y hy
  exact le_antisymm (left.covector_le_of_vertices _ _ separation.left_vertices y hy.1)
    (right.covector_ge_of_vertices _ _ separation.right_vertices y hy.2)

/-- Exact rational certificate data. The only obligations are rational
coefficient nonzeroness and finitely many rational dot-product inequalities. -/
structure RationalSeparation {n : Nat}
    (left right : Fin (n+1) → Fin n → ℚ) where
  normal : Fin n → ℚ
  nonzero : ∃ i,normal i ≠ 0
  level : ℚ
  left_vertices : ∀ j,(∑ i,normal i*left j i) ≤ level
  right_vertices : ∀ j,level ≤ ∑ i,normal i*right j i

theorem rational_covector_apply {n : Nat} (normal point : Fin n → ℚ) :
    covector (fun i => (normal i : ℝ)) (fun i => (point i : ℝ))=
      ((∑ i,normal i*point i : ℚ) : ℝ) := by
  simp [covector_apply]

def RationalSeparation.toReal {n : Nat} {left right : Fin (n+1) → Fin n → ℚ}
    (separation : RationalSeparation left right)
    (left_nondegenerate : (rationalEdges left).det ≠ 0)
    (right_nondegenerate : (rationalEdges right).det ≠ 0) :
    CellSeparation (Cell.ofRationalVertices left left_nondegenerate)
      (Cell.ofRationalVertices right right_nondegenerate) where
  normal := covector (fun i => (separation.normal i : ℝ))
  nonzero := by
    obtain ⟨i,hi⟩ := separation.nonzero
    intro zero
    have value := congrArg (fun normal : Coordinates n →L[ℝ] ℝ => normal (Pi.single i 1)) zero
    simp [covector_apply,Pi.single_apply] at value
    exact hi (Rat.cast_injective value)
  level := (separation.level : ℝ)
  left_vertices j := by
    rw [Cell.ofRationalVertices_vertex]
    change covector _ (fun i => (left j i : ℝ)) ≤ _
    rw [rational_covector_apply]
    exact_mod_cast separation.left_vertices j
  right_vertices j := by
    rw [Cell.ofRationalVertices_vertex]
    change _ ≤ covector _ (fun i => (right j i : ℝ))
    rw [rational_covector_apply]
    exact_mod_cast separation.right_vertices j

/-- The domain is the actual union. Pairwise geometric witnesses, rather than
an assumed partition theorem, are the only additional mesh data. -/
structure SeparatedMesh (n count : Nat) where
  cell : Fin count → Cell n
  separation : ∀ i j,i ≠ j → CellSeparation (cell i) (cell j)

def SeparatedMesh.ofTwo {n : Nat} (left right : Cell n) (separation : CellSeparation left right) :
    SeparatedMesh n 2 where
  cell := ![left,right]
  separation := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro different;exact (different rfl).elim
      · intro j _
        have zero : j=0 := Fin.eq_zero j
        subst j
        exact separation
    · intro i
      have zero : i=0 := Fin.eq_zero i
      subst i
      intro j
      refine Fin.cases ?_ ?_ j
      · intro _;exact separation.symm
      · intro j different
        have zero : j=0 := Fin.eq_zero j
        subst j
        exact (different rfl).elim

def SeparatedMesh.domain {n count : Nat} (mesh : SeparatedMesh n count) : Set (Coordinates n) :=
  ⋃ i,(mesh.cell i).domain

theorem SeparatedMesh.domain_compact {n count : Nat} (mesh : SeparatedMesh n count) :
    IsCompact mesh.domain := isCompact_iUnion fun i => (mesh.cell i).domain_compact

theorem SeparatedMesh.domain_measurable {n count : Nat} (mesh : SeparatedMesh n count) :
    MeasurableSet mesh.domain := MeasurableSet.iUnion fun i => (mesh.cell i).domain_compact.measurableSet

theorem SeparatedMesh.aedisjoint {n count : Nat} (mesh : SeparatedMesh n count) :
    Pairwise (fun i j => AEDisjoint volume (mesh.cell i).domain (mesh.cell j).domain) := by
  intro i j different
  exact (mesh.separation i j different).overlap_null

theorem SeparatedMesh.integral_sum {n count : Nat} (mesh : SeparatedMesh n count)
    (f : Coordinates n → ℝ) (integrable : ∀ i,IntegrableOn f (mesh.cell i).domain) :
    (∫ y in mesh.domain,f y)=∑ i,∫ y in (mesh.cell i).domain,f y := by
  have whole : IntegrableOn f mesh.domain := integrableOn_finite_iUnion.mpr integrable
  simpa only [tsum_fintype] using integral_iUnion_ae
    (fun i => (mesh.cell i).domain_compact.measurableSet.nullMeasurableSet) mesh.aedisjoint whole

theorem SeparatedMesh.volume_sum {n count : Nat} (mesh : SeparatedMesh n count) :
    volume.real mesh.domain=∑ i,(mesh.cell i).jacobian/(n.factorial : ℝ) := by
  have integrable (i : Fin count) : IntegrableOn (fun _ : Coordinates n => (1 : ℝ)) (mesh.cell i).domain :=
    continuous_const.continuousOn.integrableOn_compact (mesh.cell i).domain_compact
  have result := mesh.integral_sum (fun _ => 1) integrable
  simp only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at result
  simpa only [Cell.volume] using result

/-- Sum of cell indicators. Its arbitrary values on overlaps do not enter
integrals: the derived partition proves agreement with each local field a.e. -/
def SeparatedMesh.field {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [AddCommMonoid E] (fields : Fin count → Coordinates n → E) : Coordinates n → E :=
  fun y => ∑ i,(mesh.cell i).domain.indicator (fields i) y

theorem SeparatedMesh.field_ae_cell {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [AddCommMonoid E] (fields : Fin count → Coordinates n → E) (i : Fin count) :
    mesh.field fields =ᵐ[volume.restrict (mesh.cell i).domain] fields i := by
  classical
  have exclusions : ∀ᵐ y ∂(MeasureTheory.volume : Measure (Coordinates n)),
      ∀ j,j ≠ i → y ∉ (mesh.cell i).domain ∩ (mesh.cell j).domain := by
    apply ae_all_iff.mpr
    intro j
    by_cases same : j=i
    · exact Filter.Eventually.of_forall (fun _ different => (different same).elim)
    · exact (measure_eq_zero_iff_ae_notMem.mp (mesh.aedisjoint (Ne.symm same))).mono
        (fun _ outside _ => outside)
  apply (ae_restrict_iff' (mesh.cell i).domain_compact.measurableSet).mpr
  filter_upwards [exclusions] with y excluded member
  unfold SeparatedMesh.field
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem member _
  · intro j _ different
    exact indicator_of_notMem (fun hj => excluded j different ⟨member,hj⟩) _
  · simp

theorem SeparatedMesh.field_integrable {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fields : Fin count → Coordinates n → E)
    (integrable : ∀ i,IntegrableOn (fields i) (mesh.cell i).domain) :
    Integrable (mesh.field fields) := by
  exact integrable_finset_sum _ (fun i _ =>
    (integrable i).integrable_indicator (mesh.cell i).domain_compact.measurableSet)

theorem SeparatedMesh.field_integral {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (fields : Fin count → Coordinates n → E)
    (integrable : ∀ i,IntegrableOn (fields i) (mesh.cell i).domain) :
    (∫ y,mesh.field fields y)=∑ i,∫ y in (mesh.cell i).domain,fields i y := by
  unfold SeparatedMesh.field
  rw [integral_finset_sum _ (fun i _ =>
    (integrable i).integrable_indicator (mesh.cell i).domain_compact.measurableSet)]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_indicator (mesh.cell i).domain_compact.measurableSet

/-- Integral assembly for nonlinear functions of piecewise fields, including
squared residuals. Agreement is a.e.; no false pointwise seam rule is needed. -/
theorem SeparatedMesh.field_comp_integral {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [AddCommMonoid E] (fields : Fin count → Coordinates n → E) (g : E → ℝ)
    (integrable : ∀ i,IntegrableOn (fun y => g (fields i y)) (mesh.cell i).domain) :
    (∫ y in mesh.domain,g (mesh.field fields y))=
      ∑ i,∫ y in (mesh.cell i).domain,g (fields i y) := by
  have agrees (i : Fin count) :
      (fun y => g (mesh.field fields y)) =ᵐ[volume.restrict (mesh.cell i).domain]
        (fun y => g (fields i y)) := (mesh.field_ae_cell fields i).fun_comp g
  rw [mesh.integral_sum _ (fun i => (integrable i).congr (agrees i).symm)]
  exact Finset.sum_congr rfl (fun i _ => integral_congr_ae (agrees i))

theorem SeparatedMesh.field_l2_bound {n count : Nat} (mesh : SeparatedMesh n count)
    (fields : Fin count → Coordinates n → ℝ)
    (integrable : ∀ i,IntegrableOn (fun y => (fields i y)^2) (mesh.cell i).domain)
    (radius : ℝ) (nonnegative : 0 ≤ radius)
    (bound : (∑ i,∫ y in (mesh.cell i).domain,(fields i y)^2) ≤ radius^2) :
    Real.sqrt (∫ y in mesh.domain,(mesh.field fields y)^2) ≤ radius := by
  rw [mesh.field_comp_integral fields (fun v => v^2) integrable]
  exact (Real.sqrt_le_iff).mpr ⟨nonnegative,bound⟩

def SeparatedMesh.polynomialField {n count : Nat} (mesh : SeparatedMesh n count)
    {ι : Type*} [Fintype ι] (coefficients : Fin count → ι → ℚ)
    (powers : Fin count → ι → Fin n → Nat) (heights : Fin count → ι → Nat) : Coordinates n → ℝ :=
  mesh.field (fun i y => polynomialValue (coefficients i) (powers i) (heights i) ((mesh.cell i).inverse y))

theorem SeparatedMesh.polynomial_field_square {n count : Nat} (mesh : SeparatedMesh n count)
    {ι : Type*} [Fintype ι] (coefficients : Fin count → ι → ℚ)
    (powers : Fin count → ι → Fin n → Nat) (heights : Fin count → ι → Nat) :
    (∫ y in mesh.domain,(mesh.polynomialField coefficients powers heights y)^2)=
      ∑ i,(mesh.cell i).jacobian*(squaredMoment (coefficients i) (powers i) (heights i) : ℝ) := by
  unfold SeparatedMesh.polynomialField
  have integrable (i : Fin count) : IntegrableOn
      (fun y => (polynomialValue (coefficients i) (powers i) (heights i) ((mesh.cell i).inverse y))^2)
      (mesh.cell i).domain :=
    (((polynomialValue_continuous _ _ _).comp (mesh.cell i).homeomorph.symm.continuous).pow 2).continuousOn.integrableOn_compact
      (mesh.cell i).domain_compact
  rw [mesh.field_comp_integral
    (fun i y => polynomialValue (coefficients i) (powers i) (heights i) ((mesh.cell i).inverse y))
    (fun v => v^2) integrable]
  exact Finset.sum_congr rfl (fun i _ => (mesh.cell i).polynomial_square _ _ _)

/-- Global numerical certificate composition: actual geometry-weighted exact
local moments, one finite sum and one nonnegative radius check. -/
theorem SeparatedMesh.polynomial_field_l2_bound {n count : Nat} (mesh : SeparatedMesh n count)
    {ι : Type*} [Fintype ι] (coefficients : Fin count → ι → ℚ)
    (powers : Fin count → ι → Fin n → Nat) (heights : Fin count → ι → Nat)
    (radius : ℝ) (nonnegative : 0 ≤ radius)
    (bound : (∑ i,(mesh.cell i).jacobian*(squaredMoment (coefficients i) (powers i) (heights i) : ℝ)) ≤ radius^2) :
    Real.sqrt (∫ y in mesh.domain,(mesh.polynomialField coefficients powers heights y)^2) ≤ radius := by
  rw [mesh.polynomial_field_square]
  exact Real.sqrt_le_iff.mpr ⟨nonnegative,bound⟩

#print axioms Cell.covector_barycentric
#print axioms Cell.covector_le_of_vertices
#print axioms Cell.covector_ge_of_vertices
#print axioms covector_level_null
#print axioms Cell.conormal_nonzero
#print axioms Cell.conormal_map
#print axioms Cell.level_image_null
#print axioms Cell.bottom_facet_null
#print axioms Cell.top_facet_null
#print axioms CellSeparation.overlap_null
#print axioms rational_covector_apply
#print axioms RationalSeparation.toReal
#print axioms SeparatedMesh.ofTwo
#print axioms SeparatedMesh.domain_compact
#print axioms SeparatedMesh.domain_measurable
#print axioms SeparatedMesh.aedisjoint
#print axioms SeparatedMesh.integral_sum
#print axioms SeparatedMesh.volume_sum
#print axioms SeparatedMesh.field_ae_cell
#print axioms SeparatedMesh.field_integrable
#print axioms SeparatedMesh.field_integral
#print axioms SeparatedMesh.field_comp_integral
#print axioms SeparatedMesh.field_l2_bound
#print axioms SeparatedMesh.polynomial_field_square
#print axioms SeparatedMesh.polynomial_field_l2_bound
end
end SciCert.FEM.SimplexIntegration
