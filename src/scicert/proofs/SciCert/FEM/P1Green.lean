import SciCert.FEM.P1Source

/-! Cellwise integration by parts for actual nodal P1 fields, followed by
finite interface cancellation. The resulting global distributional derivative
identity is a theorem, never a certificate premise. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

def Cell.referenceDirection {n : Nat} (cell : Cell n) (j : Fin n) : Coordinates n :=
  cell.jacobian • cell.linear.symm (Pi.single j 1)

theorem Cell.push_referenceDirection {n : Nat} (cell : Cell n) (j : Fin n) (y : Coordinates n) :
    cell.pushFlux (fun _ => cell.referenceDirection j) y=Pi.single j 1 := by
  unfold Cell.pushFlux Cell.referenceDirection
  rw [map_smul,cell.linear.apply_symm_apply,smul_smul,inv_mul_cancel₀ (ne_of_gt cell.jacobian_positive),one_smul]

theorem divergence_const {n : Nat} (v : Coordinates n) (x : Coordinates n) :
    divergence (fun _ => v) x=0 := by simp [divergence,coordinateDerivative]

def Cell.p1BoundaryTerm {d : Nat} (cell : Cell (d+1)) (values : Fin (d+2) → ℝ)
    (f : Coordinates (d+1) → ℝ) (j : Fin (d+1)) (face : Fin (d+2)) : ℝ :=
  ∫ x in reference d,cell.p1 values (cell.facetMap face x)*f (cell.facetMap face x)*
    cell.conormal (facetNormal face) (Pi.single j 1)

theorem Cell.p1_green {d : Nat} (cell : Cell (d+1)) (values : Fin (d+2) → ℝ)
    {f : Coordinates (d+1) → ℝ} (smooth : ContDiff ℝ 1 f) (j : Fin (d+1)) :
    (∫ y in cell.domain,cell.p1 values y*coordinateDerivative f j y+
      cell.p1Derivative values (Pi.single j 1)*f y)=
        ∑ face,cell.p1BoundaryTerm values f j face := by
  have p1c1 : ContDiff ℝ 1 (cell.p1 values) := (cell.p1_smooth values).of_le (by simp)
  have green := cell.canonical_green (q := fun _ => cell.referenceDirection j) contDiff_const (p1c1.mul smooth)
  have derivative (y : Coordinates (d+1)) :
      fderiv ℝ (fun z => cell.p1 values z*f z) y (Pi.single j 1)=
        cell.p1 values y*coordinateDerivative f j y+cell.p1Derivative values (Pi.single j 1)*f y := by
    change coordinateDerivative (cell.p1 values*f) j y=_
    rw [coordinateDerivative_mul p1c1 smooth]
    change fderiv ℝ (cell.p1 values) y (Pi.single j 1)*f y+cell.p1 values y*coordinateDerivative f j y=_
    rw [(cell.p1_hasFDerivAt values y).fderiv]
    ring
  have facet (face : Fin (d+2)) :
      cell.facetIntegral (fun _ => cell.referenceDirection j) face (fun z => cell.p1 values z*f z)=
        cell.p1BoundaryTerm values f j face := by
    unfold Cell.facetIntegral Cell.p1BoundaryTerm
    apply integral_congr_ae
    filter_upwards with x
    rw [cell.facetFlux_physical,cell.push_referenceDirection]
  simp_rw [cell.push_referenceDirection,Cell.pushDivergence,divergence_const,mul_zero,zero_mul,add_zero,derivative,facet] at green
  exact green

theorem FacetPairing.sum_zero_of_pairs {d count : Nat} {mesh : SeparatedMesh (d+1) count}
    (pairing : FacetPairing mesh) (terms : FacetSlot d count → ℝ)
    (fixedZero : ∀ slot,pairing.mate slot=slot → terms slot=0)
    (cancel : ∀ slot,pairing.mate slot ≠ slot → terms slot+terms (pairing.mate slot)=0) :
    (∑ slot,terms slot)=0 := by
  have pairZero (slot : FacetSlot d count) : terms slot+terms (pairing.mate slot)=0 := by
    by_cases fixed : pairing.mate slot=slot
    · rw [fixed,fixedZero slot fixed,add_zero]
    · exact cancel slot fixed
  have zero := Finset.sum_eq_zero (s := Finset.univ) (fun slot _ => pairZero slot)
  rw [Finset.sum_add_distrib,Equiv.sum_comp pairing.mate terms] at zero
  linarith

namespace RationalP1Data
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

theorem boundary_term_zero (data : RationalP1Data mesh pairing)
    (f : Coordinates (d+1) → ℝ) (j : Fin (d+1)) (slot : FacetSlot d count) (fixed : pairing.mate slot=slot) :
    (mesh.cell slot.1).p1BoundaryTerm (data.localValues slot.1) f j slot.2=0 := by
  unfold Cell.p1BoundaryTerm
  simp_rw [data.zero_trace slot fixed]
  simp

theorem boundary_terms_cancel (data : RationalP1Data mesh pairing)
    {f : Coordinates (d+1) → ℝ} (continuous : Continuous f) (j : Fin (d+1))
    (slot : FacetSlot d count) (internal : pairing.mate slot ≠ slot) :
    (mesh.cell slot.1).p1BoundaryTerm (data.localValues slot.1) f j slot.2+
      (mesh.cell (pairing.mate slot).1).p1BoundaryTerm (data.localValues (pairing.mate slot).1) f j (pairing.mate slot).2=0 := by
  let matching := pairing.matching slot internal
  let left (x : Coordinates d) :=
    (mesh.cell slot.1).p1 (data.localValues slot.1) ((mesh.cell slot.1).facetMap slot.2 x)*
      f ((mesh.cell slot.1).facetMap slot.2 x)*
        (mesh.cell slot.1).conormal (facetNormal slot.2) (Pi.single j 1)
  let right (x : Coordinates d) :=
    (mesh.cell (pairing.mate slot).1).p1 (data.localValues (pairing.mate slot).1)
      ((mesh.cell (pairing.mate slot).1).facetMap (pairing.mate slot).2 x)*
      f ((mesh.cell (pairing.mate slot).1).facetMap (pairing.mate slot).2 x)*
        (mesh.cell (pairing.mate slot).1).conormal (facetNormal (pairing.mate slot).2) (Pi.single j 1)
  change (∫ x in reference d,left x)+(∫ x in reference d,right x)=0
  rw [← integral_permuteSimplex matching.permutation right]
  have leftContinuous : Continuous left :=
    ((((mesh.cell slot.1).p1_smooth _).continuous.comp ((mesh.cell slot.1).facetMap_continuous _)).mul
      (continuous.comp ((mesh.cell slot.1).facetMap_continuous _))).mul continuous_const
  have rightContinuous : Continuous (fun x => right (permuteSimplex matching.permutation x)) :=
    (((((mesh.cell (pairing.mate slot).1).p1_smooth _).continuous.comp
      ((mesh.cell (pairing.mate slot).1).facetMap_continuous _)).mul
      (continuous.comp ((mesh.cell (pairing.mate slot).1).facetMap_continuous _))).mul continuous_const).comp
        (permuteSimplex_continuous matching.permutation)
  rw [← integral_add (continuous_integrable leftContinuous) (continuous_integrable rightContinuous)]
  have zero (x : Coordinates d) : left x+right (permuteSimplex matching.permutation x)=0 := by
    dsimp only [left,right]
    rw [data.matched_trace slot internal,matching.map_eq,← mul_add,data.normals_cancel slot internal j,mul_zero]
  simp_rw [zero]
  exact integral_zero _ _

theorem weak_derivative (data : RationalP1Data mesh pairing)
    {f : Coordinates (d+1) → ℝ} (smooth : ContDiff ℝ 1 f) (j : Fin (d+1)) :
    (∫ y,data.field y*coordinateDerivative f j y+data.gradientField y j*f y)=0 := by
  have agrees (i : Fin count) :
      (fun y => data.field y*coordinateDerivative f j y+data.gradientField y j*f y)
      =ᵐ[volume.restrict (mesh.cell i).domain]
      (fun y => (mesh.cell i).p1 (data.localValues i) y*coordinateDerivative f j y+(data.gradient i j : ℝ)*f y) := by
    filter_upwards [mesh.field_ae_cell (fun i => (mesh.cell i).p1 (data.localValues i)) i,
      mesh.field_ae_cell (fun i _ j => (data.gradient i j : ℝ)) i] with y value gradient
    dsimp only [field,gradientField]
    rw [value,gradient]
  have integrable (i : Fin count) : IntegrableOn
      (fun y => (mesh.cell i).p1 (data.localValues i) y*coordinateDerivative f j y+(data.gradient i j : ℝ)*f y)
      (mesh.cell i).domain :=
    ((((mesh.cell i).p1_smooth _).continuous.mul (coordinateDerivative_continuous smooth j)).add
      (continuous_const.mul smooth.continuous)).continuousOn.integrableOn_compact (mesh.cell i).domain_compact
  have exterior (y : Coordinates (d+1)) (outside : y ∉ mesh.domain) :
      data.field y*coordinateDerivative f j y+data.gradientField y j*f y=0 := by
    have value : data.field y=0 := mesh.field_zero_of_notMem _ outside
    have gradient : data.gradientField y=0 := mesh.field_zero_of_notMem _ outside
    simp [value,gradient]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero exterior,
    mesh.integral_sum _ (fun i => (integrable i).congr (agrees i).symm)]
  trans ∑ i,∑ face,(mesh.cell i).p1BoundaryTerm (data.localValues i) f j face
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_congr_ae (agrees i)]
    have green := (mesh.cell i).p1_green (data.localValues i) smooth j
    rw [data.derivative] at green
    simpa only [covector_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true] using green
  · have zero := pairing.sum_zero_of_pairs
      (fun slot => (mesh.cell slot.1).p1BoundaryTerm (data.localValues slot.1) f j slot.2)
      (data.boundary_term_zero f j) (data.boundary_terms_cancel smooth.continuous j)
    simpa only [Fintype.sum_prod_type] using zero

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.boundary_term_zero
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.boundary_terms_cancel
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.weak_derivative
end RationalP1Data
#print axioms SciCert.FEM.SimplexIntegration.Cell.push_referenceDirection
#print axioms SciCert.FEM.SimplexIntegration.divergence_const
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_green
#print axioms SciCert.FEM.SimplexIntegration.FacetPairing.sum_zero_of_pairs
end
end SciCert.FEM.SimplexIntegration
