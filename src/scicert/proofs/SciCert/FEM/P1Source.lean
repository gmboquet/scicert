import SciCert.FEM.NodalP1

/-! Finite source-node, derivative, conormal and trace witnesses for P1
assembly. Only finite rational equations are inputs; whole-face and derivative
identities are derived from the actual affine geometry. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff ENNReal

def rationalFacetNormal {d : Nat} : Fin (d+2) → Fin (d+1) → ℚ :=
  Fin.cases (fun _ => 1) (fun i j => if i=j then -1 else 0)

noncomputable section

theorem rationalFacetNormal_cast {d : Nat} (face : Fin (d+2)) (j : Fin (d+1)) :
    facetNormal face (Pi.single j 1)=(rationalFacetNormal face j : ℝ) := by
  refine Fin.cases ?_ (fun i => ?_) face
  · simp [facetNormal,referenceTopNormal_apply,rationalFacetNormal,Pi.single_apply]
  · by_cases same : i=j <;>
      simp [facetNormal,referenceBottomNormal_apply,rationalFacetNormal,Pi.single_apply,same]

theorem rational_conormal {d : Nat} (vertices : Fin (d+2) → Fin (d+1) → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (face : Fin (d+2)) (coefficients : Fin (d+1) → ℚ)
    (checks : ∀ k,(∑ j,coefficients j*rationalEdges vertices j k)=
      rationalJacobian vertices*rationalFacetNormal face k) :
    covector (fun j => (coefficients j : ℝ))=
      (Cell.ofRationalVertices vertices nondegenerate).conormal (facetNormal face) := by
  apply (Cell.conormal_characterization _ _ _).mpr
  intro k
  simp only [covector_apply]
  simp_rw [Cell.rational_linear_basis]
  rw [Cell.rational_jacobian,rationalFacetNormal_cast]
  exact_mod_cast checks k

structure RationalP1Data {d count : Nat} (mesh : SeparatedMesh (d+1) count) (pairing : FacetPairing mesh) where
  nodeCount : Nat
  points : Fin nodeCount → Fin (d+1) → ℚ
  cellNodes : Fin count → Fin (d+2) → Fin nodeCount
  nodalValues : Fin nodeCount → ℚ
  nondegenerate : ∀ i,(rationalEdges (fun k => points (cellNodes i k))).det ≠ 0
  cells : ∀ i,mesh.cell i=Cell.ofRationalVertices (fun k => points (cellNodes i k)) (nondegenerate i)
  gradient : Fin count → Fin (d+1) → ℚ
  gradientChecks : ∀ i k,(∑ j,gradient i j*rationalEdges (fun l => points (cellNodes i l)) j k)=
    nodalValues (cellNodes i k.succ)-nodalValues (cellNodes i 0)
  conormal : FacetSlot d count → Fin (d+1) → ℚ
  conormalChecks : ∀ slot k,(∑ j,conormal slot j*rationalEdges (fun l => points (cellNodes slot.1 l)) j k)=
    rationalJacobian (fun l => points (cellNodes slot.1 l))*rationalFacetNormal slot.2 k
  normalCancellation : ∀ slot,pairing.mate slot ≠ slot → ∀ j,conormal slot j+conormal (pairing.mate slot) j=0
  valueMatching : ∀ slot,∀ internal : pairing.mate slot ≠ slot,∀ k,
    nodalValues (cellNodes (pairing.mate slot).1 (facetVertexIndex (pairing.mate slot).2 k))=
      nodalValues (cellNodes slot.1 (facetVertexIndex slot.2 ((pairing.matching slot internal).permutation k)))
  boundaryValues : ∀ slot,pairing.mate slot=slot → ∀ k,nodalValues (cellNodes slot.1 (facetVertexIndex slot.2 k))=0

namespace RationalP1Data
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

def localValues (data : RationalP1Data mesh pairing) (i : Fin count) (k : Fin (d+2)) : ℝ :=
  (data.nodalValues (data.cellNodes i k) : ℝ)

def field (data : RationalP1Data mesh pairing) : Coordinates (d+1) → ℝ :=
  mesh.field (fun i => (mesh.cell i).p1 (data.localValues i))

def gradientField (data : RationalP1Data mesh pairing) : Coordinates (d+1) → Coordinates (d+1) :=
  mesh.field (fun i _ j => (data.gradient i j : ℝ))

def normSquared (data : RationalP1Data mesh pairing) : ℚ :=
  ∑ i,rationalJacobian (fun k => data.points (data.cellNodes i k))*
    squaredMoment (p1Coefficients (fun k => data.nodalValues (data.cellNodes i k)))
      (affinePowers (d+1)) (fun _ => 0)

theorem field_memLp (data : RationalP1Data mesh pairing) : MemLp data.field 2 volume :=
  mesh.field_memLp _ (fun i => ((mesh.cell i).p1_smooth _).continuous) 2

theorem gradientField_memLp (data : RationalP1Data mesh pairing) : MemLp data.gradientField 2 volume :=
  mesh.field_memLp _ (fun _ => continuous_const) 2

theorem field_norm_integral (data : RationalP1Data mesh pairing) :
    (∫ y,(data.field y)^2)=(data.normSquared : ℝ) := by
  have exterior (y : Coordinates (d+1)) (outside : y ∉ mesh.domain) : (data.field y)^2=0 := by
    have zero : data.field y=0 := mesh.field_zero_of_notMem _ outside
    simp [zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero exterior]
  have polynomial : data.field=mesh.polynomialField
      (fun i => p1Coefficients (fun k => data.nodalValues (data.cellNodes i k)))
      (fun _ => affinePowers (d+1)) (fun _ _ => 0) := by
    funext y
    unfold field SeparatedMesh.polynomialField SeparatedMesh.field
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext z
    exact p1Reference_polynomial _ _
  rw [polynomial,mesh.polynomial_field_square]
  simp only [normSquared,Rat.cast_sum,Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [data.cells i,Cell.rational_jacobian]

theorem derivative (data : RationalP1Data mesh pairing) (i : Fin count) :
    (mesh.cell i).p1Derivative (data.localValues i)=covector (fun j => (data.gradient i j : ℝ)) := by
  rw [data.cells i]
  exact Cell.rational_p1_derivative _ (data.nondegenerate i) _ _ (data.gradientChecks i)

theorem conormal_actual (data : RationalP1Data mesh pairing) (slot : FacetSlot d count) :
    (mesh.cell slot.1).conormal (facetNormal slot.2)=covector (fun j => (data.conormal slot j : ℝ)) := by
  rw [data.cells slot.1]
  exact (rational_conormal _ (data.nondegenerate slot.1) slot.2 _ (data.conormalChecks slot)).symm

theorem normals_cancel (data : RationalP1Data mesh pairing) (slot : FacetSlot d count)
    (internal : pairing.mate slot ≠ slot) (j : Fin (d+1)) :
    (mesh.cell slot.1).conormal (facetNormal slot.2) (Pi.single j 1)+
      (mesh.cell (pairing.mate slot).1).conormal (facetNormal (pairing.mate slot).2) (Pi.single j 1)=0 := by
  rw [data.conormal_actual,data.conormal_actual]
  simp only [covector_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact_mod_cast data.normalCancellation slot internal j

theorem matched_trace (data : RationalP1Data mesh pairing) (slot : FacetSlot d count)
    (internal : pairing.mate slot ≠ slot) (x : Coordinates d) :
    (mesh.cell (pairing.mate slot).1).p1 (data.localValues (pairing.mate slot).1)
      ((mesh.cell (pairing.mate slot).1).facetMap (pairing.mate slot).2
        (permuteSimplex (pairing.matching slot internal).permutation x))=
      (mesh.cell slot.1).p1 (data.localValues slot.1) ((mesh.cell slot.1).facetMap slot.2 x) := by
  apply (pairing.matching slot internal).p1_trace
  intro k
  dsimp only [localValues]
  exact_mod_cast data.valueMatching slot internal k

theorem zero_trace (data : RationalP1Data mesh pairing) (slot : FacetSlot d count)
    (fixed : pairing.mate slot=slot) (x : Coordinates d) :
    (mesh.cell slot.1).p1 (data.localValues slot.1) ((mesh.cell slot.1).facetMap slot.2 x)=0 := by
  apply (mesh.cell slot.1).p1_zero_trace
  intro k
  dsimp only [localValues]
  exact_mod_cast data.boundaryValues slot fixed k

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.field_memLp
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradientField_memLp
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.field_norm_integral
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.derivative
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.conormal_actual
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.normals_cancel
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.matched_trace
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.zero_trace
end RationalP1Data
#print axioms SciCert.FEM.SimplexIntegration.rationalFacetNormal_cast
#print axioms SciCert.FEM.SimplexIntegration.rational_conormal
end
end SciCert.FEM.SimplexIntegration
