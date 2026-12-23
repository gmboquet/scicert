import SciCert.FEM.RT0Norm

/-! Actual affine nodal interpolation on source-defined simplices. Finite
forward-matrix checks identify the physical derivative; no inverse matrix or
weak-gradient equation is accepted as a numerical assertion. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

def p1Coefficients {n : Nat} (values : Fin (n+1) → ℚ) : Fin (n+1) → ℚ :=
  Fin.cons (values 0) (fun j => values j.succ-values 0)

def p1ReferenceDerivative {n : Nat} (values : Fin (n+1) → ℝ) : Coordinates n →L[ℝ] ℝ :=
  covector (fun j => values j.succ-values 0)

def p1Reference {n : Nat} (values : Fin (n+1) → ℝ) (x : Coordinates n) : ℝ :=
  values 0+p1ReferenceDerivative values x

theorem p1Reference_polynomial {n : Nat} (values : Fin (n+1) → ℚ) (x : Coordinates n) :
    p1Reference (fun k => (values k : ℝ)) x=
      polynomialValue (p1Coefficients values) (affinePowers n) (fun _ => 0) x := by
  rw [affinePolynomial_value]
  simp only [p1Reference,p1ReferenceDerivative,covector_apply,p1Coefficients,
    Fin.cons_zero,Fin.cons_succ,Rat.cast_sub]

theorem p1Reference_barycentric {n : Nat} (values : Fin (n+1) → ℝ) (x : Coordinates n) :
    p1Reference values x=∑ k,barycentric x k*values k := by
  simp only [p1Reference,p1ReferenceDerivative,covector_apply,Fin.sum_univ_succ,
    barycentric,Fin.cases_zero,Fin.cases_succ,height]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have commute : (∑ j,values j.succ*x j)=∑ j,x j*values j.succ :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [commute]
  ring

theorem p1Reference_vertex {n : Nat} (values : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    p1Reference values (simplexVertex k)=values k := by
  rw [p1Reference_barycentric]
  simp [barycentric_simplexVertex]

theorem Cell.inverse_apply {n : Nat} (cell : Cell n) (y : Coordinates n) :
    cell.inverse y=cell.linear.symm (y-cell.origin) := by
  change cell.linear.symm (-cell.origin+y)=_
  simp only [sub_eq_add_neg,add_comm]

def Cell.p1 {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) (y : Coordinates n) : ℝ :=
  p1Reference values (cell.inverse y)

def Cell.p1Derivative {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) : Coordinates n →L[ℝ] ℝ :=
  (p1ReferenceDerivative values).comp cell.linear.symm.toContinuousLinearMap

theorem Cell.p1_affine {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) (y : Coordinates n) :
    cell.p1 values y=(values 0-cell.p1Derivative values cell.origin)+cell.p1Derivative values y := by
  rw [Cell.p1,cell.inverse_apply]
  change values 0+p1ReferenceDerivative values (cell.linear.symm (y-cell.origin))=_
  simp only [_root_.map_sub]
  change values 0+(cell.p1Derivative values y-cell.p1Derivative values cell.origin)=_
  ring

theorem Cell.p1_smooth {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) : ContDiff ℝ ∞ (cell.p1 values) := by
  have affine : cell.p1 values=(fun y => (values 0-cell.p1Derivative values cell.origin)+cell.p1Derivative values y) :=
    funext (cell.p1_affine values)
  rw [affine]
  exact contDiff_const.add (cell.p1Derivative values).contDiff

theorem Cell.p1_hasFDerivAt {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) (y : Coordinates n) :
    HasFDerivAt (cell.p1 values) (cell.p1Derivative values) y := by
  have affine : cell.p1 values=(fun y => (values 0-cell.p1Derivative values cell.origin)+cell.p1Derivative values y) :=
    funext (cell.p1_affine values)
  rw [affine]
  exact (cell.p1Derivative values).hasFDerivAt.const_add _

theorem Cell.p1_map {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) (x : Coordinates n) :
    cell.p1 values (cell.map x)=p1Reference values x := by rw [Cell.p1,cell.inverse_map]

theorem Cell.map_simplexVertex {n : Nat} (cell : Cell n) (k : Fin (n+1)) :
    cell.map (simplexVertex k)=cell.vertex k := by
  refine Fin.cases ?_ (fun _ => rfl) k
  simp [simplexVertex,Cell.vertex,Cell.map_apply]

theorem Cell.p1_vertex {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    cell.p1 values (cell.vertex k)=values k := by
  rw [← cell.map_simplexVertex k,cell.p1_map,p1Reference_vertex]

theorem Cell.p1_facet {n : Nat} (cell : Cell (n+1)) (values : Fin (n+2) → ℝ)
    (face : Fin (n+2)) (x : Coordinates n) :
    cell.p1 values (cell.facetMap face x)=∑ k,barycentric x k*values (facetVertexIndex face k) := by
  calc
    cell.p1 values (cell.facetMap face x)=
        ∑ k,barycentric x k*cell.p1 values (cell.facetVertex face k) := by
      simp_rw [cell.p1_affine]
      rw [cell.facetMap_barycentric,map_sum]
      simp only [map_smul,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ← Finset.sum_mul,barycentric_sum,one_mul]
    _ = _ := by simp_rw [cell.facetVertex_source,cell.p1_vertex]

theorem FacetMatch.p1_trace {n : Nat} {left right : Cell (n+1)} {leftFace rightFace : Fin (n+2)}
    (matching : FacetMatch left leftFace right rightFace) (leftValues rightValues : Fin (n+2) → ℝ)
    (checks : ∀ k,rightValues (facetVertexIndex rightFace k)=
      leftValues (facetVertexIndex leftFace (matching.permutation k))) (x : Coordinates n) :
    right.p1 rightValues (right.facetMap rightFace (permuteSimplex matching.permutation x))=
      left.p1 leftValues (left.facetMap leftFace x) := by
  rw [right.p1_facet,left.p1_facet]
  simp_rw [barycentric_permute,checks]
  exact Equiv.sum_comp matching.permutation (fun k => barycentric x k*leftValues (facetVertexIndex leftFace k))

theorem Cell.p1_zero_trace {n : Nat} (cell : Cell (n+1)) (values : Fin (n+2) → ℝ)
    (face : Fin (n+2)) (checks : ∀ k,values (facetVertexIndex face k)=0) (x : Coordinates n) :
    cell.p1 values (cell.facetMap face x)=0 := by simp [cell.p1_facet,checks]

theorem Cell.rational_linear_basis {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (k j : Fin n) :
    (Cell.ofRationalVertices vertices nondegenerate).linear (Pi.single k 1) j=
      (rationalEdges vertices j k : ℝ) := by
  rw [Cell.rational_linear_apply]
  simp [Pi.single_apply]

/-- A finite forward-matrix check proves the full transported covector. -/
theorem rational_pullback_covector {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (physical reference : Fin n → ℚ)
    (checks : ∀ k,(∑ j,physical j*rationalEdges vertices j k)=reference k) :
    covector (fun j => (physical j : ℝ))=
      (covector (fun j => (reference j : ℝ))).comp
        (Cell.ofRationalVertices vertices nondegenerate).linear.symm.toContinuousLinearMap := by
  let cell := Cell.ofRationalVertices vertices nondegenerate
  let candidate := covector (fun j => (physical j : ℝ))
  have basis (k : Fin n) : candidate (cell.linear (Pi.single k 1))=(reference k : ℝ) := by
    change covector (fun j => (physical j : ℝ))
      ((Cell.ofRationalVertices vertices nondegenerate).linear (Pi.single k 1))=_
    rw [covector_apply]
    simp_rw [Cell.rational_linear_basis]
    exact_mod_cast checks k
  have all (x : Coordinates n) : candidate (cell.linear x)=covector (fun j => (reference j : ℝ)) x := by
    have expansion := linear_apply_sum (candidate.comp cell.linear.toContinuousLinearMap) x
    change candidate (cell.linear x)=∑ k,x k*candidate (cell.linear (Pi.single k 1)) at expansion
    rw [expansion]
    simp_rw [basis]
    simp only [covector_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  ext y
  change candidate y=covector (fun j => (reference j : ℝ)) (cell.linear.symm y)
  rw [← all,cell.linear.apply_symm_apply]

theorem Cell.rational_p1_derivative {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (values : Fin (n+1) → ℚ) (gradient : Fin n → ℚ)
    (checks : ∀ k,(∑ j,gradient j*rationalEdges vertices j k)=values k.succ-values 0) :
    (Cell.ofRationalVertices vertices nondegenerate).p1Derivative (fun k => (values k : ℝ))=
      covector (fun j => (gradient j : ℝ)) := by
  have transported := rational_pullback_covector vertices nondegenerate gradient
    (fun k => values k.succ-values 0) checks
  simpa only [Cell.p1Derivative,p1ReferenceDerivative,Rat.cast_sub] using transported.symm

#print axioms SciCert.FEM.SimplexIntegration.p1Reference_barycentric
#print axioms SciCert.FEM.SimplexIntegration.p1Reference_polynomial
#print axioms SciCert.FEM.SimplexIntegration.p1Reference_vertex
#print axioms SciCert.FEM.SimplexIntegration.Cell.inverse_apply
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_affine
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_smooth
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_hasFDerivAt
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_map
#print axioms SciCert.FEM.SimplexIntegration.Cell.map_simplexVertex
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_vertex
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_facet
#print axioms SciCert.FEM.SimplexIntegration.FacetMatch.p1_trace
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_zero_trace
#print axioms SciCert.FEM.SimplexIntegration.Cell.rational_linear_basis
#print axioms SciCert.FEM.SimplexIntegration.rational_pullback_covector
#print axioms SciCert.FEM.SimplexIntegration.Cell.rational_p1_derivative
end
end SciCert.FEM.SimplexIntegration
