import SciCert.FEM.AffineCell

/-! Exact rational-vertex geometry and polynomial majorants on actual affine
cells. The vertex matrix fixes the Jacobian used in every integral bound. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set

def rationalEdges {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => vertices j.succ i-vertices 0 i

def rationalJacobian {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ) : ℚ :=
  |(rationalEdges vertices).det|

noncomputable section

def realVertices {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ) : Fin (n+1) → Coordinates n :=
  fun i j => (vertices i j : ℝ)

theorem rationalEdges_cast {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ) :
    (rationalEdges vertices).map (Rat.castHom ℝ)=edgeFromVertices (realVertices vertices) := by
  ext i j
  simp [rationalEdges,edgeFromVertices,realVertices]

theorem edges_det_cast {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ) :
    ((rationalEdges vertices).det : ℝ)=(edgeFromVertices (realVertices vertices)).det := by
  have result := (Rat.castHom ℝ).map_det (rationalEdges vertices)
  change ((rationalEdges vertices).det : ℝ)=((rationalEdges vertices).map (Rat.castHom ℝ)).det at result
  rw [rationalEdges_cast] at result
  exact result

def Cell.ofRationalVertices {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) : Cell n :=
  Cell.ofVertices (realVertices vertices) (by
    rw [← edges_det_cast]
    exact_mod_cast nondegenerate)

theorem Cell.ofRationalVertices_vertex {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (i : Fin (n+1)) :
    (Cell.ofRationalVertices vertices nondegenerate).vertex i=realVertices vertices i :=
  Cell.ofVertices_vertex _ _ _

theorem Cell.rational_jacobian {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) :
    (Cell.ofRationalVertices vertices nondegenerate).jacobian=(rationalJacobian vertices : ℝ) := by
  change |(edgeFromVertices (realVertices vertices)).det| = _
  rw [← edges_det_cast]
  simp only [rationalJacobian,Rat.cast_abs]

theorem Cell.polynomial_integral {n : Nat} (cell : Cell n) {ι : Type*} [Fintype ι]
    (coefficients : ι → ℚ) (powers : ι → Fin n → Nat) (heights : ι → Nat) :
    (∫ y in cell.domain,polynomialValue coefficients powers heights (cell.inverse y)) =
      cell.jacobian*(polynomialMoment coefficients powers heights : ℝ) := by
  rw [cell.integral_change]
  simp_rw [cell.inverse_map]
  rw [polynomialMoment_cast]

theorem Cell.polynomial_square {n : Nat} (cell : Cell n) {ι : Type*} [Fintype ι]
    (coefficients : ι → ℚ) (powers : ι → Fin n → Nat) (heights : ι → Nat) :
    (∫ y in cell.domain,(polynomialValue coefficients powers heights (cell.inverse y))^2) =
      cell.jacobian*(squaredMoment coefficients powers heights : ℝ) := by
  rw [cell.integral_change]
  simp_rw [cell.inverse_map]
  rw [squaredMoment_cast]

/-- The source-vertex Jacobian multiplies the squared moment before the radius
check. Neither orientation signs nor reference-cell radii may replace it. -/
theorem rational_cell_l2_bound {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) {ι : Type*} [Fintype ι]
    (coefficients : ι → ℚ) (powers : ι → Fin n → Nat) (heights : ι → Nat) (radius : ℚ)
    (nonnegative : 0 ≤ radius)
    (bound : rationalJacobian vertices*squaredMoment coefficients powers heights ≤ radius^2) :
    Real.sqrt (∫ y in (Cell.ofRationalVertices vertices nondegenerate).domain,
      (polynomialValue coefficients powers heights ((Cell.ofRationalVertices vertices nondegenerate).inverse y))^2) ≤
        (radius : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast nonnegative
  · rw [Cell.polynomial_square,Cell.rational_jacobian]
    exact_mod_cast bound

#print axioms rationalEdges_cast
#print axioms edges_det_cast
#print axioms Cell.ofRationalVertices_vertex
#print axioms Cell.rational_jacobian
#print axioms Cell.polynomial_integral
#print axioms Cell.polynomial_square
#print axioms rational_cell_l2_bound
end
end SciCert.FEM.SimplexIntegration
