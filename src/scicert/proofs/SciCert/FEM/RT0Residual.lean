import SciCert.FEM.RT0Norm

/-! Exact finite residual norms for a physical piecewise constant trial
gradient. Gradient/source correspondence is supplied by the separate variational
bridge; these recipes do not assert that arbitrary data are a weak gradient. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set

def rt0ResidualCoefficients {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (constant : Fin n → ℚ) (drift diffusion : ℚ) (trialGradient : Fin n → ℚ) (j : Fin n) : Fin (n+1) → ℚ :=
  Fin.cons (rt0ComponentCoefficients vertices constant drift j 0-diffusion*trialGradient j)
    (fun k => rt0ComponentCoefficients vertices constant drift j k.succ)

def rt0CellResidualSquared {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (constant : Fin n → ℚ) (drift diffusion : ℚ) (trialGradient : Fin n → ℚ) : ℚ :=
  rationalJacobian vertices*∑ j,squaredMoment
    (rt0ResidualCoefficients vertices constant drift diffusion trialGradient j) (affinePowers n) (fun _ => 0)

def rt0MeshResidualSquared {n count : Nat} (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) : ℚ :=
  ∑ i,rt0CellResidualSquared (vertices i) (constant i) (drift i) diffusion (trialGradient i)

noncomputable section

def SeparatedMesh.constantGradient {n count : Nat} (mesh : SeparatedMesh n count)
    (trialGradient : Fin count → Fin n → ℚ) : Coordinates n → Coordinates n :=
  mesh.field (fun i _ j => (trialGradient i j : ℝ))

def SeparatedMesh.rt0Residual {n count : Nat} (mesh : SeparatedMesh n count)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) : Coordinates n → Coordinates n :=
  mesh.field (fun i y => (mesh.cell i).pushFlux (rationalRT0Family constant drift i) y-
    (diffusion : ℝ) • (fun j => (trialGradient i j : ℝ)))

theorem SeparatedMesh.rt0Residual_eq {n count : Nat} (mesh : SeparatedMesh n count)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) :
    mesh.rt0Residual constant drift diffusion trialGradient=
      mesh.flux (rationalRT0Family constant drift)-(diffusion : ℝ) • mesh.constantGradient trialGradient := by
  classical
  funext y
  unfold SeparatedMesh.rt0Residual SeparatedMesh.flux SeparatedMesh.constantGradient SeparatedMesh.field
  simp only [← Finset.sum_sub_distrib,Finset.smul_sum,Pi.sub_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases member : y ∈ (mesh.cell i).domain <;> simp [member]

theorem SeparatedMesh.constantGradient_memLp {n count : Nat} (mesh : SeparatedMesh n count)
    (trialGradient : Fin count → Fin n → ℚ) : MemLp (mesh.constantGradient trialGradient) 2 volume :=
  mesh.field_memLp _ (fun _ => continuous_const) 2

theorem SeparatedMesh.rt0Residual_memLp {n count : Nat} (mesh : SeparatedMesh n count)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) : MemLp (mesh.rt0Residual constant drift diffusion trialGradient) 2 volume := by
  rw [mesh.rt0Residual_eq]
  exact (mesh.flux_memLp (fun _ => (rt0Flux_c1 _ _).continuous) 2).sub
    ((mesh.constantGradient_memLp trialGradient).const_smul (diffusion : ℝ))

theorem Cell.rt0_residual_polynomial {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift diffusion : ℚ)
    (trialGradient : Fin n → ℚ) (y : Coordinates n) (j : Fin n) :
    ((Cell.ofRationalVertices vertices nondegenerate).pushFlux
      (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)-(diffusion : ℝ)*(trialGradient j : ℝ)=
    polynomialValue (rt0ResidualCoefficients vertices constant drift diffusion trialGradient j)
      (affinePowers n) (fun _ => 0) ((Cell.ofRationalVertices vertices nondegenerate).inverse y) := by
  rw [Cell.rt0_component_polynomial,affinePolynomial_value,affinePolynomial_value]
  simp only [rt0ResidualCoefficients,Fin.cons_zero,Fin.cons_succ,Rat.cast_sub,Rat.cast_mul]
  ring

theorem Cell.rt0_residual_integral {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift diffusion : ℚ)
    (trialGradient : Fin n → ℚ) :
    (∫ y in (Cell.ofRationalVertices vertices nondegenerate).domain,∑ j,
      (((Cell.ofRationalVertices vertices nondegenerate).pushFlux
        (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)-(diffusion : ℝ)*(trialGradient j : ℝ))^2)=
      (rt0CellResidualSquared vertices constant drift diffusion trialGradient : ℝ) := by
  simp_rw [Cell.rt0_residual_polynomial]
  have integrable (j : Fin n) : IntegrableOn (fun y =>
      (polynomialValue (rt0ResidualCoefficients vertices constant drift diffusion trialGradient j)
        (affinePowers n) (fun _ => 0) ((Cell.ofRationalVertices vertices nondegenerate).inverse y))^2)
      (Cell.ofRationalVertices vertices nondegenerate).domain :=
    (((polynomialValue_continuous _ _ _).comp
      (Cell.ofRationalVertices vertices nondegenerate).homeomorph.symm.continuous).pow 2).continuousOn.integrableOn_compact
        (Cell.ofRationalVertices vertices nondegenerate).domain_compact
  rw [integral_finset_sum _ (fun j _ => integrable j)]
  simp_rw [Cell.polynomial_square,Cell.rational_jacobian]
  simp only [rt0CellResidualSquared,Rat.cast_mul,Rat.cast_sum,Finset.mul_sum]

theorem SeparatedMesh.rational_rt0_residual_integral {n count : Nat} (mesh : SeparatedMesh n count)
    (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (nondegenerate : ∀ i,(rationalEdges (vertices i)).det ≠ 0)
    (cells : ∀ i,mesh.cell i=Cell.ofRationalVertices (vertices i) (nondegenerate i))
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) :
    (∫ y,∑ j,(mesh.rt0Residual constant drift diffusion trialGradient y j)^2)=
      (rt0MeshResidualSquared vertices constant drift diffusion trialGradient : ℝ) := by
  have continuous (i : Fin count) : Continuous (fun y =>
      (mesh.cell i).pushFlux (rationalRT0Family constant drift i) y-
        (diffusion : ℝ) • (fun j => (trialGradient i j : ℝ))) :=
    ((mesh.cell i).pushFlux_continuous (rt0Flux_c1 _ _).continuous).sub continuous_const
  rw [SeparatedMesh.rt0Residual,mesh.field_norm_integral _ continuous]
  simp only [rt0MeshResidualSquared,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cells i]
  exact Cell.rt0_residual_integral (vertices i) (nondegenerate i) (constant i) (drift i) diffusion (trialGradient i)

theorem rt0MeshResidualSquared_nonnegative {n count : Nat}
    (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (nondegenerate : ∀ i,(rationalEdges (vertices i)).det ≠ 0)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) (diffusion : ℚ)
    (trialGradient : Fin count → Fin n → ℚ) :
    0≤rt0MeshResidualSquared vertices constant drift diffusion trialGradient := by
  apply Finset.sum_nonneg
  intro i _
  have positive : (0 : ℝ)≤(rt0CellResidualSquared (vertices i) (constant i) (drift i) diffusion (trialGradient i) : ℝ) := by
    rw [← Cell.rt0_residual_integral (vertices i) (nondegenerate i)]
    exact integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact_mod_cast positive

#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.rt0Residual_eq
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.constantGradient_memLp
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.rt0Residual_memLp
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_residual_polynomial
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_residual_integral
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.rational_rt0_residual_integral
#print axioms SciCert.FEM.SimplexIntegration.rt0MeshResidualSquared_nonnegative
end
end SciCert.FEM.SimplexIntegration
