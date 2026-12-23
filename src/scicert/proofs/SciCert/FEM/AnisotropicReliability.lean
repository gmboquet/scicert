import SciCert.FEM.RT0Residual
import SciCert.FEM.FluxReliability

/-! Exact tensor-weighted RT0 residual integration and output enclosures.
The host checker establishes symmetry, positive leading principal minors and
rational inverse arithmetic. This file proves what the resulting rational
recipe denotes; it does not silently turn a matrix label into an SPD proof. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped BigOperators

/-- Physical diffusive flux ``A grad u_h`` for a piecewise constant P1
gradient. Keeping this map explicit prevents the weighted residual from being
mistaken for ``(q-grad u_h)^T A^-1 (q-grad u_h)``. -/
def rt0ConstitutiveGradient {n : Nat} (diffusion : Matrix (Fin n) (Fin n) ℚ)
    (trialGradient : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j,diffusion i j*trialGradient j

/-- Complete ordered-pair moment recipe for
``(q-A grad u_h)^T A^-1 (q-A grad u_h)`` on one physical simplex. -/
def rt0CellWeightedResidualSquared {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (constant : Fin n → ℚ) (drift : ℚ) (diffusion inverseDiffusion : Matrix (Fin n) (Fin n) ℚ)
    (trialGradient : Fin n → ℚ) : ℚ :=
  rationalJacobian vertices*∑ i,∑ j,inverseDiffusion i j*
    polynomialMoment (fun p : (Fin (n+1)) × (Fin (n+1)) =>
      rt0ResidualCoefficients vertices constant drift 1 (rt0ConstitutiveGradient diffusion trialGradient) i p.1*
        rt0ResidualCoefficients vertices constant drift 1 (rt0ConstitutiveGradient diffusion trialGradient) j p.2)
      (fun p k => affinePowers n p.1 k+affinePowers n p.2 k) (fun _ => 0)

/-- The scalar coefficient in this definition is deliberately immaterial:
``1`` is used only to reuse the unweighted RT0 residual coefficients. -/
theorem weighted_polynomial_product {n : Nat} (first second : Fin (n+1) → ℚ)
    (x : Coordinates n) :
    polynomialValue first (affinePowers n) (fun _ => 0) x*
      polynomialValue second (affinePowers n) (fun _ => 0) x=
    polynomialValue (fun p : (Fin (n+1)) × (Fin (n+1)) => first p.1*second p.2)
      (fun p j => affinePowers n p.1 j+affinePowers n p.2 j) (fun _ => 0) x := by
  simp only [polynomialValue,Fintype.sum_prod_type,Rat.cast_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← weightedMonomial_mul (affinePowers n i) (affinePowers n j) 0 0]
  ring

/-- The rational weighted recipe is the actual Lebesgue integral of every
ordered component pair of ``q-A grad u_h``, including anisotropic cross terms. -/
theorem Cell.rt0_weighted_residual_integral {n : Nat}
    (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0)
    (constant : Fin n → ℚ) (drift : ℚ) (diffusion inverseDiffusion : Matrix (Fin n) (Fin n) ℚ)
    (trialGradient : Fin n → ℚ) :
    (∫ y in (Cell.ofRationalVertices vertices nondegenerate).domain,∑ i,∑ j,
      (inverseDiffusion i j : ℝ)*
        (((Cell.ofRationalVertices vertices nondegenerate).pushFlux
          (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y i)-
            (rt0ConstitutiveGradient diffusion trialGradient i : ℝ))*
        (((Cell.ofRationalVertices vertices nondegenerate).pushFlux
          (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)-
            (rt0ConstitutiveGradient diffusion trialGradient j : ℝ)))=
      (rt0CellWeightedResidualSquared vertices constant drift diffusion inverseDiffusion trialGradient : ℝ) := by
  let cell := Cell.ofRationalVertices vertices nondegenerate
  let coefficient := fun i => rt0ResidualCoefficients vertices constant drift 1
    (rt0ConstitutiveGradient diffusion trialGradient) i
  change (∫ y in cell.domain,∑ i,∑ j,(inverseDiffusion i j : ℝ)*
    ((cell.pushFlux (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y i)-
      (rt0ConstitutiveGradient diffusion trialGradient i : ℝ))*
    ((cell.pushFlux (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)-
      (rt0ConstitutiveGradient diffusion trialGradient j : ℝ)))=_
  have polynomial (i : Fin n) (y : Coordinates n) :
      (cell.pushFlux (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y i)-
        (rt0ConstitutiveGradient diffusion trialGradient i : ℝ)=
      polynomialValue (coefficient i) (affinePowers n) (fun _ => 0) (cell.inverse y) := by
    simpa only [coefficient,cell,Rat.cast_one,one_mul] using
      Cell.rt0_residual_polynomial vertices nondegenerate constant drift 1
        (rt0ConstitutiveGradient diffusion trialGradient) y i
  simp_rw [polynomial]
  have product (i j : Fin n) (y : Coordinates n) :
      polynomialValue (coefficient i) (affinePowers n) (fun _ => 0) (cell.inverse y)*
        polynomialValue (coefficient j) (affinePowers n) (fun _ => 0) (cell.inverse y)=
      polynomialValue (fun p : (Fin (n+1)) × (Fin (n+1)) => coefficient i p.1*coefficient j p.2)
        (fun p k => affinePowers n p.1 k+affinePowers n p.2 k) (fun _ => 0) (cell.inverse y) :=
    weighted_polynomial_product (coefficient i) (coefficient j) (cell.inverse y)
  simp_rw [mul_assoc,product]
  have integrable (i j : Fin n) : IntegrableOn (fun y => (inverseDiffusion i j : ℝ)*
      polynomialValue (fun p : (Fin (n+1)) × (Fin (n+1)) => coefficient i p.1*coefficient j p.2)
        (fun p k => affinePowers n p.1 k+affinePowers n p.2 k) (fun _ => 0) (cell.inverse y)) cell.domain := by
    apply ContinuousOn.integrableOn_compact cell.domain_compact
    exact (continuous_const.mul ((polynomialValue_continuous _ _ _).comp
      cell.homeomorph.symm.continuous)).continuousOn
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => integrable i j))]
  simp only [rt0CellWeightedResidualSquared,Rat.cast_mul,Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => integrable i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul]
  change (inverseDiffusion i j : ℝ)*(∫ y in cell.domain,
    polynomialValue (fun p : (Fin (n+1)) × (Fin (n+1)) => coefficient i p.1*coefficient j p.2)
      (fun p k => affinePowers n p.1 k+affinePowers n p.2 k) (fun _ => 0) (cell.inverse y))=_
  rw [Cell.polynomial_integral,Cell.rational_jacobian]
  simp only [coefficient]
  ring

end SciCert.FEM.SimplexIntegration

namespace SciCert.FEM.Variational
open scoped InnerProductSpace BigOperators
noncomputable section
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A computable majorant, defect and evaluation radius yields an actual
lower/upper enclosure for the declared output of the weak solution. -/
theorem Gradient.dual_output_enclosure {p : Problem V} (g : Gradient p H) (stable : Stable p)
    (defined : p.Defined) (flux : H) (candidate : V) (output : V →L[ℝ] ℝ) (dual : H)
    (representation : ∀ v,output v=⟪dual,g.map v⟫_ℝ) (reported evaluation radius lower upper : ℝ)
    (evaluationBound : |output candidate-reported| ≤ evaluation)
    (radiusBound : ‖dual‖*(‖flux-g.map candidate‖+‖g.defect flux‖/Real.sqrt stable.alpha)+
      evaluation ≤ radius) (lowerBound : lower ≤ reported-radius) (upperBound : reported+radius ≤ upper) :
    lower ≤ output (p.value defined) ∧ output (p.value defined) ≤ upper := by
  have error := (g.dual_output_error stable defined flux candidate output dual representation reported evaluation
    evaluationBound).trans radiusBound
  have sides := abs_le.mp error
  constructor <;> linarith

#print axioms SciCert.FEM.SimplexIntegration.rt0ConstitutiveGradient
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_weighted_residual_integral
#print axioms SciCert.FEM.Variational.Gradient.dual_output_enclosure
end
end SciCert.FEM.Variational
