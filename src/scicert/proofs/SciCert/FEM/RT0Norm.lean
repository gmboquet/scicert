import SciCert.FEM.HDiv

/-! Exact finite Euclidean RT0 flux norms from rational source geometry.
Physical Piola components are affine reference polynomials. Their complete
squared moments retain cross terms and the actual absolute Jacobian. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set

def affinePowers (n : Nat) : Fin (n+1) → Fin n → Nat :=
  Fin.cases (fun _ => 0) (fun j => Pi.single j 1)

def rt0ComponentCoefficients {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (constant : Fin n → ℚ) (drift : ℚ) (j : Fin n) : Fin (n+1) → ℚ :=
  Fin.cons ((rationalJacobian vertices)⁻¹*∑ k,rationalEdges vertices j k*constant k)
    (fun k => (rationalJacobian vertices)⁻¹*rationalEdges vertices j k*drift)

def rt0CellNormSquared {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (constant : Fin n → ℚ) (drift : ℚ) : ℚ :=
  rationalJacobian vertices*∑ j,squaredMoment (rt0ComponentCoefficients vertices constant drift j)
    (affinePowers n) (fun _ => 0)

def rt0MeshNormSquared {n count : Nat} (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) : ℚ :=
  ∑ i,rt0CellNormSquared (vertices i) (constant i) (drift i)

noncomputable section

theorem affinePolynomial_value {n : Nat} (coefficients : Fin (n+1) → ℚ) (x : Coordinates n) :
    polynomialValue coefficients (affinePowers n) (fun _ => 0) x=
      (coefficients 0 : ℝ)+∑ k,(coefficients k.succ : ℝ)*x k := by
  simp [polynomialValue,Fin.sum_univ_succ,affinePowers,weightedMonomial,monomial,Pi.single_apply]

theorem Cell.rational_linear_apply {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (x : Coordinates n) (j : Fin n) :
    (Cell.ofRationalVertices vertices nondegenerate).linear x j=
      ∑ k,(rationalEdges vertices j k : ℝ)*x k := by
  rw [Cell.linear_apply]
  simp [Cell.ofRationalVertices,Cell.ofVertices,edgeFromVertices,realVertices,
    rationalEdges,Matrix.mulVec,dotProduct]

theorem Cell.rt0_component_polynomial {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift : ℚ)
    (y : Coordinates n) (j : Fin n) :
    (Cell.ofRationalVertices vertices nondegenerate).pushFlux
      (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j=
    polynomialValue (rt0ComponentCoefficients vertices constant drift j) (affinePowers n) (fun _ => 0)
      ((Cell.ofRationalVertices vertices nondegenerate).inverse y) := by
  rw [affinePolynomial_value]
  unfold Cell.pushFlux
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [Cell.rational_linear_apply,Cell.rational_jacobian]
  simp only [rt0Flux,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rt0ComponentCoefficients,
    Fin.cons_zero,Fin.cons_succ,Rat.cast_mul,Rat.cast_inv,Rat.cast_sum]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib,mul_add]
  simp_rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Cell.rt0_component_integral {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift : ℚ) (j : Fin n) :
    (∫ y in (Cell.ofRationalVertices vertices nondegenerate).domain,
      ((Cell.ofRationalVertices vertices nondegenerate).pushFlux
        (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)^2)=
      ((rationalJacobian vertices)*squaredMoment (rt0ComponentCoefficients vertices constant drift j)
        (affinePowers n) (fun _ => 0) : ℚ) := by
  simp_rw [Cell.rt0_component_polynomial]
  rw [Cell.polynomial_square,Cell.rational_jacobian,Rat.cast_mul]

theorem Cell.rt0_norm_integral {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift : ℚ) :
    (∫ y in (Cell.ofRationalVertices vertices nondegenerate).domain,
      ∑ j,((Cell.ofRationalVertices vertices nondegenerate).pushFlux
        (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)^2)=
      (rt0CellNormSquared vertices constant drift : ℝ) := by
  have continuous := (Cell.ofRationalVertices vertices nondegenerate).pushFlux_continuous
    (rt0Flux_c1 (fun k => (constant k : ℝ)) (drift : ℝ)).continuous
  have integrable (j : Fin n) : IntegrableOn (fun y =>
      ((Cell.ofRationalVertices vertices nondegenerate).pushFlux
        (rt0Flux (fun k => (constant k : ℝ)) (drift : ℝ)) y j)^2)
      (Cell.ofRationalVertices vertices nondegenerate).domain :=
    (((continuous_apply j).comp continuous).pow 2).continuousOn.integrableOn_compact
      (Cell.ofRationalVertices vertices nondegenerate).domain_compact
  rw [integral_finset_sum _ (fun j _ => integrable j)]
  simp_rw [Cell.rt0_component_integral]
  simp only [rt0CellNormSquared,Rat.cast_mul,Rat.cast_sum,Finset.mul_sum]

theorem rt0CellNormSquared_nonnegative {n : Nat} (vertices : Fin (n+1) → Fin n → ℚ)
    (nondegenerate : (rationalEdges vertices).det ≠ 0) (constant : Fin n → ℚ) (drift : ℚ) :
    0≤rt0CellNormSquared vertices constant drift := by
  have nonnegative : (0 : ℝ)≤(rt0CellNormSquared vertices constant drift : ℝ) := by
    rw [← Cell.rt0_norm_integral vertices nondegenerate]
    exact integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  exact_mod_cast nonnegative

theorem SeparatedMesh.field_zero_of_notMem {n count : Nat} (mesh : SeparatedMesh n count)
    {E : Type*} [AddCommMonoid E] (fields : Fin count → Coordinates n → E)
    {y : Coordinates n} (outside : y ∉ mesh.domain) : mesh.field fields y=0 := by
  classical
  unfold SeparatedMesh.field
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (fun member => outside (mem_iUnion.mpr ⟨i,member⟩)) _

theorem SeparatedMesh.field_norm_integral {n count : Nat} (mesh : SeparatedMesh n count)
    (fields : Fin count → Coordinates n → Coordinates n) (continuous : ∀ i,Continuous (fields i)) :
    (∫ y,∑ j,mesh.field fields y j^2)=
      ∑ i,∫ y in (mesh.cell i).domain,∑ j,fields i y j^2 := by
  have integrable (i : Fin count) : IntegrableOn
      (fun y => ∑ j,fields i y j^2) (mesh.cell i).domain := by
    apply ContinuousOn.integrableOn_compact (mesh.cell i).domain_compact
    apply Continuous.continuousOn
    exact continuous_finset_sum _ (fun j _ =>
      (((continuous_apply j).comp (continuous i)).pow 2))
  have exterior (y : Coordinates n) (outside : y ∉ mesh.domain) : (∑ j,mesh.field fields y j^2)=0 := by
    have zero : mesh.field fields y=0 := mesh.field_zero_of_notMem _ outside
    simp [zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero exterior]
  exact mesh.field_comp_integral fields (fun v => ∑ j,v j^2) integrable

theorem SeparatedMesh.flux_norm_integral {n count : Nat} (mesh : SeparatedMesh n count)
    (q : Fin count → Coordinates n → Coordinates n) (continuous : ∀ i,Continuous (q i)) :
    (∫ y,∑ j,mesh.flux q y j^2)=
      ∑ i,∫ y in (mesh.cell i).domain,∑ j,(mesh.cell i).pushFlux (q i) y j^2 :=
  mesh.field_norm_integral _ (fun i => (mesh.cell i).pushFlux_continuous (continuous i))

/-- Every input is finite rational data. The correspondence premise identifies
the actual source cells, not a numerical norm asserted by a certificate. -/
theorem SeparatedMesh.rational_rt0_norm_integral {n count : Nat} (mesh : SeparatedMesh n count)
    (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (nondegenerate : ∀ i,(rationalEdges (vertices i)).det ≠ 0)
    (cells : ∀ i,mesh.cell i=Cell.ofRationalVertices (vertices i) (nondegenerate i))
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) :
    (∫ y,∑ j,mesh.flux (rationalRT0Family constant drift) y j^2)=
      (rt0MeshNormSquared vertices constant drift : ℝ) := by
  rw [mesh.flux_norm_integral (rationalRT0Family constant drift) (fun _ => (rt0Flux_c1 _ _).continuous)]
  simp only [rt0MeshNormSquared,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cells i]
  exact Cell.rt0_norm_integral (vertices i) (nondegenerate i) (constant i) (drift i)

theorem rt0MeshNormSquared_nonnegative {n count : Nat}
    (vertices : Fin count → Fin (n+1) → Fin n → ℚ)
    (nondegenerate : ∀ i,(rationalEdges (vertices i)).det ≠ 0)
    (constant : Fin count → Fin n → ℚ) (drift : Fin count → ℚ) :
    0≤rt0MeshNormSquared vertices constant drift :=
  Finset.sum_nonneg (fun i _ => rt0CellNormSquared_nonnegative (vertices i) (nondegenerate i) (constant i) (drift i))

#print axioms SciCert.FEM.SimplexIntegration.affinePolynomial_value
#print axioms SciCert.FEM.SimplexIntegration.Cell.rational_linear_apply
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_component_polynomial
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_component_integral
#print axioms SciCert.FEM.SimplexIntegration.Cell.rt0_norm_integral
#print axioms SciCert.FEM.SimplexIntegration.rt0CellNormSquared_nonnegative
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.field_zero_of_notMem
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.field_norm_integral
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.flux_norm_integral
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.rational_rt0_norm_integral
#print axioms SciCert.FEM.SimplexIntegration.rt0MeshNormSquared_nonnegative
end
end SciCert.FEM.SimplexIntegration
