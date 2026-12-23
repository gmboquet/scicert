import PoissonWeak
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General MeasureTheory
open scoped BigOperators

def cellSlope {n} (mesh : IntervalMesh n) (values : Vector Rat (n+1)) (c : Fin n) : Rat := nodalDifference values c/mesh.length c

noncomputable def p1Value {n} (mesh : IntervalMesh n) (values : Vector Rat (n+1)) (c : Fin n) (x : ℝ) : ℝ :=
  (values.get c.castSucc : ℝ)+(cellSlope mesh values c : ℝ)*(x-leftNode mesh c)

theorem cell_length_cast {n} (mesh : IntervalMesh n) (c : Fin n) :
    (mesh.length c : ℝ)=rightNode mesh c-leftNode mesh c := by simp only [IntervalMesh.length,rightNode,leftNode,Rat.cast_sub]

theorem p1_right {n} (mesh : IntervalMesh n) (values : Vector Rat (n+1)) (c : Fin n) :
    p1Value mesh values c (rightNode mesh c)=(values.get c.succ : ℝ) := by
  unfold p1Value cellSlope
  rw [← cell_length_cast,Rat.cast_div,div_mul_cancel₀]
  · simp [nodalDifference]
  · exact_mod_cast ne_of_gt (mesh.length_positive c)

noncomputable def p1Field {n} {mesh : IntervalMesh n} (values : HomogeneousNodalField mesh) : DirichletField mesh where
  nodes := fun i => (values.values.get i : ℝ)
  value := p1Value mesh values.values
  gradient := fun c _ => (cellSlope mesh values.values c : ℝ)
  derivative := by
    intro c x
    convert (((hasDerivAt_id x).sub_const (leftNode mesh c)).const_mul (cellSlope mesh values.values c : ℝ)).const_add (values.values.get c.castSucc : ℝ) using 1 <;> simp [p1Value]
  continuous_gradient := fun _ => continuous_const
  left_value := by intro c;simp [p1Value]
  right_value := p1_right mesh values.values
  left_boundary := by rw [values.left,Rat.cast_zero]
  right_boundary := by rw [values.right,Rat.cast_zero]

theorem p1_energy_assembly {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (u v : HomogeneousNodalField mesh) : energyPair material (p1Field u) (p1Field v)=(weakForm material u.values v.values : ℝ) := by
  unfold energyPair weakForm
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∫ _ in leftNode mesh c..rightNode mesh c,(material.coefficient.get c : ℝ)*(cellSlope mesh u.values c : ℝ)*(cellSlope mesh v.values c : ℝ)) = _
  rw [intervalIntegral.integral_const,smul_eq_mul,← cell_length_cast]
  simp only [elementForm,elementStiffness,cellSlope,Rat.cast_div,Rat.cast_mul]
  have h : (mesh.length c : ℝ)≠0 := by exact_mod_cast ne_of_gt (mesh.length_positive c)
  field_simp [h]

/- Exact antiderivatives establish continuum integration. No quadrature-success
   flag or convergence extrapolation is accepted as an error theorem. -/
theorem integral_affine (a b k l slope : ℝ) :
    (∫ x in a..b,k*(l+slope*(x-a)))=k*(l*(b-a)+slope*(b-a)^2/2) := by
  have derivative : ∀ x,HasDerivAt (fun y => k*(l*(y-a)+slope*(y-a)^2/2)) (k*(l+slope*(x-a))) x := by
    intro x
    have h := (hasDerivAt_id x).sub_const a
    convert ((h.const_mul l).add (((h.pow 2).const_mul slope).div_const 2)).const_mul k using 1 <;> dsimp only [id] <;> ring
  have continuous : Continuous (fun x => k*(l+slope*(x-a))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x) (continuous.intervalIntegrable a b)]
  ring

theorem p1_load_assembly {n} {mesh : IntervalMesh n} (load : Vector Rat n) (v : HomogeneousNodalField mesh) :
    loadPair load (p1Field v)=(∑ c,load.get c*mesh.length c/2*(v.values.get c.castSucc+v.values.get c.succ) : Rat) := by
  unfold loadPair
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∫ x in leftNode mesh c..rightNode mesh c,(load.get c : ℝ)*((v.values.get c.castSucc : ℝ)+(cellSlope mesh v.values c : ℝ)*(x-leftNode mesh c))) = _
  rw [integral_affine,← cell_length_cast]
  simp only [cellSlope,nodalDifference,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
  have h : (mesh.length c : ℝ)≠0 := by exact_mod_cast ne_of_gt (mesh.length_positive c)
  field_simp [h];ring

def squaredError {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux candidate : Vector Rat (n+1)) : Rat :=
  ∑ c,let h := mesh.length c
       let r := flux.get c.castSucc-material.coefficient.get c*cellSlope mesh candidate c
       (h*r^2-h^2*r*load.get c+h^3*(load.get c)^2/3)/material.coefficient.get c

theorem integral_affine_square_div (a b r f diffusion : ℝ) :
    (∫ x in a..b,(r-f*(x-a))^2/diffusion)=
      ((b-a)*r^2-(b-a)^2*r*f+(b-a)^3*f^2/3)/diffusion := by
  have derivative : ∀ x,HasDerivAt
      (fun y => (r^2*(y-a)-r*f*(y-a)^2+(f^2/3)*(y-a)^3)/diffusion)
      ((r-f*(x-a))^2/diffusion) x := by
    intro x
    have h := (hasDerivAt_id x).sub_const a
    convert (((h.const_mul (r^2)).sub ((h.pow 2).const_mul (r*f))).add
      ((h.pow 3).const_mul (f^2/3))).div_const diffusion using 1 <;> dsimp only [id] <;> ring
  have continuous : Continuous (fun x => (r-f*(x-a))^2/diffusion) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x) (continuous.intervalIntegrable a b)]
  ring

theorem PoissonCertificate.error_energy_exact {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) (candidate : HomogeneousNodalField mesh) :
    energyPair material (certificate.field.sub (p1Field candidate)) (certificate.field.sub (p1Field candidate))=
      (squaredError material load flux candidate.values : ℝ) := by
  unfold energyPair squaredError
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  have positive : (material.coefficient.get c : ℝ)≠0 := by exact_mod_cast ne_of_gt (material.positive c)
  have same : (fun x => (material.coefficient.get c : ℝ)*
      (cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)-(cellSlope mesh candidate.values c : ℝ))*
      (cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)-(cellSlope mesh candidate.values c : ℝ))) =
      (fun x => ((flux.get c.castSucc : ℝ)-(material.coefficient.get c : ℝ)*(cellSlope mesh candidate.values c : ℝ)-
        (load.get c : ℝ)*(x-leftNode mesh c))^2/(material.coefficient.get c : ℝ)) := by
    funext x;dsimp [cellFlux];field_simp [positive];ring
  change (∫ x in leftNode mesh c..rightNode mesh c,(material.coefficient.get c : ℝ)*
      (cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)-(cellSlope mesh candidate.values c : ℝ))*
      (cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)-(cellSlope mesh candidate.values c : ℝ))) = _
  rw [same,integral_affine_square_div,← cell_length_cast]
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

structure EnergyCertificate {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux)
    (candidate : HomogeneousNodalField mesh) (radius : Rat) : Type where
  nonnegative : 0 ≤ radius
  checked : squaredError material load flux candidate.values ≤ radius^2

def certifyEnergy {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (poisson : PoissonCertificate material load solution flux)
    (candidate : HomogeneousNodalField mesh) (radius : Rat) : Option (EnergyCertificate poisson candidate radius) :=
  if nonnegative : 0 ≤ radius then
    if checked : squaredError material load flux candidate.values ≤ radius^2 then some ⟨nonnegative,checked⟩ else none
  else none

theorem EnergyCertificate.all_weak_solutions {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} {poisson : PoissonCertificate material load solution flux}
    {candidate : HomogeneousNodalField mesh} {radius} (certificate : EnergyCertificate poisson candidate radius)
    (u : DirichletField mesh) (weak : WeakSolution material load u) :
    Real.sqrt (energyPair material (u.sub (p1Field candidate)) (u.sub (p1Field candidate))) ≤ (radius : ℝ) := by
  rw [weak_solution_error_energy material load u poisson.field (p1Field candidate) weak poisson.weak_solution,
    poisson.error_energy_exact]
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast certificate.nonnegative
  · exact_mod_cast certificate.checked

#print axioms p1_right
#print axioms p1Field
#print axioms p1_energy_assembly
#print axioms integral_affine
#print axioms p1_load_assembly
#print axioms integral_affine_square_div
#print axioms PoissonCertificate.error_energy_exact
#print axioms EnergyCertificate.all_weak_solutions
end SciCert.Scientific.IntervalFEM
