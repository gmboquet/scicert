import IntervalProfile
import Mathlib.Tactic.FinCases

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General

private def vertices : Vector Rat 3 := Vector.ofFn fun i => if i.val=0 then 0 else if i.val=1 then 1/2 else 1
private def geometry : IntervalMesh 2 := ⟨vertices,by decide,by intro i;fin_cases i <;> norm_num [vertices,Vector.get]⟩
private def material : DiffusionElements geometry := ⟨Vector.replicate 2 1,by decide⟩
private def forcing : Vector Rat 2 := Vector.replicate 2 1
private def solution : Vector Rat 3 := Vector.ofFn fun i => if i.val=1 then 1/8 else 0
private def flux : Vector Rat 3 := Vector.ofFn fun i => if i.val=0 then 1/2 else if i.val=1 then 0 else -1/2
private def candidate : HomogeneousNodalField geometry := ⟨solution,by decide,by decide⟩
private def poisson : PoissonCertificate material forcing solution flux := by
  constructor
  · decide
  · decide
  · intro c;fin_cases c <;> norm_num [flux,forcing,geometry,vertices,IntervalMesh.length,Vector.get]
  · intro c;fin_cases c <;> norm_num [solution,flux,forcing,material,geometry,vertices,IntervalMesh.length,Vector.get]

theorem manufactured_galerkin_residual_zero :
    loadVector geometry forcing ⟨1,by decide⟩-action (stiffness material) solution ⟨1,by decide⟩=0 := by
  have neq : (1 : Fin 3)≠2 := by decide
  norm_num [loadVector,action,stiffness,incidence,elementStiffness,IntervalMesh.length,
    forcing,material,geometry,vertices,solution,Fin.sum_univ_succ,neq,Vector.get]

theorem manufactured_continuum_error_positive : squaredError material forcing flux solution=1/48 := by
  norm_num [squaredError,cellSlope,nodalDifference,IntervalMesh.length,forcing,material,geometry,vertices,solution,flux,Fin.sum_univ_succ,Vector.get]

theorem zero_solver_residual_does_not_certify_zero_pde_error : (certifyEnergy poisson candidate 0).isNone=true := by
  unfold certifyEnergy
  simp only [le_refl,dif_pos,pow_succ,pow_zero,mul_zero]
  have bad : ¬ squaredError material forcing flux candidate.values≤0 := by
    change ¬ squaredError material forcing flux solution≤0
    rw [manufactured_continuum_error_positive];norm_num
  rw [dif_neg bad]
  rfl

theorem positive_energy_bound_constructed : ∃ _certificate : EnergyCertificate poisson candidate (1/6),True := by
  refine ⟨⟨by norm_num,?_⟩,trivial⟩
  change squaredError material forcing flux solution≤(1/6 : Rat)^2
  rw [manufactured_continuum_error_positive];norm_num

#print axioms manufactured_galerkin_residual_zero
#print axioms manufactured_continuum_error_positive
#print axioms zero_solver_residual_does_not_certify_zero_pde_error
#print axioms positive_energy_bound_constructed
end SciCert.Scientific.IntervalFEM
