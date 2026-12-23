import IntervalAssembly
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General
open scoped BigOperators

/- Exact 1D Poisson profile: positive piecewise-constant diffusion, arbitrary
   piecewise-constant load, homogeneous Dirichlet endpoints. Witnesses are
   rational nodal values of the exact solution and its CONTINUOUS flux a*u'.
   The checker verifies every local equation and both global boundaries. -/
structure PoissonCertificate {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (solution flux : Vector Rat (n+1)) : Type where
  left : solution.get ⟨0,Nat.zero_lt_succ n⟩=0
  right : solution.get ⟨n,Nat.lt_succ_self n⟩=0
  equilibrium : ∀ c,flux.get c.succ=flux.get c.castSucc-load.get c*mesh.length c
  compatibility : ∀ c,solution.get c.succ=solution.get c.castSucc+
    (flux.get c.castSucc*mesh.length c-load.get c*(mesh.length c)^2/2)/material.coefficient.get c

def certifyPoisson {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (solution flux : Vector Rat (n+1)) : Option (PoissonCertificate material load solution flux) :=
  if left : solution.get ⟨0,Nat.zero_lt_succ n⟩=0 then
    if right : solution.get ⟨n,Nat.lt_succ_self n⟩=0 then
      if equilibrium : ∀ c,flux.get c.succ=flux.get c.castSucc-load.get c*mesh.length c then
        if compatibility : ∀ c,solution.get c.succ=solution.get c.castSucc+
            (flux.get c.castSucc*mesh.length c-load.get c*(mesh.length c)^2/2)/material.coefficient.get c then
          some ⟨left,right,equilibrium,compatibility⟩
        else none
      else none
    else none
  else none

def leftNode {n} (mesh : IntervalMesh n) (c : Fin n) : ℝ := (mesh.vertices.get c.castSucc : ℝ)
def rightNode {n} (mesh : IntervalMesh n) (c : Fin n) : ℝ := (mesh.vertices.get c.succ : ℝ)

noncomputable def cellSolution {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (solution flux : Vector Rat (n+1)) (c : Fin n) (x : ℝ) : ℝ :=
  (solution.get c.castSucc : ℝ)+
    ((flux.get c.castSucc : ℝ)*(x-leftNode mesh c)-(load.get c : ℝ)*(x-leftNode mesh c)^2/2)/(material.coefficient.get c : ℝ)

noncomputable def cellFlux {n} (mesh : IntervalMesh n) (load : Vector Rat n) (flux : Vector Rat (n+1)) (c : Fin n) (x : ℝ) : ℝ :=
  (flux.get c.castSucc : ℝ)-(load.get c : ℝ)*(x-leftNode mesh c)

theorem cellSolution_derivative {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (solution flux : Vector Rat (n+1)) (c : Fin n) (x : ℝ) :
    HasDerivAt (cellSolution material load solution flux c)
      (cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)) x := by
  have h := (hasDerivAt_id x).sub_const (leftNode mesh c)
  have derivative := (((h.const_mul (flux.get c.castSucc : ℝ)).sub
    (((h.pow 2).const_mul (load.get c : ℝ)).div_const 2)).div_const (material.coefficient.get c : ℝ)).const_add (solution.get c.castSucc : ℝ)
  convert derivative using 1 <;> dsimp [cellSolution,cellFlux] <;> ring

theorem cellFlux_derivative {n} (mesh : IntervalMesh n) (load : Vector Rat n) (flux : Vector Rat (n+1)) (c : Fin n) (x : ℝ) :
    HasDerivAt (cellFlux mesh load flux c) (-(load.get c : ℝ)) x := by
  convert (((hasDerivAt_id x).sub_const (leftNode mesh c)).const_mul (load.get c : ℝ)).const_sub (flux.get c.castSucc : ℝ) using 1 <;> simp [cellFlux]

theorem cellSolution_left {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (solution flux : Vector Rat (n+1)) (c : Fin n) :
    cellSolution material load solution flux c (leftNode mesh c)=(solution.get c.castSucc : ℝ) := by
  simp [cellSolution]

theorem PoissonCertificate.solution_right {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) (c : Fin n) :
    cellSolution material load solution flux c (rightNode mesh c)=(solution.get c.succ : ℝ) := by
  have h := congrArg (fun q : Rat => (q : ℝ)) (certificate.compatibility c)
  simpa only [cellSolution,rightNode,leftNode,IntervalMesh.length,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] using h.symm

theorem PoissonCertificate.flux_right {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) (c : Fin n) :
    cellFlux mesh load flux c (rightNode mesh c)=(flux.get c.succ : ℝ) := by
  have h := congrArg (fun q : Rat => (q : ℝ)) (certificate.equilibrium c)
  simpa only [cellFlux,rightNode,leftNode,IntervalMesh.length,Rat.cast_sub,Rat.cast_mul] using h.symm

/- Finite telescoping, for ACTUAL nodal values; used to cancel internal flux
   boundary terms. No per-cell boundary term can be dropped independently. -/
theorem sum_cell_differences (n : Nat) (values : Fin (n+1) → ℝ) :
    ∑ c : Fin n,(values c.succ-values c.castSucc)=values ⟨n,Nat.lt_succ_self n⟩-values ⟨0,Nat.zero_lt_succ n⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have tail := ih (fun i => values i.succ)
    convert congrArg (fun r => (values ⟨1,by omega⟩-values ⟨0,by omega⟩)+r) tail using 1 <;> simp [Fin.succ_castSucc,Fin.castSucc_succ] <;> ring

#print axioms cellSolution_derivative
#print axioms cellFlux_derivative
#print axioms cellSolution_left
#print axioms PoissonCertificate.solution_right
#print axioms PoissonCertificate.flux_right
#print axioms sum_cell_differences
end SciCert.Scientific.IntervalFEM
