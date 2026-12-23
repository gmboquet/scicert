import PoissonWitness

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General MeasureTheory
open scoped BigOperators

/- A concrete continuum test/solution class: continuous matched fields with C1
   cell extensions and homogeneous endpoints. This includes the submitted P1
   approximation and certified P2 exact solution. No completed Sobolev-space
   embedding or arbitrary weak regularity is claimed by this first profile. -/
structure DirichletField {n} (mesh : IntervalMesh n) where
  nodes : Fin (n+1) → ℝ
  value : Fin n → ℝ → ℝ
  gradient : Fin n → ℝ → ℝ
  derivative : ∀ c x,HasDerivAt (value c) (gradient c x) x
  continuous_gradient : ∀ c,Continuous (gradient c)
  left_value : ∀ c,value c (leftNode mesh c)=nodes c.castSucc
  right_value : ∀ c,value c (rightNode mesh c)=nodes c.succ
  left_boundary : nodes ⟨0,Nat.zero_lt_succ n⟩=0
  right_boundary : nodes ⟨n,Nat.lt_succ_self n⟩=0

noncomputable def DirichletField.sub {n} {mesh : IntervalMesh n} (u v : DirichletField mesh) : DirichletField mesh where
  nodes := fun i => u.nodes i-v.nodes i
  value := fun c x => u.value c x-v.value c x
  gradient := fun c x => u.gradient c x-v.gradient c x
  derivative := fun c x => (u.derivative c x).sub (v.derivative c x)
  continuous_gradient := fun c => (u.continuous_gradient c).sub (v.continuous_gradient c)
  left_value := by intro c;rw [u.left_value,v.left_value]
  right_value := by intro c;rw [u.right_value,v.right_value]
  left_boundary := by rw [u.left_boundary,v.left_boundary,sub_self]
  right_boundary := by rw [u.right_boundary,v.right_boundary,sub_self]

noncomputable def energyPair {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) : ℝ :=
  ∑ c,∫ x in leftNode mesh c..rightNode mesh c,(material.coefficient.get c : ℝ)*u.gradient c x*v.gradient c x

noncomputable def loadPair {n} {mesh : IntervalMesh n} (load : Vector Rat n) (v : DirichletField mesh) : ℝ :=
  ∑ c,∫ x in leftNode mesh c..rightNode mesh c,(load.get c : ℝ)*v.value c x

def WeakSolution {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (load : Vector Rat n) (u : DirichletField mesh) : Prop :=
  ∀ v : DirichletField mesh,energyPair material u v=loadPair load v

noncomputable def PoissonCertificate.field {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) : DirichletField mesh where
  nodes := fun i => (solution.get i : ℝ)
  value := cellSolution material load solution flux
  gradient := fun c x => cellFlux mesh load flux c x/(material.coefficient.get c : ℝ)
  derivative := cellSolution_derivative material load solution flux
  continuous_gradient := by intro c;dsimp [cellFlux];fun_prop
  left_value := cellSolution_left material load solution flux
  right_value := certificate.solution_right
  left_boundary := by rw [certificate.left,Rat.cast_zero]
  right_boundary := by rw [certificate.right,Rat.cast_zero]

theorem PoissonCertificate.cell_weak {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) (v : DirichletField mesh) (c : Fin n) :
    (∫ x in leftNode mesh c..rightNode mesh c,(material.coefficient.get c : ℝ)*certificate.field.gradient c x*v.gradient c x) =
    (flux.get c.succ : ℝ)*v.nodes c.succ-(flux.get c.castSucc : ℝ)*v.nodes c.castSucc+
      ∫ x in leftNode mesh c..rightNode mesh c,(load.get c : ℝ)*v.value c x := by
  have fluxContinuous : Continuous (cellFlux mesh load flux c) := by
    change Continuous (fun x : ℝ => (flux.get c.castSucc : ℝ)-(load.get c : ℝ)*(x-leftNode mesh c))
    fun_prop
  have valueContinuous : Continuous (v.value c) := continuous_iff_continuousAt.mpr (fun x => (v.derivative c x).continuousAt)
  have integrated := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := leftNode mesh c) (b := rightNode mesh c)
    fluxContinuous.continuousOn valueContinuous.continuousOn
    (fun x _ => cellFlux_derivative mesh load flux c x) (fun x _ => v.derivative c x)
    (intervalIntegrable_const) ((v.continuous_gradient c).intervalIntegrable _ _)
  have positive : (material.coefficient.get c : ℝ)≠0 := by exact_mod_cast ne_of_gt (material.positive c)
  have same : (fun x => (material.coefficient.get c : ℝ)*certificate.field.gradient c x*v.gradient c x) =
      (fun x => cellFlux mesh load flux c x*v.gradient c x) := by
    funext x;dsimp [field];field_simp [positive]
  rw [same,integrated,certificate.flux_right,v.right_value,v.left_value]
  simp only [cellFlux,sub_self,mul_zero,sub_zero,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add]

theorem PoissonCertificate.weak_solution {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load solution flux} (certificate : PoissonCertificate material load solution flux) : WeakSolution material load certificate.field := by
  intro v
  unfold energyPair loadPair
  simp_rw [certificate.cell_weak]
  rw [Finset.sum_add_distrib]
  have boundary := sum_cell_differences n (fun i => (flux.get i : ℝ)*v.nodes i)
  rw [boundary,v.right_boundary,v.left_boundary,mul_zero,mul_zero,sub_self,zero_add]

theorem energyPair_symmetric {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) :
    energyPair material u v=energyPair material v u := by
  apply Finset.sum_congr rfl;intro c _;congr 1;funext x;ring

theorem energyPair_sub_left {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v w : DirichletField mesh) :
    energyPair material (u.sub v) w=energyPair material u w-energyPair material v w := by
  unfold energyPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have first : Continuous (fun x => (material.coefficient.get c : ℝ)*u.gradient c x*w.gradient c x) :=
    (continuous_const.mul (u.continuous_gradient c)).mul (w.continuous_gradient c)
  have second : Continuous (fun x => (material.coefficient.get c : ℝ)*v.gradient c x*w.gradient c x) :=
    (continuous_const.mul (v.continuous_gradient c)).mul (w.continuous_gradient c)
  rw [← intervalIntegral.integral_sub (first.intervalIntegrable _ _) (second.intervalIntegrable _ _)]
  congr 1;funext x;dsimp [DirichletField.sub];ring

theorem energyPair_sub_right {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v w : DirichletField mesh) :
    energyPair material u (v.sub w)=energyPair material u v-energyPair material u w := by
  rw [energyPair_symmetric,energyPair_sub_left,energyPair_symmetric material v u,energyPair_symmetric material w u]

theorem energy_nonnegative {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : DirichletField mesh) :
    0 ≤ energyPair material u u := by
  apply Finset.sum_nonneg
  intro c _
  apply intervalIntegral.integral_nonneg_of_forall
  · change (mesh.vertices.get c.castSucc : ℝ) ≤ (mesh.vertices.get c.succ : ℝ)
    exact_mod_cast (mesh.oriented c).le
  · intro x
    have positive : (0 : ℝ)<material.coefficient.get c := by exact_mod_cast material.positive c
    nlinarith [sq_nonneg (u.gradient c x)]

/- All weak solutions in this continuum class have the SAME error energy against
   every conforming candidate. We need no assertion that an algebraic residual
   alone is a continuum residual, nor a hidden choice of a preferred solution. -/
theorem weak_solution_error_energy {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (load : Vector Rat n)
    (u exact candidate : DirichletField mesh) (first : WeakSolution material load u) (second : WeakSolution material load exact) :
    energyPair material (u.sub candidate) (u.sub candidate)=energyPair material (exact.sub candidate) (exact.sub candidate) := by
  simp only [energyPair_sub_left,energyPair_sub_right]
  have self : energyPair material u u=energyPair material exact exact := by
    calc
      energyPair material u u = loadPair load u := first u
      _ = energyPair material exact u := (second u).symm
      _ = energyPair material u exact := energyPair_symmetric material exact u
      _ = loadPair load exact := first exact
      _ = energyPair material exact exact := (second exact).symm
  rw [self,first candidate,second candidate]
  rw [energyPair_symmetric material candidate u,energyPair_symmetric material candidate exact,first candidate,second candidate]

#print axioms PoissonCertificate.field
#print axioms PoissonCertificate.cell_weak
#print axioms PoissonCertificate.weak_solution
#print axioms energyPair_symmetric
#print axioms energyPair_sub_left
#print axioms energyPair_sub_right
#print axioms energy_nonnegative
#print axioms weak_solution_error_energy
end SciCert.Scientific.IntervalFEM
