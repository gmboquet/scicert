import PoissonEnergy

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General MeasureTheory
open scoped BigOperators

/- Raw physical flux q=a*u'. Only equilibrium is required here; there is no
   compatibility with a supplied exact solution or prescribed flux at the
   Dirichlet boundary. The inverse diffusion weight is explicit below. -/
structure Equilibrium {n} (mesh : IntervalMesh n) (load : Vector Rat n) (flux : Vector Rat (n+1)) : Type where
  equation : ∀ c,flux.get c.succ=flux.get c.castSucc-load.get c*mesh.length c

def certifyEquilibrium {n} (mesh : IntervalMesh n) (load : Vector Rat n) (flux : Vector Rat (n+1)) :
    Option (Equilibrium mesh load flux) :=
  if checked : ∀ c,flux.get c.succ=flux.get c.castSucc-load.get c*mesh.length c then some ⟨checked⟩ else none

noncomputable def fluxPair {n} {mesh : IntervalMesh n} (load : Vector Rat n) (flux : Vector Rat (n+1))
    (v : DirichletField mesh) : ℝ :=
  ∑ c,∫ x in leftNode mesh c..rightNode mesh c,cellFlux mesh load flux c x*v.gradient c x

theorem flux_continuous {n} {mesh : IntervalMesh n} (load : Vector Rat n) (flux : Vector Rat (n+1)) (c : Fin n) :
    Continuous (cellFlux mesh load flux c) := by
  change Continuous (fun x : ℝ => (flux.get c.castSucc : ℝ)-(load.get c : ℝ)*(x-leftNode mesh c))
  fun_prop

theorem Equilibrium.weak {n} {mesh : IntervalMesh n} {load flux} (certificate : Equilibrium mesh load flux)
    (v : DirichletField mesh) : fluxPair load flux v=loadPair load v := by
  have localIdentity (c : Fin n) :
      (∫ x in leftNode mesh c..rightNode mesh c,cellFlux mesh load flux c x*v.gradient c x)=
      (flux.get c.succ : ℝ)*v.nodes c.succ-(flux.get c.castSucc : ℝ)*v.nodes c.castSucc+
      ∫ x in leftNode mesh c..rightNode mesh c,(load.get c : ℝ)*v.value c x := by
    have valueContinuous : Continuous (v.value c) := continuous_iff_continuousAt.mpr (fun x => (v.derivative c x).continuousAt)
    have integrated := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := leftNode mesh c) (b := rightNode mesh c)
      (flux_continuous load flux c).continuousOn valueContinuous.continuousOn
      (fun x _ => cellFlux_derivative mesh load flux c x) (fun x _ => v.derivative c x)
      intervalIntegrable_const ((v.continuous_gradient c).intervalIntegrable _ _)
    have right : cellFlux mesh load flux c (rightNode mesh c)=(flux.get c.succ : ℝ) := by
      have h := congrArg (fun q : Rat => (q : ℝ)) (certificate.equation c)
      simpa only [cellFlux,rightNode,leftNode,IntervalMesh.length,Rat.cast_sub,Rat.cast_mul] using h.symm
    rw [integrated,right,v.right_value,v.left_value]
    simp only [cellFlux,sub_self,mul_zero,sub_zero,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add]
  unfold fluxPair loadPair
  simp_rw [localIdentity]
  rw [Finset.sum_add_distrib,sum_cell_differences n (fun i => (flux.get i : ℝ)*v.nodes i),
    v.right_boundary,v.left_boundary,mul_zero,mul_zero,sub_self,zero_add]

noncomputable def mismatch {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (v : DirichletField mesh) : ℝ :=
  ∑ c,∫ x in leftNode mesh c..rightNode mesh c,
    (cellFlux mesh load flux c x-(material.coefficient.get c : ℝ)*v.gradient c x)^2/(material.coefficient.get c : ℝ)

noncomputable def fluxSquare {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) : ℝ :=
  ∑ c,∫ x in leftNode mesh c..rightNode mesh c,(cellFlux mesh load flux c x)^2/(material.coefficient.get c : ℝ)

theorem mismatch_nonnegative {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (v : DirichletField mesh) : 0 ≤ mismatch material load flux v := by
  apply Finset.sum_nonneg
  intro c _
  apply intervalIntegral.integral_nonneg_of_forall
  · change (mesh.vertices.get c.castSucc : ℝ) ≤ (mesh.vertices.get c.succ : ℝ)
    exact_mod_cast (mesh.oriented c).le
  · intro x
    exact div_nonneg (sq_nonneg _) (by exact_mod_cast (material.positive c).le)

theorem mismatch_expansion {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (v : DirichletField mesh) :
    mismatch material load flux v=fluxSquare material load flux-2*fluxPair load flux v+energyPair material v v := by
  unfold mismatch fluxSquare fluxPair energyPair
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have q := flux_continuous (mesh := mesh) load flux c
  have g := v.continuous_gradient c
  have c1 : IntervalIntegrable (fun x => (cellFlux mesh load flux c x)^2/(material.coefficient.get c : ℝ)) volume (leftNode mesh c) (rightNode mesh c) := (q.pow 2 |>.div_const (material.coefficient.get c : ℝ)).intervalIntegrable (leftNode mesh c) (rightNode mesh c)
  have c2 : IntervalIntegrable (fun x => cellFlux mesh load flux c x*v.gradient c x) volume (leftNode mesh c) (rightNode mesh c) := (q.mul g).intervalIntegrable (leftNode mesh c) (rightNode mesh c)
  have c3 : IntervalIntegrable (fun x => (material.coefficient.get c : ℝ)*v.gradient c x*v.gradient c x) volume (leftNode mesh c) (rightNode mesh c) := ((continuous_const.mul g).mul g).intervalIntegrable (leftNode mesh c) (rightNode mesh c)
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub c1 (c2.const_mul 2),
    ← intervalIntegral.integral_add (c1.sub (c2.const_mul 2)) c3]
  congr 1;funext x
  have positive : (material.coefficient.get c : ℝ)≠0 := by exact_mod_cast ne_of_gt (material.positive c)
  field_simp [positive];ring

theorem Equilibrium.hypercircle {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} {load flux}
    (certificate : Equilibrium mesh load flux) (u candidate : DirichletField mesh) (weak : WeakSolution material load u) :
    mismatch material load flux candidate=
      energyPair material (u.sub candidate) (u.sub candidate)+mismatch material load flux u := by
  rw [mismatch_expansion,mismatch_expansion,energyPair_sub_left,energyPair_sub_right,energyPair_sub_right]
  rw [certificate.weak,certificate.weak,weak u,weak candidate,energyPair_symmetric material candidate u,weak candidate]
  ring

theorem Equilibrium.reliable {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} {load flux}
    (certificate : Equilibrium mesh load flux) (u candidate : DirichletField mesh) (weak : WeakSolution material load u) :
    energyPair material (u.sub candidate) (u.sub candidate) ≤ mismatch material load flux candidate := by
  rw [certificate.hypercircle u candidate weak]
  exact le_add_of_nonneg_right (mismatch_nonnegative material load flux u)

theorem mismatch_p1 {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (candidate : HomogeneousNodalField mesh) :
    mismatch material load flux (p1Field candidate)=(squaredError material load flux candidate.values : ℝ) := by
  unfold mismatch squaredError
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (∫ x in leftNode mesh c..rightNode mesh c,
    ((flux.get c.castSucc : ℝ)-(load.get c : ℝ)*(x-leftNode mesh c)-
      (material.coefficient.get c : ℝ)*(cellSlope mesh candidate.values c : ℝ))^2/(material.coefficient.get c : ℝ))=_
  have same : (fun x : ℝ => ((flux.get c.castSucc : ℝ)-(load.get c : ℝ)*(x-leftNode mesh c)-
      (material.coefficient.get c : ℝ)*(cellSlope mesh candidate.values c : ℝ))^2/(material.coefficient.get c : ℝ))=
      (fun x => ((flux.get c.castSucc : ℝ)-(material.coefficient.get c : ℝ)*(cellSlope mesh candidate.values c : ℝ)-
        (load.get c : ℝ)*(x-leftNode mesh c))^2/(material.coefficient.get c : ℝ)) := by funext x;ring
  rw [same,integral_affine_square_div,← cell_length_cast]
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]

structure FluxEnergyCertificate {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (candidate : HomogeneousNodalField mesh) (radius : Rat) : Type where
  equilibrium : Equilibrium mesh load flux
  nonnegative : 0 ≤ radius
  checked : squaredError material load flux candidate.values ≤ radius^2

def certifyFluxEnergy {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (flux : Vector Rat (n+1)) (candidate : HomogeneousNodalField mesh) (radius : Rat) :
    Option (FluxEnergyCertificate material load flux candidate radius) := do
  let equilibrium ← certifyEquilibrium mesh load flux
  if nonnegative : 0≤radius then
    if checked : squaredError material load flux candidate.values≤radius^2 then some ⟨equilibrium,nonnegative,checked⟩ else none
  else none

theorem FluxEnergyCertificate.sound {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load flux candidate radius} (certificate : FluxEnergyCertificate material load flux candidate radius)
    (u : DirichletField mesh) (weak : WeakSolution material load u) :
    Real.sqrt (energyPair material (u.sub (p1Field candidate)) (u.sub (p1Field candidate))) ≤ (radius : ℝ) := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · exact_mod_cast certificate.nonnegative
  · have h := certificate.equilibrium.reliable u (p1Field candidate) weak
    rw [mismatch_p1] at h
    exact h.trans (by exact_mod_cast certificate.checked)

#print axioms Equilibrium.weak
#print axioms mismatch_nonnegative
#print axioms mismatch_expansion
#print axioms Equilibrium.hypercircle
#print axioms Equilibrium.reliable
#print axioms mismatch_p1
#print axioms FluxEnergyCertificate.sound
end SciCert.Scientific.IntervalFEM
