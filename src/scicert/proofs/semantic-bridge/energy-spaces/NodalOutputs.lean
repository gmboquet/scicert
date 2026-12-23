import EnergyVariational
import GeneralNumerical

namespace SciCert.Scientific.IntervalEnergy
open SciCert.Scientific.General SciCert.Scientific.IntervalFEM MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

def nodalOutput {n} {mesh : IntervalMesh n} (weights : Vector Rat (n+1)) (u : DirichletField mesh) : ℝ :=
  ∑ i,(weights.get i : ℝ)*u.nodes i

def rationalOutput {n} (weights values : Vector Rat (n+1)) : Rat := ∑ i,weights.get i*values.get i

theorem nodalOutput_p1 {n} {mesh : IntervalMesh n} (weights : Vector Rat (n+1)) (v : HomogeneousNodalField mesh) :
    nodalOutput weights (p1Field v)=(rationalOutput weights v.values : ℝ) := by
  simp [nodalOutput,rationalOutput,p1Field,Rat.cast_sum,Rat.cast_mul]

theorem incidence_real {n} (c : Fin n) (values : Fin (n+1) → ℝ) :
    ∑ i,(incidence c i : ℝ)*values i=values c.succ-values c.castSucc := by
  have cast (i : Fin (n+1)) : (incidence c i : ℝ)=(if i=c.succ then (1 : ℝ) else 0)-(if i=c.castSucc then 1 else 0) := by
    unfold incidence;split_ifs <;> norm_num
  simp_rw [cast,sub_mul]
  simp [Finset.sum_sub_distrib]

/- A P1 dual field represents a nodal functional on ALL continuum test fields,
   not just on the finite P1 trial. FTC is the essential continuum bridge. -/
theorem representer_assembly {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (dual : HomogeneousNodalField mesh) (v : DirichletField mesh) :
    energyPair material (p1Field dual) v=
      ∑ i,(action (stiffness material) dual.values i : ℝ)*v.nodes i := by
  have cellIdentity (c : Fin n) :
      (∫ x in leftNode mesh c..rightNode mesh c,
        (material.coefficient.get c : ℝ)*(p1Field dual).gradient c x*v.gradient c x)=
      (elementStiffness material c*nodalDifference dual.values c : Rat)*(v.nodes c.succ-v.nodes c.castSucc) := by
    change (∫ x in leftNode mesh c..rightNode mesh c,
      ((material.coefficient.get c : ℝ)*(cellSlope mesh dual.values c : ℝ))*v.gradient c x)=_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => v.derivative c x)
        ((v.continuous_gradient c).intervalIntegrable _ _),v.right_value,v.left_value]
    simp only [elementStiffness,cellSlope,Rat.cast_mul,Rat.cast_div]
    ring
  unfold energyPair
  simp_rw [cellIdentity,stiffness_action,Rat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← incidence_real c v.nodes,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Rat.cast_mul];ring

structure DualCertificate {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (weights : Vector Rat (n+1)) (dual : HomogeneousNodalField mesh) (radius : Rat) : Type where
  interior : ∀ i : Fin (n+1),0 < i.val → i.val < n → action (stiffness material) dual.values i=weights.get i
  nonnegative : 0≤radius
  checked : weakForm material dual.values dual.values≤radius^2

def certifyDual {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (weights : Vector Rat (n+1)) (dual : HomogeneousNodalField mesh) (radius : Rat) :
    Option (DualCertificate material weights dual radius) :=
  if interior : ∀ i : Fin (n+1),0 < i.val → i.val < n → action (stiffness material) dual.values i=weights.get i then
    if nonnegative : 0≤radius then
      if checked : weakForm material dual.values dual.values≤radius^2 then some ⟨interior,nonnegative,checked⟩ else none
    else none
  else none

theorem DualCertificate.represents {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {weights dual radius} (certificate : DualCertificate material weights dual radius) (v : DirichletField mesh) :
    energyPair material (p1Field dual) v=nodalOutput weights v := by
  rw [representer_assembly]
  apply Finset.sum_congr rfl
  intro i _
  by_cases left : i.val=0
  · have same : i=⟨0,Nat.zero_lt_succ n⟩ := Fin.ext left
    rw [same,v.left_boundary,mul_zero,mul_zero]
  · by_cases right : i.val=n
    · have same : i=⟨n,Nat.lt_succ_self n⟩ := Fin.ext right
      rw [same,v.right_boundary,mul_zero,mul_zero]
    · rw [certificate.interior i (by omega) (by omega)]

def DualCertificate.functional {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {weights dual radius} (_ : DualCertificate material weights dual radius) : Space material →L[ℝ] ℝ :=
  innerSL ℝ (embed material (p1Field dual))

theorem DualCertificate.functional_source {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {weights dual radius} (certificate : DualCertificate material weights dual radius) (v : DirichletField mesh) :
    certificate.functional (embed material v)=nodalOutput weights v := by
  change ⟪embed material (p1Field dual),embed material v⟫_ℝ = _
  rw [inner_embed,certificate.represents]

theorem DualCertificate.norm_bound {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {weights dual radius} (certificate : DualCertificate material weights dual radius) :
    ‖certificate.functional‖≤(radius : ℝ) := by
  rw [functional,innerSL_apply_norm,norm_embed,p1_energy_assembly]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by exact_mod_cast certificate.nonnegative,by exact_mod_cast certificate.checked⟩

theorem DualCertificate.output_sound {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load flux candidate primalRadius weights dual dualRadius}
    (primal : FluxEnergyCertificate material load flux candidate primalRadius)
    (dualCertificate : DualCertificate material weights dual dualRadius)
    (reported evaluation : ℝ) (evaluated : |(rationalOutput weights candidate.values : ℝ)-reported|≤evaluation)
    (u : DirichletField mesh) (weak : WeakSolution material load u) :
    |nodalOutput weights u-reported|≤(dualRadius : ℝ)*(primalRadius : ℝ)+evaluation := by
  have first := SciCert.Scientific.Numerical.output_error dualCertificate.functional
    (embed material u) (embed material (p1Field candidate)) reported (primalRadius : ℝ) evaluation
    (FluxEnergyCertificate.state_sound primal u weak)
    (by rw [dualCertificate.functional_source,nodalOutput_p1];exact evaluated)
  rw [dualCertificate.functional_source] at first
  exact first.trans (add_le_add_right (mul_le_mul_of_nonneg_right dualCertificate.norm_bound
    (by exact_mod_cast primal.nonnegative)) evaluation)

#print axioms nodalOutput_p1
#print axioms incidence_real
#print axioms representer_assembly
#print axioms DualCertificate.represents
#print axioms DualCertificate.functional_source
#print axioms DualCertificate.norm_bound
#print axioms DualCertificate.output_sound
end
end SciCert.Scientific.IntervalEnergy
