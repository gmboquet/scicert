import IntervalFlux
import EnergyCompletion
import Mathlib.Algebra.Module.TransferInstance

namespace SciCert.Scientific.IntervalEnergy
open SciCert.Scientific.General SciCert.Scientific.IntervalFEM MeasureTheory
open scoped BigOperators InnerProductSpace
noncomputable section

abbrev FieldData (n : Nat) := (Fin (n+1) → ℝ) × (Fin n → ℝ → ℝ) × (Fin n → ℝ → ℝ)

def Admissible {n} (mesh : IntervalMesh n) (d : FieldData n) : Prop :=
  (∀ c x,HasDerivAt (d.2.1 c) (d.2.2 c x) x) ∧
  (∀ c,Continuous (d.2.2 c)) ∧
  (∀ c,d.2.1 c (leftNode mesh c)=d.1 c.castSucc) ∧
  (∀ c,d.2.1 c (rightNode mesh c)=d.1 c.succ) ∧
  d.1 ⟨0,Nat.zero_lt_succ n⟩=0 ∧ d.1 ⟨n,Nat.lt_succ_self n⟩=0

def fieldSubmodule {n} (mesh : IntervalMesh n) : Submodule ℝ (FieldData n) where
  carrier := {d | Admissible mesh d}
  zero_mem' := ⟨fun _ _ => hasDerivAt_const _ _,fun _ => continuous_const,fun _ => rfl,fun _ => rfl,rfl,rfl⟩
  add_mem' := by
    rintro u v ⟨ud,uc,ul,ur,ub,ue⟩ ⟨vd,vc,vl,vr,vb,ve⟩
    refine ⟨fun c x => (ud c x).add (vd c x),fun c => (uc c).add (vc c),?_,?_,?_,?_⟩
    · intro c;change u.2.1 c _+v.2.1 c _=u.1 _+v.1 _;rw [ul,vl]
    · intro c;change u.2.1 c _+v.2.1 c _=u.1 _+v.1 _;rw [ur,vr]
    · change u.1 _+v.1 _=0;rw [ub,vb,add_zero]
    · change u.1 _+v.1 _=0;rw [ue,ve,add_zero]
  smul_mem' := by
    rintro r u ⟨ud,uc,ul,ur,ub,ue⟩
    refine ⟨fun c x => (ud c x).const_mul r,fun c => continuous_const.mul (uc c),?_,?_,?_,?_⟩
    · intro c;change r*u.2.1 c _=r*u.1 _;rw [ul]
    · intro c;change r*u.2.1 c _=r*u.1 _;rw [ur]
    · change r*u.1 _=0;rw [ub,mul_zero]
    · change r*u.1 _=0;rw [ue,mul_zero]

/- A material-indexed structure prevents a second material's energy norm
   from being inferred on the same underlying raw representation. -/
structure Raw {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) where
  data : ↥(fieldSubmodule mesh)

theorem Raw.ext {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {u v : Raw material} (same : u.data=v.data) : u=v := by
  cases u;cases v;cases same;rfl

def rawEquiv {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) : Raw material ≃ ↥(fieldSubmodule mesh) :=
  ⟨Raw.data,Raw.mk,fun _ => rfl,fun _ => rfl⟩

instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : AddCommGroup (Raw material) :=
  (rawEquiv material).addCommGroup
instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : Module ℝ (Raw material) :=
  (rawEquiv material).module ℝ

def Raw.val {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} (u : Raw material) : FieldData n := u.data.val
theorem Raw.property {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} (u : Raw material) : Admissible mesh u.val := u.data.property

def raw {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : DirichletField mesh) : Raw material :=
  ⟨⟨(u.nodes,u.value,u.gradient),u.derivative,u.continuous_gradient,u.left_value,u.right_value,u.left_boundary,u.right_boundary⟩⟩

def field {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} (u : Raw material) : DirichletField mesh where
  nodes := u.val.1
  value := u.val.2.1
  gradient := u.val.2.2
  derivative := u.property.1
  continuous_gradient := u.property.2.1
  left_value := u.property.2.2.1
  right_value := u.property.2.2.2.1
  left_boundary := u.property.2.2.2.2.1
  right_boundary := u.property.2.2.2.2.2

def energyCore {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) : PreInnerProductSpace.Core ℝ (Raw material) where
  inner u v := energyPair material (field u) (field v)
  conj_inner_symm u v := energyPair_symmetric material (field v) (field u)
  re_inner_nonneg u := energy_nonnegative material (field u)
  add_left u v w := by
    unfold energyPair
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    have first : Continuous (fun x => (material.coefficient.get c : ℝ)*(field u).gradient c x*(field w).gradient c x) := ((continuous_const.mul ((field u).continuous_gradient c)).mul ((field w).continuous_gradient c))
    have second : Continuous (fun x => (material.coefficient.get c : ℝ)*(field v).gradient c x*(field w).gradient c x) := ((continuous_const.mul ((field v).continuous_gradient c)).mul ((field w).continuous_gradient c))
    rw [← intervalIntegral.integral_add (first.intervalIntegrable _ _) (second.intervalIntegrable _ _)]
    congr 1;funext x
    change (material.coefficient.get c : ℝ)*(u.val.2.2 c x+v.val.2.2 c x)*w.val.2.2 c x=
      (material.coefficient.get c : ℝ)*u.val.2.2 c x*w.val.2.2 c x+(material.coefficient.get c : ℝ)*v.val.2.2 c x*w.val.2.2 c x
    ring
  smul_left u v r := by
    change energyPair material (field (r • u)) (field v)=r*energyPair material (field u) (field v)
    unfold energyPair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [← intervalIntegral.integral_const_mul]
    congr 1;funext x
    change (material.coefficient.get c : ℝ)*(r*u.val.2.2 c x)*v.val.2.2 c x=r*((material.coefficient.get c : ℝ)*u.val.2.2 c x*v.val.2.2 c x)
    ring

instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : PreInnerProductSpace.Core ℝ (Raw material) := energyCore material
instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : SeminormedAddCommGroup (Raw material) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : NormedSpace ℝ (Raw material) :=
  InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ)
instance {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh} : InnerProductSpace ℝ (Raw material) where
  __ := energyCore material
  norm_sq_eq_re_inner u := Real.sq_sqrt (energy_nonnegative material (field u))

abbrev Space {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) := UniformSpace.Completion (Raw material)

def embed {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : DirichletField mesh) : Space material :=
  (raw material u : Space material)

theorem raw_sub {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) :
    raw material (u.sub v)=raw material u-raw material v := by apply Raw.ext;apply Subtype.ext;rfl

theorem embed_sub {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) :
    embed material (u.sub v)=embed material u-embed material v := by
  change ((raw material (u.sub v) : Raw material) : Space material)=_
  rw [raw_sub,UniformSpace.Completion.coe_sub];rfl

theorem inner_embed {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) :
    ⟪embed material u,embed material v⟫_ℝ = energyPair material u v :=
  by rw [embed,embed,UniformSpace.Completion.inner_coe];rfl

theorem norm_embed {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : DirichletField mesh) :
    ‖embed material u‖=Real.sqrt (energyPair material u u) := by rw [embed,UniformSpace.Completion.norm_coe];rfl

theorem norm_error {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u v : DirichletField mesh) :
    ‖embed material u-embed material v‖=Real.sqrt (energyPair material (u.sub v) (u.sub v)) := by
  rw [← embed_sub,norm_embed]

/- Equality on actual cells is enough: arbitrary exterior extensions cannot
   change the represented energy-space state. The converse and identification
   with a conventional Sobolev space are separate obligations. -/
theorem embed_eq_of_gradient_agreement {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (u v : DirichletField mesh)
    (same : ∀ c,∀ x ∈ Set.Icc (leftNode mesh c) (rightNode mesh c),u.gradient c x=v.gradient c x) :
    embed material u=embed material v := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [norm_error]
  have zero : energyPair material (u.sub v) (u.sub v)=0 := by
    apply Finset.sum_eq_zero
    intro c _
    calc
      _ = ∫ _ in leftNode mesh c..rightNode mesh c,(0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have oriented : leftNode mesh c≤rightNode mesh c := by
          change (mesh.vertices.get c.castSucc : ℝ)≤(mesh.vertices.get c.succ : ℝ)
          exact_mod_cast (mesh.oriented c).le
        rw [Set.uIcc_of_le oriented] at hx
        change (material.coefficient.get c : ℝ)*(u.gradient c x-v.gradient c x)*(u.gradient c x-v.gradient c x)=0
        rw [same c x hx,sub_self,mul_zero]
      _ = 0 := by simp
  rw [zero,Real.sqrt_zero]

theorem embed_dense {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) : DenseRange (embed material) := by
  apply UniformSpace.Completion.denseRange_coe.mono
  rintro _ ⟨u,rfl⟩
  refine ⟨field u,?_⟩
  change ((raw material (field u) : Raw material) : Space material)=(u : Space material)
  have same : raw material (field u)=u := by apply Raw.ext;apply Subtype.ext;rfl
  rw [same]

theorem FluxEnergyCertificate.state_sound {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load flux candidate radius} (certificate : FluxEnergyCertificate material load flux candidate radius)
    (u : DirichletField mesh) (weak : WeakSolution material load u) :
    ‖embed material u-embed material (p1Field candidate)‖ ≤ (radius : ℝ) := by
  rw [norm_error];exact certificate.sound u weak

#print axioms fieldSubmodule
#print axioms energyCore
#print axioms embed_sub
#print axioms inner_embed
#print axioms norm_embed
#print axioms norm_error
#print axioms embed_eq_of_gradient_agreement
#print axioms embed_dense
#print axioms FluxEnergyCertificate.state_sound
end
end SciCert.Scientific.IntervalEnergy
