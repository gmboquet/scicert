import ObjectScalars
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace SciCert.Scientific.General
open scoped BigOperators

/- First executable geometry/element component. A mesh with n cells has n+1
   rational vertices. Every interval must be positively oriented; no sorting or
   repair silently changes a submitted mesh. This is not yet a Sobolev/PDE
   embedding, quadrature or global continuum reliability certificate. -/
structure IntervalMesh (n : Nat) where
  vertices : Vector Rat (n+1)
  nonempty : 0 < n
  oriented : ∀ i : Fin n,vertices.get i.castSucc < vertices.get i.succ

def certifyIntervalMesh {n : Nat} (vertices : Vector Rat (n+1)) : Option (IntervalMesh n) :=
  if nonempty : 0 < n then
    if oriented : ∀ i : Fin n,vertices.get i.castSucc < vertices.get i.succ then
      some ⟨vertices,nonempty,oriented⟩
    else none
  else none

def IntervalMesh.length {n} (mesh : IntervalMesh n) (i : Fin n) : Rat :=
  mesh.vertices.get i.succ-mesh.vertices.get i.castSucc

theorem IntervalMesh.length_positive {n} (mesh : IntervalMesh n) (i : Fin n) : 0 < mesh.length i :=
  sub_pos.mpr (mesh.oriented i)

structure DiffusionElements {n : Nat} (mesh : IntervalMesh n) where
  coefficient : Vector Rat n
  positive : ∀ i,0 < coefficient.get i

def certifyDiffusionElements {n} (mesh : IntervalMesh n) (coefficient : Vector Rat n) :
    Option (DiffusionElements mesh) :=
  if positive : ∀ i,0 < coefficient.get i then some ⟨coefficient,positive⟩ else none

structure HomogeneousNodalField {n} (mesh : IntervalMesh n) where
  values : Vector Rat (n+1)
  left : values.get ⟨0,Nat.zero_lt_succ n⟩=0
  right : values.get ⟨n,Nat.lt_succ_self n⟩=0

def certifyHomogeneousField {n} (mesh : IntervalMesh n) (values : Vector Rat (n+1)) : Option (HomogeneousNodalField mesh) :=
  if left : values.get ⟨0,Nat.zero_lt_succ n⟩=0 then
    if right : values.get ⟨n,Nat.lt_succ_self n⟩=0 then some ⟨values,left,right⟩ else none
  else none

def nodalDifference {n} (values : Vector Rat (n+1)) (i : Fin n) : Rat := values.get i.succ-values.get i.castSucc

def elementStiffness {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (i : Fin n) : Rat :=
  material.coefficient.get i/mesh.length i

theorem elementStiffness_positive {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (i : Fin n) :
    0 < elementStiffness material i := div_pos (material.positive i) (mesh.length_positive i)

def elementForm {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (i : Fin n) (u v : Vector Rat (n+1)) : Rat :=
  elementStiffness material i*nodalDifference u i*nodalDifference v i

def discreteEnergy {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : Vector Rat (n+1)) : Rat :=
  ∑ i,elementForm material i u u

theorem element_gradient_identity {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (i : Fin n) (u v : Vector Rat (n+1)) :
    material.coefficient.get i*mesh.length i*(nodalDifference u i/mesh.length i)*(nodalDifference v i/mesh.length i) =
    elementForm material i u v := by
  unfold elementForm elementStiffness
  field_simp [ne_of_gt (mesh.length_positive i)]

/- The local two-node element has a constant nullspace. In particular, positive
   diffusion and cell length do NOT justify claiming its 2x2 matrix is SPD. -/
theorem element_constant_nullspace {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (i : Fin n) (c : Rat) :
    elementForm material i (Vector.replicate (n+1) c) (Vector.replicate (n+1) c)=0 := by
  simp [elementForm,nodalDifference,Vector.get]

theorem discreteEnergy_nonnegative {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (u : Vector Rat (n+1)) :
    0 ≤ discreteEnergy material u := by
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ elementStiffness material i*nodalDifference u i*nodalDifference u i
  nlinarith [elementStiffness_positive material i,sq_nonneg (nodalDifference u i)]

theorem certifyIntervalMesh_source {n vertices mesh} (accepted : @certifyIntervalMesh n vertices = some mesh) :
    mesh.vertices=vertices := by
  unfold certifyIntervalMesh at accepted
  split at accepted
  · split at accepted
    · cases accepted; rfl
    · contradiction
  · contradiction

theorem certifyDiffusionElements_source {n} {mesh : IntervalMesh n} {coefficient material}
    (accepted : certifyDiffusionElements mesh coefficient = some material) : material.coefficient=coefficient := by
  unfold certifyDiffusionElements at accepted
  split at accepted
  · cases accepted; rfl
  · contradiction

theorem certifyHomogeneousField_source {n} {mesh : IntervalMesh n} {values field}
    (accepted : certifyHomogeneousField mesh values = some field) : field.values=values := by
  unfold certifyHomogeneousField at accepted
  split at accepted
  · split at accepted
    · cases accepted; rfl
    · contradiction
  · contradiction

#print axioms certifyIntervalMesh_source
#print axioms certifyDiffusionElements_source
#print axioms certifyHomogeneousField_source
#print axioms certifyIntervalMesh
#print axioms IntervalMesh.length_positive
#print axioms elementStiffness_positive
#print axioms element_gradient_identity
#print axioms element_constant_nullspace
#print axioms discreteEnergy_nonnegative
end SciCert.Scientific.General
