import IntervalElements
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace SciCert.Scientific.IntervalFEM
open SciCert.Scientific.General
open scoped BigOperators

theorem mesh_strictMono {n} (mesh : IntervalMesh n) : StrictMono mesh.vertices.get :=
  Fin.strictMono_iff_lt_succ.mpr mesh.oriented

theorem mesh_real_strictMono {n} (mesh : IntervalMesh n) : StrictMono (fun i => (mesh.vertices.get i : ℝ)) := by
  intro i j less
  change (mesh.vertices.get i : ℝ)<(mesh.vertices.get j : ℝ)
  exact_mod_cast mesh_strictMono mesh less

def incidence {n : Nat} (cell : Fin n) (node : Fin (n+1)) : Rat :=
  (if node=cell.succ then 1 else 0)-(if node=cell.castSucc then 1 else 0)

def stiffness {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) :
    Fin (n+1) → Fin (n+1) → Rat := fun i j => ∑ c,elementStiffness material c*incidence c i*incidence c j

def action {n} (matrix : Fin (n+1) → Fin (n+1) → Rat) (v : Vector Rat (n+1)) (i : Fin (n+1)) : Rat :=
  ∑ j,matrix i j*v.get j

def weakForm {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (u v : Vector Rat (n+1)) : Rat := ∑ c,elementForm material c u v

theorem incidence_action {n} (cell : Fin n) (v : Vector Rat (n+1)) :
    ∑ j,incidence cell j*v.get j = nodalDifference v cell := by
  simp [incidence,sub_mul,Finset.sum_sub_distrib,nodalDifference]

theorem stiffness_action {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (v : Vector Rat (n+1)) (i : Fin (n+1)) :
    action (stiffness material) v i = ∑ c,elementStiffness material c*incidence c i*nodalDifference v c := by
  unfold action stiffness
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  calc
    ∑ j,elementStiffness material c*incidence c i*incidence c j*v.get j =
      (elementStiffness material c*incidence c i)*(∑ j,incidence c j*v.get j) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    _ = _ := by rw [incidence_action]

theorem stiffness_weak_identity {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (u v : Vector Rat (n+1)) :
    ∑ i,u.get i*action (stiffness material) v i = weakForm material u v := by
  simp_rw [stiffness_action,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  calc
    ∑ i,u.get i*(elementStiffness material c*incidence c i*nodalDifference v c) =
      (elementStiffness material c*nodalDifference v c)*(∑ i,incidence c i*u.get i) := by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    _ = elementForm material c u v := by rw [incidence_action];unfold elementForm;ring

theorem stiffness_symmetric {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh) (i j : Fin (n+1)) :
    stiffness material i j=stiffness material j i := by
  apply Finset.sum_congr rfl;intro c _;ring

theorem zero_energy_differences {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (v : Vector Rat (n+1)) (zero : discreteEnergy material v=0) : ∀ c,nodalDifference v c=0 := by
  have nonnegative : ∀ c,0 ≤ elementForm material c v v := by
    intro c;unfold elementForm
    nlinarith [elementStiffness_positive material c,sq_nonneg (nodalDifference v c)]
  intro c
  have term : elementForm material c v v=0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonnegative i)).mp zero c (Finset.mem_univ _)
  unfold elementForm at term
  rcases mul_eq_zero.mp term with h|h
  · exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (elementStiffness_positive material c))
  · exact h

theorem differences_determine_constant {n} (v : Vector Rat (n+1)) (zero : ∀ c,nodalDifference v c=0) :
    ∀ i,v.get i=v.get ⟨0,Nat.zero_lt_succ n⟩ := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ c ih =>
    have same := sub_eq_zero.mp (zero c)
    exact same.trans ih

theorem homogeneous_energy_definite {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (v : HomogeneousNodalField mesh) (zero : discreteEnergy material v.values=0) : ∀ i,v.values.get i=0 := by
  intro i
  exact (differences_determine_constant v.values (zero_energy_differences material v.values zero) i).trans v.left

/- Full nodal stiffness is semidefinite. Its restriction to actual homogeneous
   boundary fields is definite; no positive-definiteness assertion about the
   unconstrained matrix is substituted for the boundary proof. -/
theorem dirichlet_energy_positive {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (v : HomogeneousNodalField mesh) (nonzero : ∃ i,v.values.get i≠0) : 0 < discreteEnergy material v.values := by
  have nonnegative := discreteEnergy_nonnegative material v.values
  apply lt_of_le_of_ne nonnegative
  intro eq
  obtain ⟨i,hi⟩ := nonzero
  exact hi (homogeneous_energy_definite material v eq.symm i)

def loadVector {n} (mesh : IntervalMesh n) (load : Vector Rat n) (i : Fin (n+1)) : Rat :=
  ∑ c,(load.get c*mesh.length c/2)*((if i=c.castSucc then 1 else 0)+(if i=c.succ then 1 else 0))

theorem load_weak_identity {n} (mesh : IntervalMesh n) (load : Vector Rat n) (v : Vector Rat (n+1)) :
    ∑ i,loadVector mesh load i*v.get i =
    ∑ c,load.get c*mesh.length c/2*(v.get c.castSucc+v.get c.succ) := by
  unfold loadVector
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp [mul_assoc,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]

structure AssemblyCertificate {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (matrix : Fin (n+1) → Fin (n+1) → Rat) (rhs : Vector Rat (n+1)) : Type where
  matrix_exact : ∀ i j,matrix i j=stiffness material i j
  rhs_exact : ∀ i,rhs.get i=loadVector mesh load i

def certifyAssembly {n} {mesh : IntervalMesh n} (material : DiffusionElements mesh)
    (load : Vector Rat n) (matrix : Fin (n+1) → Fin (n+1) → Rat) (rhs : Vector Rat (n+1)) :
    Option (AssemblyCertificate material load matrix rhs) :=
  if matrix_exact : ∀ i j,matrix i j=stiffness material i j then
    if rhs_exact : ∀ i,rhs.get i=loadVector mesh load i then some ⟨matrix_exact,rhs_exact⟩ else none
  else none

theorem AssemblyCertificate.weak {n} {mesh : IntervalMesh n} {material : DiffusionElements mesh}
    {load matrix rhs} (certificate : AssemblyCertificate material load matrix rhs) (u v : Vector Rat (n+1)) :
    (∑ i,u.get i*action matrix v i)=weakForm material u v ∧
    (∑ i,rhs.get i*v.get i)=∑ c,load.get c*mesh.length c/2*(v.get c.castSucc+v.get c.succ) := by
  have same : matrix=stiffness material := funext fun i => funext fun j => certificate.matrix_exact i j
  rw [same]
  refine ⟨stiffness_weak_identity material u v,?_⟩
  simp_rw [certificate.rhs_exact]
  exact load_weak_identity mesh load v

#print axioms mesh_strictMono
#print axioms mesh_real_strictMono
#print axioms incidence_action
#print axioms stiffness_action
#print axioms stiffness_weak_identity
#print axioms stiffness_symmetric
#print axioms zero_energy_differences
#print axioms differences_determine_constant
#print axioms homogeneous_energy_definite
#print axioms dirichlet_energy_positive
#print axioms load_weak_identity
#print axioms AssemblyCertificate.weak
end SciCert.Scientific.IntervalFEM
