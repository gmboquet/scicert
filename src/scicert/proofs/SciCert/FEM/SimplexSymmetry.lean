import SciCert.FEM.MeshPartition

/-! Vertex permutations as actual affine changes of simplex coordinates.
The Jacobian and integral invariance are derived from the bijection and actual
simplex volume, rather than an orientation or permutation label. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
noncomputable section

def barycentric {n : Nat} (x : Coordinates n) : Fin (n+1) → ℝ := Fin.cases (height x) x

theorem barycentric_sum {n : Nat} (x : Coordinates n) : ∑ i,barycentric x i=1 := by
  simp [barycentric,Fin.sum_univ_succ,height]

theorem barycentric_nonnegative {n : Nat} (x : Coordinates n) :
    x ∈ reference n ↔ ∀ i,0 ≤ barycentric x i := by
  constructor
  · intro hx i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact sub_nonneg.mpr hx.2
    · exact hx.1 j
  · intro hx
    exact ⟨fun j => hx j.succ,sub_nonneg.mp (hx 0)⟩

def permuteSimplex {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) (x : Coordinates n) : Coordinates n :=
  fun j => barycentric x (permutation j.succ)

theorem barycentric_permute {n : Nat} (permutation : Equiv.Perm (Fin (n+1)))
    (x : Coordinates n) (i : Fin (n+1)) :
    barycentric (permuteSimplex permutation x) i=barycentric x (permutation i) := by
  refine Fin.cases ?_ (fun _ => rfl) i
  have total := Equiv.sum_comp permutation (barycentric x)
  rw [barycentric_sum,Fin.sum_univ_succ] at total
  change 1-(∑ j : Fin n,barycentric x (permutation j.succ))=barycentric x (permutation 0)
  linarith

theorem permuteSimplex_inverse {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) (x : Coordinates n) :
    permuteSimplex permutation.symm (permuteSimplex permutation x)=x := by
  ext j
  change barycentric (permuteSimplex permutation x) (permutation.symm j.succ)=x j
  rw [barycentric_permute,permutation.apply_symm_apply]
  rfl

theorem permuteSimplex_mem {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) (x : Coordinates n) :
    permuteSimplex permutation x ∈ reference n ↔ x ∈ reference n := by
  simp only [barycentric_nonnegative,barycentric_permute]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := permutation.surjective j
    exact h i
  · intro h i
    exact h (permutation i)

def simplexPermutationLinear {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) :
    Coordinates n →ₗ[ℝ] Coordinates n where
  toFun x j := Fin.cases (-∑ i,x i) x (permutation j.succ)
  map_add' x y := by
    ext j
    change Fin.cases (motive := fun _ : Fin (n+1) => ℝ) (-∑ i,(x+y) i) (x+y) (permutation j.succ)=
      Fin.cases (motive := fun _ : Fin (n+1) => ℝ) (-∑ i,x i) x (permutation j.succ)+
        Fin.cases (motive := fun _ : Fin (n+1) => ℝ) (-∑ i,y i) y (permutation j.succ)
    generalize permutation j.succ=k
    refine Fin.cases ?_ (fun _ => rfl) k
    simp [Finset.sum_add_distrib,add_comm]
  map_smul' c x := by
    ext j
    change Fin.cases (motive := fun _ : Fin (n+1) => ℝ) (-∑ i,(c • x) i) (c • x) (permutation j.succ)=
      c*Fin.cases (motive := fun _ : Fin (n+1) => ℝ) (-∑ i,x i) x (permutation j.succ)
    generalize permutation j.succ=k
    refine Fin.cases ?_ (fun _ => rfl) k
    simp [Finset.mul_sum]

theorem permuteSimplex_affine {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) (x : Coordinates n) :
    permuteSimplex permutation x=permuteSimplex permutation 0+simplexPermutationLinear permutation x := by
  ext j
  change barycentric x (permutation j.succ)=barycentric 0 (permutation j.succ)+
    Fin.cases (-∑ i,x i) x (permutation j.succ)
  generalize permutation j.succ=k
  refine Fin.cases ?_ (fun _ => by simp [barycentric]) k
  simp [barycentric,height,sub_eq_add_neg]

theorem simplexPermutationLinear_injective {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) :
    Function.Injective (simplexPermutationLinear permutation) := by
  intro x y same
  have values : permuteSimplex permutation x=permuteSimplex permutation y := by
    rw [permuteSimplex_affine permutation x,permuteSimplex_affine permutation y,same]
  have inverse := congrArg (permuteSimplex permutation.symm) values
  simpa only [permuteSimplex_inverse] using inverse

def permutationCell {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) : Cell n where
  origin := permuteSimplex permutation 0
  edge := LinearMap.toMatrix' (simplexPermutationLinear permutation)
  nondegenerate := by
    rw [LinearMap.det_toMatrix']
    intro zero
    have nontrivial := LinearMap.bot_lt_ker_of_det_eq_zero zero
    rw [LinearMap.ker_eq_bot.mpr (simplexPermutationLinear_injective permutation)] at nontrivial
    exact lt_irrefl _ nontrivial

theorem permutationCell_map {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) (x : Coordinates n) :
    (permutationCell permutation).map x=permuteSimplex permutation x := by
  rw [Cell.map_apply,permuteSimplex_affine]
  change _+((LinearMap.toMatrix' (simplexPermutationLinear permutation)).mulVec x)=_
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  rfl

theorem permuteSimplex_continuous {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) :
    Continuous (permuteSimplex permutation) := by
  have same : (permutationCell permutation).map=permuteSimplex permutation :=
    funext (permutationCell_map permutation)
  rw [← same]
  exact (permutationCell permutation).homeomorph.continuous

theorem permutationCell_domain {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) :
    (permutationCell permutation).domain=reference n := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [permutationCell_map]
    exact (permuteSimplex_mem permutation x).mpr hx
  · intro hy
    refine ⟨permuteSimplex permutation.symm y,(permuteSimplex_mem _ _).mpr hy,?_⟩
    rw [permutationCell_map]
    exact permuteSimplex_inverse permutation.symm y

theorem permutationCell_jacobian {n : Nat} (permutation : Equiv.Perm (Fin (n+1))) :
    (permutationCell permutation).jacobian=1 := by
  have volumeIdentity := (permutationCell permutation).volume
  rw [permutationCell_domain,reference_volume] at volumeIdentity
  have nonzero : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  exact (div_left_inj' nonzero).mp volumeIdentity.symm

theorem integral_permuteSimplex {n : Nat} (permutation : Equiv.Perm (Fin (n+1)))
    (f : Coordinates n → ℝ) :
    (∫ x in reference n,f (permuteSimplex permutation x))=∫ x in reference n,f x := by
  have changeOfVariables := (permutationCell permutation).integral_change f
  simp_rw [permutationCell_domain,permutationCell_jacobian,one_mul,permutationCell_map] at changeOfVariables
  exact changeOfVariables.symm

def topPermutation {n : Nat} (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' i).trans (finSuccEquiv' 0).symm

theorem topFace_zero {n : Nat} (x : Coordinates n) :
    topFace (0 : Fin (n+1)) x=barycentric x := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [topFace,barycentric]

theorem topFace_permute {n : Nat} (i : Fin (n+1)) (x : Coordinates n) :
    topFace i x=topFace 0 (permuteSimplex (topPermutation i) x) := by
  rw [topFace_zero]
  ext k
  rw [barycentric_permute]
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simp [topFace,topPermutation,Equiv.trans_apply,finSuccEquiv',barycentric]
  · simp [topFace,topPermutation,Equiv.trans_apply,finSuccEquiv',barycentric]

/-- Every top-face chart has the same parameter integral as the canonical
chart. No sampled scalar function or unproved surface measure is introduced. -/
theorem integral_topFace {n : Nat} (i : Fin (n+1)) (f : Coordinates (n+1) → ℝ) :
    (∫ x in reference n,f (topFace i x))=∫ x in reference n,f (topFace 0 x) := by
  simp_rw [topFace_permute i]
  exact integral_permuteSimplex (topPermutation i) (fun x => f (topFace 0 x))

#print axioms barycentric_sum
#print axioms barycentric_nonnegative
#print axioms barycentric_permute
#print axioms permuteSimplex_inverse
#print axioms permuteSimplex_mem
#print axioms permuteSimplex_affine
#print axioms simplexPermutationLinear_injective
#print axioms permutationCell_map
#print axioms permuteSimplex_continuous
#print axioms permutationCell_domain
#print axioms permutationCell_jacobian
#print axioms integral_permuteSimplex
#print axioms topFace_zero
#print axioms topFace_permute
#print axioms integral_topFace
end
end SciCert.FEM.SimplexIntegration
