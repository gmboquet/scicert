import SciCert.MatrixBounds

open scoped BigOperators

namespace SciCert.General.ApproximateInverse
open SciCert.MatrixBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def product (R A : ι → ι → ℝ) (i j : ι) : ℝ := ∑ k, R i k * A k j
def defect (R A : ι → ι → ℝ) (i j : ι) : ℝ :=
  (if i = j then 1 else 0) - product R A i j

theorem apply_product (R A : ι → ι → ℝ) (x : ι → ℝ) :
    applyMatrix (product R A) x = applyMatrix R (applyMatrix A x) := by
  funext i
  simp only [applyMatrix, product, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem apply_defect (R A : ι → ι → ℝ) (x : ι → ℝ) :
    applyMatrix (defect R A) x = fun i => x i - applyMatrix R (applyMatrix A x) i := by
  funext i
  have composed := congrFun (apply_product R A x) i
  change (∑ j, product R A i j * x j) = _ at composed
  simp only [applyMatrix, defect, sub_mul, Finset.sum_sub_distrib]
  rw [composed]
  simp [applyMatrix]

theorem apply_abs_bound (B : ι → ι → ℝ) (x : ι → ℝ) (m q : ℝ)
    (nonnegative : 0 ≤ m) (bounded : ∀ j, |x j| ≤ m)
    (rows : ∀ i, ∑ j, |B i j| ≤ q) (i : ι) :
    |applyMatrix B x i| ≤ q * m := by
  calc
    |applyMatrix B x i| ≤ ∑ j, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |B i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, |B i j| * m := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (bounded j) (abs_nonneg _))
    _ = (∑ j, |B i j|) * m := (Finset.sum_mul _ _ _).symm
    _ ≤ q * m := mul_le_mul_of_nonneg_right (rows i) nonnegative

/-- A checked inverse defect and transformed ORIGINAL residual imply coordinate
error for every solution. No symmetry, positive diagonal or convergence flag is
assumed, and R need not be an exact inverse. -/
theorem coordinate_error (A R : ι → ι → ℝ) (q eta : ℝ) (contractive : q < 1)
    (rows : ∀ i, ∑ j, |defect R A i j| ≤ q)
    (u v b : ι → ℝ) (solution : applyMatrix A u = b)
    (residual : ∀ i, |applyMatrix R (fun j => b j - applyMatrix A v j) i| ≤ eta)
    (j : ι) : |u j - v j| ≤ eta / (1-q) := by
  obtain ⟨k, _, maximum⟩ := Finset.exists_max_image Finset.univ
    (fun i => |u i - v i|) ⟨j, Finset.mem_univ j⟩
  let m := |u k - v k|
  have bounded : ∀ i, |u i - v i| ≤ m := fun i => maximum i (Finset.mem_univ i)
  have remainder := congrFun (apply_defect R A (fun i => u i - v i)) k
  rw [apply_sub A u v, solution] at remainder
  have identity : u k - v k = applyMatrix (defect R A) (fun i => u i-v i) k +
      applyMatrix R (fun i => b i - applyMatrix A v i) k := by
    change _ = u k - v k - _ at remainder
    linarith
  have peak : m ≤ q*m + eta := by
    change |u k-v k| ≤ _
    rw [identity]
    exact (abs_add_le _ _).trans (add_le_add
      (apply_abs_bound (defect R A) (fun i => u i-v i) m q (abs_nonneg _) bounded rows k)
      (residual k))
  have bound : m ≤ eta/(1-q) := by
    apply (le_div_iff₀ (sub_pos.mpr contractive)).mpr
    linarith
  exact (bounded j).trans bound

/-- In finite dimensions, the same defect witness proves existence/uniqueness
of the original system, rather than assuming a submitted exact solution. -/
theorem unique_solution (A R : ι → ι → ℝ) (q : ℝ) (contractive : q < 1)
    (rows : ∀ i, ∑ j, |defect R A i j| ≤ q) (b : ι → ℝ) :
    ∃! u, applyMatrix A u = b := by
  have injective : Function.Injective (linearMap A) := by
    intro u v equality
    have residual : ∀ i, |applyMatrix R
        (fun j => applyMatrix A v j - applyMatrix A v j) i| ≤ (0:ℝ) := by
      intro i
      simp [applyMatrix]
    have bounds := coordinate_error A R q 0 contractive rows u v
      (applyMatrix A v) equality residual
    funext i
    have zero : |u i-v i| = 0 := le_antisymm (by simpa using bounds i) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp zero)
  obtain ⟨u, solution⟩ := LinearMap.surjective_of_injective injective b
  refine ⟨u, solution, ?_⟩
  intro v exact
  exact injective (exact.trans solution.symm)

theorem affine_qoi_error (u v weights : ι → ℝ) (offset radius : ℝ)
    (coordinates : ∀ i, |u i-v i| ≤ radius) :
    |(offset + ∑ i, weights i*u i) - (offset + ∑ i, weights i*v i)| ≤
      (∑ i, |weights i|) * radius := by
  have difference : (offset + ∑ i, weights i*u i) - (offset + ∑ i, weights i*v i) =
      ∑ i, weights i * (u i-v i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [difference]
  calc
    |∑ i, weights i*(u i-v i)| ≤ ∑ i, |weights i*(u i-v i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |weights i| * |u i-v i| := by simp only [abs_mul]
    _ ≤ ∑ i, |weights i| * radius := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (coordinates i) (abs_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms apply_defect
#print axioms coordinate_error
#print axioms unique_solution
#print axioms affine_qoi_error
end SciCert.General.ApproximateInverse
