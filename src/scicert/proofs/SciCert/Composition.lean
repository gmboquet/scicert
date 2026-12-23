import SciCert.Semantics
import SciCert.PhysicalDecision

open scoped BigOperators
open SciCert.MatrixBounds

/-! Scientific inference consumes mathematical propositions, independently of the
    proof constructor that established a premise. -/
namespace SciCert.Composition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Stable (A : ι → ι → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ x, s^2 * squareNorm x ≤ squareNorm (applyMatrix A x)

/-- Residual transport needs inverse stability, not a particular way of proving it. -/
theorem residual_error (A : ι → ι → ℝ) (s r : ℝ) (stable : Stable A s)
    (hr : 0 ≤ r) (u v b : ι → ℝ) (solution : applyMatrix A u=b)
    (residual : squareNorm (fun i ↦ b i-applyMatrix A v i) ≤ r^2) :
    Real.sqrt (squareNorm (fun i ↦ u i-v i)) ≤ r/s := by
  have bound := stable.2 (fun i ↦ u i-v i)
  rw [apply_sub,solution] at bound
  have squared : squareNorm (fun i ↦ u i-v i) ≤ (r/s)^2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos stable.1)).mpr
    simpa only [mul_comm] using bound.trans residual
  have root := Real.sqrt_le_sqrt squared
  rw [Real.sqrt_sq (div_nonneg hr stable.1.le)] at root
  exact root

/-- Any coordinate is 1-Lipschitz in the checked Euclidean norm. -/
theorem coordinate_of_norm (u v : ι → ℝ) (e : ℝ)
    (bound : Real.sqrt (squareNorm (fun i ↦ u i-v i)) ≤ e) (j : ι) :
    |u j-v j| ≤ e := by
  have one : (u j-v j)^2 ≤ squareNorm (fun i ↦ u i-v i) :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i-v i)) (Finset.mem_univ j)
  have root := Real.sqrt_le_sqrt one
  rw [Real.sqrt_sq_eq_abs] at root
  exact root.trans bound

/-- The same inverse-stability proposition supplies existence and uniqueness. -/
theorem unique_solution (A : ι → ι → ℝ) (s : ℝ) (stable : Stable A s) (b : ι → ℝ) :
    ∃! u, applyMatrix A u=b := by
  have injective : Function.Injective (linearMap A) := by
    intro u v equality
    have residual : squareNorm (fun i ↦ applyMatrix A v i-applyMatrix A v i) ≤ (0:ℝ)^2 := by
      simp [squareNorm]
    have norm := residual_error A s 0 stable le_rfl u v (applyMatrix A v) equality residual
    have zeroNorm : Real.sqrt (squareNorm (fun i ↦ u i-v i)) ≤ 0 := by simpa using norm
    funext i
    have coordinate := coordinate_of_norm u v 0 zeroNorm i
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm coordinate (abs_nonneg _)))
  obtain ⟨u,solution⟩ := LinearMap.surjective_of_injective injective b
  refine ⟨u,solution,?_⟩
  intro v hv
  exact injective (hv.trans solution.symm)

end SciCert.Composition
