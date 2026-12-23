import ScientificRequests
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

namespace SciCert.Scientific.Numerical

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/- An inverse-stability proposition in the DECLARED norms. It does not assert
   surjectivity/existence in an infinite-dimensional space. Those remain separate
   obligations; finite-dimensional injectivity arguments must not be generalized. -/
def Stable (A : V →ₗ[ℝ] W) (α : ℝ) : Prop := 0 < α ∧ ∀ v, α*‖v‖ ≤ ‖A v‖

theorem residual_error (A : V →ₗ[ℝ] W) (α η : ℝ) (stable : Stable A α)
    (u candidate : V) (rhs : W) (solution : A u = rhs)
    (residual : ‖rhs-A candidate‖ ≤ η) : ‖u-candidate‖ ≤ η/α := by
  have bound := stable.2 (u-candidate)
  rw [map_sub,solution] at bound
  exact (le_div_iff₀ stable.1).mpr (by simpa [mul_comm] using bound.trans residual)

/- The computed residual is for an approximate operator/data pair. Their errors
   cannot be silently absorbed into solver tolerance. Each term is explicit. -/
theorem perturbed_residual_error (A approximate : V →ₗ[ℝ] W) (α solver operator data : ℝ)
    (stable : Stable A α) (u candidate : V) (rhs approximateRhs : W) (solution : A u = rhs)
    (solveBound : ‖approximateRhs-approximate candidate‖ ≤ solver)
    (operatorBound : ‖approximate candidate-A candidate‖ ≤ operator)
    (dataBound : ‖rhs-approximateRhs‖ ≤ data) :
    ‖u-candidate‖ ≤ (solver+operator+data)/α := by
  apply residual_error A α _ stable u candidate rhs solution
  calc
    ‖rhs-A candidate‖ = ‖(rhs-approximateRhs)+(approximateRhs-approximate candidate)+
        (approximate candidate-A candidate)‖ := by congr 1; abel
    _ ≤ (‖rhs-approximateRhs‖+‖approximateRhs-approximate candidate‖)+
        ‖approximate candidate-A candidate‖ := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ solver+operator+data := by linarith

theorem output_error (output : V →L[ℝ] ℝ) (u candidate : V) (reported η outputError : ℝ)
    (numerical : ‖u-candidate‖ ≤ η) (evaluation : |output candidate-reported| ≤ outputError) :
    |output u-reported| ≤ ‖output‖*η+outputError := by
  have lipschitz : |output u-output candidate| ≤ ‖output‖*η := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact (output.le_opNorm _).trans (mul_le_mul_of_nonneg_left numerical (norm_nonneg _))
  calc
    |output u-reported| = |(output u-output candidate)+(output candidate-reported)| := by congr 1; ring
    _ ≤ |output u-output candidate|+|output candidate-reported| := abs_add_le _ _
    _ ≤ ‖output‖*η+outputError := add_le_add lipschitz evaluation

/- Conforming variational reliability. A FEM backend must still construct the
   declared space, boundary constraints, coercivity and a true dual-residual bound,
   including mesh, quadrature and roundoff. A convergence plot supplies none of
   these premises. No Galerkin orthogonality or symmetry is silently assumed. -/
theorem coercive_residual_error (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (rhs : V →ₗ[ℝ] ℝ)
    (α η : ℝ) (positive : 0 < α) (radiusNonnegative : 0 ≤ η) (u candidate : V)
    (coercive : ∀ v, α*‖v‖^2 ≤ a v v)
    (solution : ∀ v, a u v = rhs v)
    (residual : ∀ v, |rhs v-a candidate v| ≤ η*‖v‖) : ‖u-candidate‖ ≤ η/α := by
  let e := u-candidate
  have identity : a e e = rhs e-a candidate e := by
    change a (u-candidate) e = _
    rw [map_sub a u candidate,LinearMap.sub_apply,solution]
  have bounded : α*‖e‖^2 ≤ η*‖e‖ :=
    (coercive e).trans ((le_abs_self _).trans (by rw [identity]; exact residual e))
  by_cases zero : ‖e‖ = 0
  · change ‖e‖ ≤ η/α
    rw [zero]
    exact div_nonneg radiusNonnegative positive.le
  · have normPositive : 0 < ‖e‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
    have first : α*‖e‖ ≤ η := (mul_le_mul_right normPositive).mp (by nlinarith [bounded])
    exact (le_div_iff₀ positive).mpr (by simpa [e,mul_comm] using first)

#print axioms residual_error
#print axioms perturbed_residual_error
#print axioms output_error
#print axioms coercive_residual_error
end SciCert.Scientific.Numerical
