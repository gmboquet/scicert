import SciCert.FEM.MeshPartition

/-! Conditional convergence for refinement error envelopes.

This module proves a generic real-sequence theorem. It does not assert that a
submitted finite mesh chain has an infinite extension or that future refinement
steps satisfy the uniform contraction hypothesis. -/

namespace SciCert.FEM.RefinementConvergence

open Filter
open scoped Topology

/-- A nonnegative ratio and a one-step contraction bound give the exact
geometric envelope at every natural-number level. -/
theorem geometric_envelope (E : ℕ → ℝ) (E0 ρ : ℝ)
    (ratio_nonnegative : 0 ≤ ρ) (initial : E 0 ≤ E0)
    (step : ∀ n, E (n + 1) ≤ ρ * E n) :
    ∀ n, E n ≤ E0 * ρ ^ n := by
  intro n
  induction n with
  | zero => simpa using initial
  | succ n induction =>
      calc
        E (n + 1) ≤ ρ * E n := step n
        _ ≤ ρ * (E0 * ρ ^ n) := mul_le_mul_of_nonneg_left induction ratio_nonnegative
        _ = E0 * ρ ^ (n + 1) := by ring

/-- If every future step satisfies a strict nonnegative contraction bound, a
nonnegative error sequence is squeezed to zero by its geometric envelope. -/
theorem geometric_envelope_tendsto_zero (E : ℕ → ℝ) (E0 ρ : ℝ)
    (nonnegative : ∀ n, 0 ≤ E n) (ratio_nonnegative : 0 ≤ ρ)
    (ratio_lt_one : ρ < 1) (initial : E 0 ≤ E0)
    (step : ∀ n, E (n + 1) ≤ ρ * E n) :
    Tendsto E atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall nonnegative)
    (Eventually.of_forall (geometric_envelope E E0 ρ ratio_nonnegative initial step)) ?_
  have decay : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonnegative ratio_lt_one
  simpa using (tendsto_const_nhds.mul decay :
    Tendsto (fun n : ℕ => E0 * ρ ^ n) atTop (𝓝 (E0 * 0)))

#print axioms SciCert.FEM.RefinementConvergence.geometric_envelope
#print axioms SciCert.FEM.RefinementConvergence.geometric_envelope_tendsto_zero

end SciCert.FEM.RefinementConvergence
