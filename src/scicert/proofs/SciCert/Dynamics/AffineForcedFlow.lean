import SciCert.Dynamics.FEMForcingTransfer
import SciCert.Dynamics.AffineFlow

namespace SciCert.Dynamics.AffineForcedFlow

open ForcedMultirateHistory FEMForcingTransfer

/-- For each fixed forcing, one global solution starts at the registered
initial state and satisfies the same derivative equation in every stage. -/
theorem exists_history_solution (h : History) (slow : Bool) (forcing : ℝ)
    (initialNonnegative : 0 ≤ h.initial.numerical) :
    ∃ solution : ℝ → RealPoint,
      dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) ∧
      ∀ entry ∈ h.stages, FollowsConstant h.model slow entry.1 solution forcing := by
  obtain ⟨solution, initialized, derivative⟩ :=
    AffineFlow.exists_affine_solution h.model slow forcing (h.initial.time : ℝ) h.initial.value.real
  refine ⟨solution, ?_, ?_⟩
  · rw [initialized, dist_self]
    exact_mod_cast initialNonnegative
  · intro entry _
    exact ⟨fun t _ => (derivative t).continuousAt.continuousWithinAt,
      fun t _ => (derivative t).hasDerivWithinAt⟩

#print axioms exists_history_solution

end SciCert.Dynamics.AffineForcedFlow
