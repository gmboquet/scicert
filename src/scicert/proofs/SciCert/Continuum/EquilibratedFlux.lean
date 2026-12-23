import Mathlib.Tactic

/-! Abstract dual-residual step used by an equilibrated-flux certificate.
The computational certificate establishes the representation and dual norm
bound using an externally supplied H(div) flux. -/
namespace SciCert.Continuum.EquilibratedFlux

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Certificate (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  error : V
  residual : V → ℝ
  radius : ℝ
  radius_nonnegative : 0 ≤ radius
  energy_identity : ‖error‖ ^ 2 ≤ residual error
  residual_bounded : ∀ v, residual v ≤ radius * ‖v‖

theorem sound (certificate : Certificate V) : ‖certificate.error‖ ≤ certificate.radius := by
  by_cases zero : ‖certificate.error‖ = 0
  · simpa [zero] using certificate.radius_nonnegative
  have positive : 0 < ‖certificate.error‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero)
  have bound : ‖certificate.error‖ * ‖certificate.error‖ ≤
      certificate.radius * ‖certificate.error‖ := by
    calc
      ‖certificate.error‖ * ‖certificate.error‖ = ‖certificate.error‖ ^ 2 := by ring
      _ ≤ certificate.residual certificate.error := certificate.energy_identity
      _ ≤ certificate.radius * ‖certificate.error‖ := certificate.residual_bounded _
  exact (mul_le_mul_right positive).1 (by simpa [mul_comm] using bound)

#print axioms sound

end SciCert.Continuum.EquilibratedFlux
