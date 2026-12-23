import Mathlib.Tactic

/-! Abstract zero-residual soundness for a coupled field-equation certificate.
The numerical checker reconstructs the actual polynomial derivatives, products,
initial data, boundary data and residual integrals. This theorem only proves the
generic residual-to-equation step; it is not a per-input kernel proof or a
formalization of Navier--Stokes or Stefan analysis. -/
namespace SciCert.Flooding.NavierStokesStefan

variable {V : Type*} [AddGroup V]

structure EquationCertificate (V : Type*) [AddGroup V] where
  left : V
  right : V
  residual : V
  residual_eq : residual = left - right

namespace EquationCertificate

theorem sound_zero (certificate : EquationCertificate V)
    (residual_zero : certificate.residual = 0) :
    certificate.left = certificate.right := by
  apply sub_eq_zero.mp
  rw [← certificate.residual_eq, residual_zero]

end EquationCertificate

structure SystemCertificate (V : Type*) [AddGroup V] where
  momentum : Fin 3 → EquationCertificate V
  continuity : EquationCertificate V
  energy : EquationCertificate V
  phase : EquationCertificate V
  velocityBoundary : Fin 6 → EquationCertificate V
  thermalBoundary : Fin 5 → EquationCertificate V
  topHeatFlux : EquationCertificate V
  initialVelocity : Fin 3 → EquationCertificate V
  initialTemperature : EquationCertificate V
  initialPhase : EquationCertificate V

namespace SystemCertificate

theorem sound (certificate : SystemCertificate V)
    (momentum_zero : ∀ component, (certificate.momentum component).residual = 0)
    (continuity_zero : certificate.continuity.residual = 0)
    (energy_zero : certificate.energy.residual = 0)
    (phase_zero : certificate.phase.residual = 0)
    (velocity_boundary_zero : ∀ face, (certificate.velocityBoundary face).residual = 0)
    (thermal_boundary_zero : ∀ face, (certificate.thermalBoundary face).residual = 0)
    (top_heat_flux_zero : certificate.topHeatFlux.residual = 0)
    (initial_velocity_zero : ∀ component, (certificate.initialVelocity component).residual = 0)
    (initial_temperature_zero : certificate.initialTemperature.residual = 0)
    (initial_phase_zero : certificate.initialPhase.residual = 0) :
    (∀ component, (certificate.momentum component).left =
      (certificate.momentum component).right) ∧
    certificate.continuity.left = certificate.continuity.right ∧
    certificate.energy.left = certificate.energy.right ∧
    certificate.phase.left = certificate.phase.right ∧
    (∀ face, (certificate.velocityBoundary face).left =
      (certificate.velocityBoundary face).right) ∧
    (∀ face, (certificate.thermalBoundary face).left =
      (certificate.thermalBoundary face).right) ∧
    certificate.topHeatFlux.left = certificate.topHeatFlux.right ∧
    (∀ component, (certificate.initialVelocity component).left =
      (certificate.initialVelocity component).right) ∧
    certificate.initialTemperature.left = certificate.initialTemperature.right ∧
    certificate.initialPhase.left = certificate.initialPhase.right := by
  exact ⟨
    fun component => (certificate.momentum component).sound_zero (momentum_zero component),
    certificate.continuity.sound_zero continuity_zero,
    certificate.energy.sound_zero energy_zero,
    certificate.phase.sound_zero phase_zero,
    fun face => (certificate.velocityBoundary face).sound_zero (velocity_boundary_zero face),
    fun face => (certificate.thermalBoundary face).sound_zero (thermal_boundary_zero face),
    certificate.topHeatFlux.sound_zero top_heat_flux_zero,
    fun component => (certificate.initialVelocity component).sound_zero
      (initial_velocity_zero component),
    certificate.initialTemperature.sound_zero initial_temperature_zero,
    certificate.initialPhase.sound_zero initial_phase_zero⟩

#print axioms sound

end SystemCertificate

/-! Observation agreement transports a predictive-UQ allowance and an
observation/model-discrepancy allowance through the triangle inequality. -/
structure ObservationCertificate where
  observed : ℝ
  truePrediction : ℝ
  predictiveMean : ℝ
  uqAllowance : ℝ
  observationAllowance : ℝ
  predictive_error : |truePrediction - predictiveMean| ≤ uqAllowance
  observation_error : |observed - truePrediction| ≤ observationAllowance

namespace ObservationCertificate

theorem sound (certificate : ObservationCertificate) :
    |certificate.observed - certificate.predictiveMean| ≤
      certificate.uqAllowance + certificate.observationAllowance := by
  calc
    |certificate.observed - certificate.predictiveMean| =
        |(certificate.observed - certificate.truePrediction) +
          (certificate.truePrediction - certificate.predictiveMean)| := by
      congr 1
      ring
    _ ≤ |certificate.observed - certificate.truePrediction| +
          |certificate.truePrediction - certificate.predictiveMean| := abs_add_le _ _
    _ ≤ certificate.observationAllowance + certificate.uqAllowance :=
      add_le_add certificate.observation_error certificate.predictive_error
    _ = certificate.uqAllowance + certificate.observationAllowance := add_comm _ _

#print axioms sound

end ObservationCertificate

/-! The final acceptance rule is a conjunction, never an implication from Lean
or UQ alone. The propositions are instantiated by the external checkers. -/
structure AcceptanceCertificate where
  pdeVerified : Prop
  leanChecked : Prop
  uqVerified : Prop
  empiricalAgreement : Prop
  realEvidence : Prop
  sourceIntegrity : Prop
  independentReview : Prop
  pde : pdeVerified
  lean : leanChecked
  uq : uqVerified
  empirical : empiricalAgreement
  real : realEvidence
  source : sourceIntegrity
  review : independentReview

namespace AcceptanceCertificate

theorem sound (certificate : AcceptanceCertificate) :
    certificate.pdeVerified ∧ certificate.leanChecked ∧
      certificate.uqVerified ∧ certificate.empiricalAgreement ∧
      certificate.realEvidence ∧ certificate.sourceIntegrity ∧
      certificate.independentReview :=
  ⟨certificate.pde, certificate.lean, certificate.uq, certificate.empirical,
    certificate.real, certificate.source, certificate.review⟩

#print axioms sound

end AcceptanceCertificate
end SciCert.Flooding.NavierStokesStefan
