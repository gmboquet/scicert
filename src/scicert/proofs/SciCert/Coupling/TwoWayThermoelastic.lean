import Mathlib.Tactic

/-! A-posteriori error bounds for a steady two-way thermoelastic system:

  A_T T = f_T + G U,  tau = I T,  A_U U = f_U + C tau.

The candidate supplies temperature, interface temperature and displacement.
All three original-equation residuals enter the bounds.  A checked small-gain
condition closes the mutual error inequalities without an exact-solution
witness or a producer convergence assertion. -/
namespace SciCert.Coupling.TwoWayThermoelastic

variable {Θ U I : Type*}
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]
variable [NormedAddCommGroup I] [NormedSpace ℝ I]

structure Problem (Θ U I : Type*)
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup I] [NormedSpace ℝ I] where
  thermal : Θ →ₗ[ℝ] Θ
  mechanical : U →ₗ[ℝ] U
  transfer : Θ →ₗ[ℝ] I
  thermalLoad : I →ₗ[ℝ] U
  thermalFeedback : U →ₗ[ℝ] Θ
  thermalRhs : Θ
  mechanicalRhs : U

structure Solution {Θ U I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    (problem : Problem Θ U I) where
  temperature : Θ
  displacement : U
  thermal : problem.thermal temperature =
    problem.thermalRhs + problem.thermalFeedback displacement
  mechanical : problem.mechanical displacement =
    problem.mechanicalRhs + problem.thermalLoad (problem.transfer temperature)

structure Candidate (Θ U I : Type*) where
  temperature : Θ
  interfaceTemperature : I
  displacement : U

structure Certificate {Θ U I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    (problem : Problem Θ U I) (solution : Solution problem)
    (candidate : Candidate Θ U I) where
  thermalStability : ℝ
  mechanicalStability : ℝ
  transferNorm : ℝ
  loadNorm : ℝ
  feedbackNorm : ℝ
  thermalResidual : ℝ
  interfaceResidual : ℝ
  mechanicalResidual : ℝ
  thermalStability_positive : 0 < thermalStability
  mechanicalStability_positive : 0 < mechanicalStability
  transferNorm_nonnegative : 0 ≤ transferNorm
  loadNorm_nonnegative : 0 ≤ loadNorm
  feedbackNorm_nonnegative : 0 ≤ feedbackNorm
  thermal_stable : ∀ v, thermalStability * ‖v‖ ≤ ‖problem.thermal v‖
  mechanical_stable : ∀ v, mechanicalStability * ‖v‖ ≤ ‖problem.mechanical v‖
  transfer_bounded : ∀ v, ‖problem.transfer v‖ ≤ transferNorm * ‖v‖
  load_bounded : ∀ v, ‖problem.thermalLoad v‖ ≤ loadNorm * ‖v‖
  feedback_bounded : ∀ v, ‖problem.thermalFeedback v‖ ≤ feedbackNorm * ‖v‖
  thermal_residual : ‖problem.thermalRhs + problem.thermalFeedback candidate.displacement -
    problem.thermal candidate.temperature‖ ≤ thermalResidual
  interface_residual : ‖problem.transfer candidate.temperature - candidate.interfaceTemperature‖ ≤
    interfaceResidual
  mechanical_residual : ‖problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
    problem.mechanical candidate.displacement‖ ≤ mechanicalResidual
  small_gain : (feedbackNorm / thermalStability) *
    (loadNorm * transferNorm / mechanicalStability) < 1

namespace Certificate

noncomputable def thermalGain {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.feedbackNorm / certificate.thermalStability

noncomputable def mechanicalGain {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.loadNorm * certificate.transferNorm / certificate.mechanicalStability

noncomputable def couplingGain {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  thermalGain certificate * mechanicalGain certificate

noncomputable def thermalBase {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.thermalResidual / certificate.thermalStability

noncomputable def mechanicalBase {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  (certificate.mechanicalResidual + certificate.loadNorm * certificate.interfaceResidual) /
    certificate.mechanicalStability

noncomputable def temperatureRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  (thermalBase certificate + thermalGain certificate * mechanicalBase certificate) /
    (1 - couplingGain certificate)

noncomputable def displacementRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  (mechanicalBase certificate + mechanicalGain certificate * thermalBase certificate) /
    (1 - couplingGain certificate)

noncomputable def interfaceRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.interfaceResidual + certificate.transferNorm * temperatureRadius certificate

theorem thermalGain_nonnegative {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    0 ≤ thermalGain certificate :=
  div_nonneg certificate.feedbackNorm_nonnegative certificate.thermalStability_positive.le

theorem mechanicalGain_nonnegative {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    0 ≤ mechanicalGain certificate :=
  div_nonneg (mul_nonneg certificate.loadNorm_nonnegative certificate.transferNorm_nonnegative)
    certificate.mechanicalStability_positive.le

theorem thermal_error_inequality {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.temperature - candidate.temperature‖ ≤ thermalBase certificate +
      thermalGain certificate * ‖solution.displacement - candidate.displacement‖ := by
  have stable := certificate.thermal_stable (solution.temperature - candidate.temperature)
  have split : problem.thermal (solution.temperature - candidate.temperature) =
      (problem.thermalRhs + problem.thermalFeedback candidate.displacement -
        problem.thermal candidate.temperature) +
        problem.thermalFeedback (solution.displacement - candidate.displacement) := by
    rw [map_sub, solution.thermal, map_sub]
    abel
  rw [split] at stable
  have bound : certificate.thermalStability * ‖solution.temperature - candidate.temperature‖ ≤
      certificate.thermalResidual + certificate.feedbackNorm *
        ‖solution.displacement - candidate.displacement‖ := by
    calc
      certificate.thermalStability * ‖solution.temperature - candidate.temperature‖
          ≤ ‖(problem.thermalRhs + problem.thermalFeedback candidate.displacement -
            problem.thermal candidate.temperature) +
            problem.thermalFeedback (solution.displacement - candidate.displacement)‖ := stable
      _ ≤ ‖problem.thermalRhs + problem.thermalFeedback candidate.displacement -
            problem.thermal candidate.temperature‖ +
          ‖problem.thermalFeedback (solution.displacement - candidate.displacement)‖ := norm_add_le _ _
      _ ≤ certificate.thermalResidual + certificate.feedbackNorm *
            ‖solution.displacement - candidate.displacement‖ :=
        add_le_add certificate.thermal_residual (certificate.feedback_bounded _)
  calc
    ‖solution.temperature - candidate.temperature‖
        ≤ (certificate.thermalResidual + certificate.feedbackNorm *
          ‖solution.displacement - candidate.displacement‖) / certificate.thermalStability :=
      (le_div_iff₀ certificate.thermalStability_positive).2 (by simpa [mul_comm] using bound)
    _ = thermalBase certificate + thermalGain certificate *
          ‖solution.displacement - candidate.displacement‖ := by
      rw [thermalBase, thermalGain]
      ring

theorem interface_error_inequality {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖ ≤
      certificate.interfaceResidual + certificate.transferNorm *
        ‖solution.temperature - candidate.temperature‖ := by
  have split : problem.transfer solution.temperature - candidate.interfaceTemperature =
      (problem.transfer candidate.temperature - candidate.interfaceTemperature) +
        problem.transfer (solution.temperature - candidate.temperature) := by
    rw [map_sub]
    abel
  calc
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖
        ≤ ‖problem.transfer candidate.temperature - candidate.interfaceTemperature‖ +
          ‖problem.transfer (solution.temperature - candidate.temperature)‖ := by
            rw [split]
            exact norm_add_le _ _
    _ ≤ certificate.interfaceResidual + certificate.transferNorm *
          ‖solution.temperature - candidate.temperature‖ :=
      add_le_add certificate.interface_residual (certificate.transfer_bounded _)

theorem mechanical_error_inequality {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.displacement - candidate.displacement‖ ≤ mechanicalBase certificate +
      mechanicalGain certificate * ‖solution.temperature - candidate.temperature‖ := by
  have stable := certificate.mechanical_stable (solution.displacement - candidate.displacement)
  have split : problem.mechanical (solution.displacement - candidate.displacement) =
      (problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
        problem.mechanical candidate.displacement) +
        problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature) := by
    rw [map_sub, solution.mechanical, map_sub]
    abel
  rw [split] at stable
  have transported : ‖problem.thermalLoad (problem.transfer solution.temperature -
      candidate.interfaceTemperature)‖ ≤ certificate.loadNorm *
        (certificate.interfaceResidual + certificate.transferNorm *
          ‖solution.temperature - candidate.temperature‖) :=
    (certificate.load_bounded _).trans (mul_le_mul_of_nonneg_left
      (interface_error_inequality certificate) certificate.loadNorm_nonnegative)
  have bound : certificate.mechanicalStability * ‖solution.displacement - candidate.displacement‖ ≤
      certificate.mechanicalResidual + certificate.loadNorm *
        (certificate.interfaceResidual + certificate.transferNorm *
          ‖solution.temperature - candidate.temperature‖) := by
    calc
      certificate.mechanicalStability * ‖solution.displacement - candidate.displacement‖
          ≤ ‖(problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
            problem.mechanical candidate.displacement) +
            problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature)‖ := stable
      _ ≤ ‖problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
            problem.mechanical candidate.displacement‖ +
          ‖problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature)‖ :=
        norm_add_le _ _
      _ ≤ certificate.mechanicalResidual + certificate.loadNorm *
            (certificate.interfaceResidual + certificate.transferNorm *
              ‖solution.temperature - candidate.temperature‖) :=
        add_le_add certificate.mechanical_residual transported
  calc
    ‖solution.displacement - candidate.displacement‖
        ≤ (certificate.mechanicalResidual + certificate.loadNorm *
          (certificate.interfaceResidual + certificate.transferNorm *
            ‖solution.temperature - candidate.temperature‖)) / certificate.mechanicalStability :=
      (le_div_iff₀ certificate.mechanicalStability_positive).2 (by simpa [mul_comm] using bound)
    _ = mechanicalBase certificate + mechanicalGain certificate *
          ‖solution.temperature - candidate.temperature‖ := by
      rw [mechanicalBase, mechanicalGain]
      ring

theorem temperature_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.temperature - candidate.temperature‖ ≤ temperatureRadius certificate := by
  have thermal := thermal_error_inequality certificate
  have mechanical := mechanical_error_inequality certificate
  have scaled := mul_le_mul_of_nonneg_left mechanical (thermalGain_nonnegative certificate)
  have combined : ‖solution.temperature - candidate.temperature‖ ≤
      thermalBase certificate + thermalGain certificate * mechanicalBase certificate +
        couplingGain certificate * ‖solution.temperature - candidate.temperature‖ := by
    calc
      ‖solution.temperature - candidate.temperature‖
          ≤ thermalBase certificate + thermalGain certificate *
            ‖solution.displacement - candidate.displacement‖ := thermal
      _ ≤ thermalBase certificate + thermalGain certificate *
            (mechanicalBase certificate + mechanicalGain certificate *
              ‖solution.temperature - candidate.temperature‖) := add_le_add_left scaled _
      _ = thermalBase certificate + thermalGain certificate * mechanicalBase certificate +
            couplingGain certificate * ‖solution.temperature - candidate.temperature‖ := by
        rw [couplingGain]
        ring
  rw [temperatureRadius]
  apply (le_div_iff₀ (sub_pos.mpr certificate.small_gain)).2
  change _ * (1 - couplingGain certificate) ≤ _
  nlinarith [combined]

theorem displacement_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.displacement - candidate.displacement‖ ≤ displacementRadius certificate := by
  have thermal := thermal_error_inequality certificate
  have mechanical := mechanical_error_inequality certificate
  have scaled := mul_le_mul_of_nonneg_left thermal (mechanicalGain_nonnegative certificate)
  have combined : ‖solution.displacement - candidate.displacement‖ ≤
      mechanicalBase certificate + mechanicalGain certificate * thermalBase certificate +
        couplingGain certificate * ‖solution.displacement - candidate.displacement‖ := by
    calc
      ‖solution.displacement - candidate.displacement‖
          ≤ mechanicalBase certificate + mechanicalGain certificate *
            ‖solution.temperature - candidate.temperature‖ := mechanical
      _ ≤ mechanicalBase certificate + mechanicalGain certificate *
            (thermalBase certificate + thermalGain certificate *
              ‖solution.displacement - candidate.displacement‖) := add_le_add_left scaled _
      _ = mechanicalBase certificate + mechanicalGain certificate * thermalBase certificate +
            couplingGain certificate * ‖solution.displacement - candidate.displacement‖ := by
        rw [couplingGain]
        ring
  rw [displacementRadius]
  apply (le_div_iff₀ (sub_pos.mpr certificate.small_gain)).2
  change _ * (1 - couplingGain certificate) ≤ _
  nlinarith [combined]

theorem interface_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖ ≤
      interfaceRadius certificate := by
  calc
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖
        ≤ certificate.interfaceResidual + certificate.transferNorm *
          ‖solution.temperature - candidate.temperature‖ := interface_error_inequality certificate
    _ ≤ certificate.interfaceResidual + certificate.transferNorm * temperatureRadius certificate :=
      add_le_add_left (mul_le_mul_of_nonneg_left (temperature_sound certificate)
        certificate.transferNorm_nonnegative) _
    _ = interfaceRadius certificate := rfl

theorem sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.temperature - candidate.temperature‖ ≤ temperatureRadius certificate ∧
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖ ≤ interfaceRadius certificate ∧
    ‖solution.displacement - candidate.displacement‖ ≤ displacementRadius certificate :=
  ⟨temperature_sound certificate, interface_sound certificate, displacement_sound certificate⟩

#print axioms temperature_sound
#print axioms interface_sound
#print axioms displacement_sound
#print axioms sound

end Certificate
end SciCert.Coupling.TwoWayThermoelastic
