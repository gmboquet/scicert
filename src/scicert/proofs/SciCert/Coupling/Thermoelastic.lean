import Mathlib.Tactic

/-! A-posteriori error transport for a steady, one-way coupled thermoelastic
weak system.  The exact solution satisfies

  A_T T = f_T,  tau = I T,  A_U U = f_U + C tau.

A submitted candidate supplies temperature, interface temperature and
displacement independently.  Thermal, interface and mechanical residuals all
enter the final bound.  No producer convergence flag or exact-solution witness
is used. -/
namespace SciCert.Coupling.Thermoelastic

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
  thermalRhs : Θ
  mechanicalRhs : U

structure Solution {Θ U I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    (problem : Problem Θ U I) where
  temperature : Θ
  displacement : U
  thermal : problem.thermal temperature = problem.thermalRhs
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
  thermalResidual : ℝ
  interfaceResidual : ℝ
  mechanicalResidual : ℝ
  thermalStability_positive : 0 < thermalStability
  mechanicalStability_positive : 0 < mechanicalStability
  transferNorm_nonnegative : 0 ≤ transferNorm
  loadNorm_nonnegative : 0 ≤ loadNorm
  thermal_stable : ∀ v, thermalStability * ‖v‖ ≤ ‖problem.thermal v‖
  mechanical_stable : ∀ v, mechanicalStability * ‖v‖ ≤ ‖problem.mechanical v‖
  transfer_bounded : ∀ v, ‖problem.transfer v‖ ≤ transferNorm * ‖v‖
  load_bounded : ∀ v, ‖problem.thermalLoad v‖ ≤ loadNorm * ‖v‖
  thermal_residual : ‖problem.thermalRhs - problem.thermal candidate.temperature‖ ≤ thermalResidual
  interface_residual : ‖problem.transfer candidate.temperature - candidate.interfaceTemperature‖ ≤ interfaceResidual
  mechanical_residual : ‖problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
    problem.mechanical candidate.displacement‖ ≤ mechanicalResidual

namespace Certificate

noncomputable def temperatureRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.thermalResidual / certificate.thermalStability

noncomputable def interfaceRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  certificate.interfaceResidual + certificate.transferNorm * temperatureRadius certificate

noncomputable def displacementRadius {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) : ℝ :=
  (certificate.mechanicalResidual + certificate.loadNorm * interfaceRadius certificate) /
    certificate.mechanicalStability

theorem temperature_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.temperature - candidate.temperature‖ ≤ temperatureRadius certificate := by
  have stable := certificate.thermal_stable (solution.temperature - candidate.temperature)
  rw [map_sub, solution.thermal] at stable
  exact (le_div_iff₀ certificate.thermalStability_positive).2
    (by simpa [mul_comm] using stable.trans certificate.thermal_residual)

theorem interface_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖ ≤ interfaceRadius certificate := by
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
    _ ≤ certificate.interfaceResidual +
          certificate.transferNorm * ‖solution.temperature - candidate.temperature‖ :=
      add_le_add certificate.interface_residual (certificate.transfer_bounded _)
    _ ≤ certificate.interfaceResidual + certificate.transferNorm * temperatureRadius certificate :=
      add_le_add_left (mul_le_mul_of_nonneg_left (temperature_sound certificate)
        certificate.transferNorm_nonnegative) _
    _ = interfaceRadius certificate := rfl

theorem displacement_sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.displacement - candidate.displacement‖ ≤ displacementRadius certificate := by
  have stable := certificate.mechanical_stable (solution.displacement - candidate.displacement)
  have split : problem.mechanical (solution.displacement - candidate.displacement) =
      (problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
        problem.mechanical candidate.displacement) +
        problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature) := by
    rw [map_sub, solution.mechanical, map_sub]
    abel
  rw [split] at stable
  have transported : ‖problem.thermalLoad (problem.transfer solution.temperature -
      candidate.interfaceTemperature)‖ ≤ certificate.loadNorm * interfaceRadius certificate :=
    (certificate.load_bounded _).trans (mul_le_mul_of_nonneg_left
      (interface_sound certificate) certificate.loadNorm_nonnegative)
  have bound : certificate.mechanicalStability * ‖solution.displacement - candidate.displacement‖ ≤
      certificate.mechanicalResidual + certificate.loadNorm * interfaceRadius certificate := by
    calc
      certificate.mechanicalStability * ‖solution.displacement - candidate.displacement‖
          ≤ ‖(problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
            problem.mechanical candidate.displacement) +
            problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature)‖ := stable
      _ ≤ ‖problem.mechanicalRhs + problem.thermalLoad candidate.interfaceTemperature -
            problem.mechanical candidate.displacement‖ +
          ‖problem.thermalLoad (problem.transfer solution.temperature - candidate.interfaceTemperature)‖ :=
        norm_add_le _ _
      _ ≤ certificate.mechanicalResidual + certificate.loadNorm * interfaceRadius certificate :=
        add_le_add certificate.mechanical_residual transported
  exact (le_div_iff₀ certificate.mechanicalStability_positive).2
    (by simpa [displacementRadius, mul_comm] using bound)

theorem sound {problem : Problem Θ U I} {solution : Solution problem}
    {candidate : Candidate Θ U I} (certificate : Certificate problem solution candidate) :
    ‖solution.temperature - candidate.temperature‖ ≤ temperatureRadius certificate ∧
    ‖problem.transfer solution.temperature - candidate.interfaceTemperature‖ ≤ interfaceRadius certificate ∧
    ‖solution.displacement - candidate.displacement‖ ≤ displacementRadius certificate :=
  ⟨temperature_sound certificate, interface_sound certificate, displacement_sound certificate⟩

/-- The one-way block-triangular system has exactly one compatible solution when
both original subsystem operators are bijective.  Interface compatibility is
part of the solution, not an optional producer diagnostic. -/
theorem unique_solution (problem : Problem Θ U I)
    (thermal_bijective : Function.Bijective problem.thermal)
    (mechanical_bijective : Function.Bijective problem.mechanical) :
    ∃! pair : Θ × U, problem.thermal pair.1 = problem.thermalRhs ∧
      problem.mechanical pair.2 = problem.mechanicalRhs + problem.thermalLoad (problem.transfer pair.1) := by
  obtain ⟨temperature, thermal_solution⟩ := thermal_bijective.2 problem.thermalRhs
  obtain ⟨displacement, mechanical_solution⟩ := mechanical_bijective.2
    (problem.mechanicalRhs + problem.thermalLoad (problem.transfer temperature))
  refine ⟨(temperature, displacement), ⟨thermal_solution, mechanical_solution⟩, ?_⟩
  intro pair compatible
  have same_temperature : pair.1 = temperature :=
    thermal_bijective.1 (compatible.1.trans thermal_solution.symm)
  apply Prod.ext
  · exact same_temperature
  · apply mechanical_bijective.1
    rw [compatible.2, mechanical_solution, same_temperature]

#print axioms temperature_sound
#print axioms interface_sound
#print axioms displacement_sound
#print axioms sound
#print axioms unique_solution

end Certificate
end SciCert.Coupling.Thermoelastic
