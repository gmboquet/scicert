import Mathlib.Tactic

/-! Small-gain closure of two abstract energy-error inequalities.
The computational certificate supplies the frozen-source residuals and bounds
for transporting each cross-field source in the corresponding energy norm. -/
namespace SciCert.Continuum.CoupledEnergy

variable {Θ U : Type*}
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable [NormedAddCommGroup U] [NormedSpace ℝ U]

structure Certificate (Θ U : Type*)
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U] where
  temperatureError : Θ
  displacementError : U
  thermalResidual : ℝ
  mechanicalBase : ℝ
  feedbackGain : ℝ
  loadGain : ℝ
  thermalResidual_nonnegative : 0 ≤ thermalResidual
  mechanicalBase_nonnegative : 0 ≤ mechanicalBase
  feedbackGain_nonnegative : 0 ≤ feedbackGain
  loadGain_nonnegative : 0 ≤ loadGain
  thermal_error : ‖temperatureError‖ ≤ thermalResidual + feedbackGain * ‖displacementError‖
  mechanical_error : ‖displacementError‖ ≤ mechanicalBase + loadGain * ‖temperatureError‖
  small_gain : feedbackGain * loadGain < 1

namespace Certificate

noncomputable def couplingGain {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) : ℝ :=
  certificate.feedbackGain * certificate.loadGain

noncomputable def temperatureRadius {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) : ℝ :=
  (certificate.thermalResidual + certificate.feedbackGain * certificate.mechanicalBase) /
    (1 - couplingGain certificate)

noncomputable def displacementRadius {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) : ℝ :=
  (certificate.mechanicalBase + certificate.loadGain * certificate.thermalResidual) /
    (1 - couplingGain certificate)

noncomputable def combinedRadius {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) : ℝ :=
  temperatureRadius certificate + displacementRadius certificate

theorem temperature_sound {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) :
    ‖certificate.temperatureError‖ ≤ temperatureRadius certificate := by
  have scaled := mul_le_mul_of_nonneg_left certificate.mechanical_error
    certificate.feedbackGain_nonnegative
  have combined : ‖certificate.temperatureError‖ ≤
      certificate.thermalResidual + certificate.feedbackGain * certificate.mechanicalBase +
        couplingGain certificate * ‖certificate.temperatureError‖ := by
    calc
      ‖certificate.temperatureError‖ ≤ certificate.thermalResidual +
          certificate.feedbackGain * ‖certificate.displacementError‖ := certificate.thermal_error
      _ ≤ certificate.thermalResidual + certificate.feedbackGain *
          (certificate.mechanicalBase + certificate.loadGain * ‖certificate.temperatureError‖) :=
        add_le_add_left scaled _
      _ = certificate.thermalResidual + certificate.feedbackGain * certificate.mechanicalBase +
          couplingGain certificate * ‖certificate.temperatureError‖ := by
        rw [couplingGain]
        ring
  rw [temperatureRadius]
  apply (le_div_iff₀ (sub_pos.mpr certificate.small_gain)).2
  change _ * (1 - couplingGain certificate) ≤ _
  nlinarith [combined]

theorem displacement_sound {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) :
    ‖certificate.displacementError‖ ≤ displacementRadius certificate := by
  have scaled := mul_le_mul_of_nonneg_left certificate.thermal_error
    certificate.loadGain_nonnegative
  have combined : ‖certificate.displacementError‖ ≤
      certificate.mechanicalBase + certificate.loadGain * certificate.thermalResidual +
        couplingGain certificate * ‖certificate.displacementError‖ := by
    calc
      ‖certificate.displacementError‖ ≤ certificate.mechanicalBase +
          certificate.loadGain * ‖certificate.temperatureError‖ := certificate.mechanical_error
      _ ≤ certificate.mechanicalBase + certificate.loadGain *
          (certificate.thermalResidual + certificate.feedbackGain * ‖certificate.displacementError‖) :=
        add_le_add_left scaled _
      _ = certificate.mechanicalBase + certificate.loadGain * certificate.thermalResidual +
          couplingGain certificate * ‖certificate.displacementError‖ := by
        rw [couplingGain]
        ring
  rw [displacementRadius]
  apply (le_div_iff₀ (sub_pos.mpr certificate.small_gain)).2
  change _ * (1 - couplingGain certificate) ≤ _
  nlinarith [combined]

theorem combined_sound {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) :
    ‖certificate.temperatureError‖ + ‖certificate.displacementError‖ ≤ combinedRadius certificate := by
  exact add_le_add (temperature_sound certificate) (displacement_sound certificate)

theorem sound {Θ U : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (certificate : Certificate Θ U) :
    ‖certificate.temperatureError‖ ≤ temperatureRadius certificate ∧
    ‖certificate.displacementError‖ ≤ displacementRadius certificate ∧
    ‖certificate.temperatureError‖ + ‖certificate.displacementError‖ ≤ combinedRadius certificate :=
  ⟨temperature_sound certificate, displacement_sound certificate, combined_sound certificate⟩

#print axioms sound

end Certificate
end SciCert.Continuum.CoupledEnergy
