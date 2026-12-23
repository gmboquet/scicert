import SciCert.Nonlinear.VectorQuadraticMidpoint

set_option maxHeartbeats 800000

namespace SciCert.Nonlinear

/-- Each coupled component restricted to a linear half-stage is a scalar
quadratic residual. These are the exact scalar coefficients for the retained
Lotka--Volterra RK2 fixture, including the mixed terms. -/
noncomputable def lotkaVolterra00Defect : ℝ :=
  quadraticStageDefectBound 1 0 0
    (1 / 2) (41 / 80) (1 / 20)

noncomputable def lotkaVolterra01Defect : ℝ :=
  quadraticStageDefectBound (721 / 881) (82 / 881) 0
    (41 / 80) (33681 / 64000) (1 / 20)

noncomputable def lotkaVolterra10Defect : ℝ :=
  quadraticStageDefectBound (-1) 0 0
    (1 / 2) (39 / 80) (1 / 20)

noncomputable def lotkaVolterra11Defect : ℝ :=
  quadraticStageDefectBound (-721 / 881) (1520 / 881) (-572719 / 1409600)
    (41 / 80) (33681 / 64000) (1 / 20)

/-- Each scalar reduction is exactly the corresponding component of the coupled
vector residual, for every normalized time. This rules out merely matching an
endpoint value with an unrelated scalar polynomial. -/
theorem lotka_volterra_00_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 20) tau 0 =
    quadraticStageDefect 1 0 0 (1 / 2) (41 / 80) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_01_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000] (1 / 20) tau 0 =
    quadraticStageDefect (721 / 881) (82 / 881) 0
      (41 / 80) (33681 / 64000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_10_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      (fun _ => 1 / 2) ![41 / 80, 39 / 80] (1 / 20) tau 1 =
    quadraticStageDefect (-1) 0 0 (1 / 2) (39 / 80) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_11_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![41 / 80, 39 / 80] ![33681 / 64000, 30479 / 64000] (1 / 20) tau 1 =
    quadraticStageDefect (-721 / 881) (1520 / 881) (-572719 / 1409600)
      (41 / 80) (33681 / 64000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

/-- Maximum over both components and both half-stages. -/
noncomputable def lotkaVolterraActualDefect : ℝ :=
  max (max lotkaVolterra00Defect lotkaVolterra01Defect)
    (max lotkaVolterra10Defect lotkaVolterra11Defect)

theorem lotka_volterra_00_defect : lotkaVolterra00Defect = 81 / 6400 := by
  norm_num [lotkaVolterra00Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_01_defect : lotkaVolterra01Defect = 81 / 6400 := by
  norm_num [lotkaVolterra01Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_10_defect : lotkaVolterra10Defect = 79 / 6400 := by
  norm_num [lotkaVolterra10Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_11_defect : lotkaVolterra11Defect = 79 / 6400 := by
  norm_num [lotkaVolterra11Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_actual_defect : lotkaVolterraActualDefect = 81 / 6400 := by
  rw [lotkaVolterraActualDefect, lotka_volterra_00_defect, lotka_volterra_01_defect,
    lotka_volterra_10_defect, lotka_volterra_11_defect]
  norm_num

#print axioms lotka_volterra_00_defect
#print axioms lotka_volterra_01_defect
#print axioms lotka_volterra_10_defect
#print axioms lotka_volterra_11_defect
#print axioms lotka_volterra_00_residual
#print axioms lotka_volterra_01_residual
#print axioms lotka_volterra_10_residual
#print axioms lotka_volterra_11_residual
#print axioms lotka_volterra_actual_defect

end SciCert.Nonlinear
