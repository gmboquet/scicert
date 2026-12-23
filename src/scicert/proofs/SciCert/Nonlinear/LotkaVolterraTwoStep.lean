import SciCert.Nonlinear.LotkaVolterraDefect
import SciCert.Nonlinear.LotkaVolterraGronwall

set_option maxHeartbeats 4000000

namespace SciCert.Nonlinear

/-- The exact second RK2 midpoint, computed from the retained first next state. -/
def lotkaVolterraTwoMidpoint : Fin 2 → ℚ :=
  ![44240700801 / 81920000000, 38089027199 / 81920000000]

/-- The exact state after the second retained RK2 step. -/
def lotkaVolterraTwoNext : Fin 2 → ℚ :=
  ![37256201209505809913601 / 67108864000000000000000,
    30524380051970030086399 / 67108864000000000000000]

theorem vector_quadratic_lotka_volterra_second_residuals :
    vectorQuadraticMidpointResidual lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000] (1 / 10) = 0 ∧
    vectorQuadraticNextResidual lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      ![37256201209505809913601 / 67108864000000000000000,
        30524380051970030086399 / 67108864000000000000000] (1 / 10) = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [vectorQuadraticMidpointResidual, vectorQuadraticNextResidual,
      lotkaVolterraField]

noncomputable def lotkaVolterraTwo00Defect : ℝ :=
  quadraticStageDefectBound (924092801 / 1129020801) (1247279 / 13408400) 0
    (33681 / 64000) (44240700801 / 81920000000) (1 / 20)

noncomputable def lotkaVolterraTwo01Defect : ℝ :=
  quadraticStageDefectBound
    (226050343150256637867 / 338073037775536637867)
    (3352301181176730910479 / 19272000015707085440000) 0
    (44240700801 / 81920000000)
    (37256201209505809913601 / 67108864000000000000000) (1 / 20)

noncomputable def lotkaVolterraTwo10Defect : ℝ :=
  quadraticStageDefectBound (-924092801 / 1129020801)
    (779235836801 / 451608320400) (-27853728993679 / 68651008000000)
    (33681 / 64000) (44240700801 / 81920000000) (1 / 20)

noncomputable def lotkaVolterraTwo11Defect : ℝ :=
  quadraticStageDefectBound
    (-226050343150256637867 / 338073037775536637867)
    (323402678431436538537812267 / 216366744176343448234880000)
    (-16251787329831981907128274110941992079 /
      50520391721175182055833600000000000000)
    (44240700801 / 81920000000)
    (37256201209505809913601 / 67108864000000000000000) (1 / 20)

noncomputable def lotkaVolterraTwoActualDefect : ℝ :=
  max (max lotkaVolterraTwo00Defect lotkaVolterraTwo01Defect)
    (max lotkaVolterraTwo10Defect lotkaVolterraTwo11Defect)

/-- The second-stage scalar reductions preserve the coupled interpolants and
component derivatives for every normalized time. -/
theorem lotka_volterra_two_00_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      (1 / 20) tau 0 =
    quadraticStageDefect (924092801 / 1129020801) (1247279 / 13408400) 0
      (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_two_01_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      ![37256201209505809913601 / 67108864000000000000000,
        30524380051970030086399 / 67108864000000000000000]
      (1 / 20) tau 0 =
    quadraticStageDefect
      (226050343150256637867 / 338073037775536637867)
      (3352301181176730910479 / 19272000015707085440000) 0
      (44240700801 / 81920000000)
      (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_two_10_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![33681 / 64000, 30479 / 64000]
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      (1 / 20) tau 1 =
    quadraticStageDefect (-924092801 / 1129020801)
      (779235836801 / 451608320400) (-27853728993679 / 68651008000000)
      (33681 / 64000) (44240700801 / 81920000000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_two_11_residual (tau : ℝ) :
    vectorQuadraticStageDefect lotkaVolterraField
      ![44240700801 / 81920000000, 38089027199 / 81920000000]
      ![37256201209505809913601 / 67108864000000000000000,
        30524380051970030086399 / 67108864000000000000000]
      (1 / 20) tau 1 =
    quadraticStageDefect
      (-226050343150256637867 / 338073037775536637867)
      (323402678431436538537812267 / 216366744176343448234880000)
      (-16251787329831981907128274110941992079 /
        50520391721175182055833600000000000000)
      (44240700801 / 81920000000)
      (37256201209505809913601 / 67108864000000000000000) (1 / 20) tau := by
  norm_num [vectorQuadraticStageDefect, quadraticStageDefect, quadraticField,
    stageInterpolant, lotkaVolterraField]
  ring

theorem lotka_volterra_two_00_defect :
    lotkaVolterraTwo00Defect = 89325273147409913601 / 6710886400000000000000 := by
  norm_num [lotkaVolterraTwo00Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_two_01_defect :
    lotkaVolterraTwo01Defect = 89325273147409913601 / 6710886400000000000000 := by
  norm_num [lotkaVolterraTwo01Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_two_10_defect :
    lotkaVolterraTwo10Defect = 78865793128430086399 / 6710886400000000000000 := by
  norm_num [lotkaVolterraTwo10Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_two_11_defect :
    lotkaVolterraTwo11Defect = 78865793128430086399 / 6710886400000000000000 := by
  norm_num [lotkaVolterraTwo11Defect, quadraticStageDefectBound,
    quadraticStageCriticalTau, quadraticStageDefect, quadraticField, stageInterpolant]

theorem lotka_volterra_two_actual_defect :
    lotkaVolterraTwoActualDefect = 89325273147409913601 / 6710886400000000000000 := by
  rw [lotkaVolterraTwoActualDefect, lotka_volterra_two_00_defect,
    lotka_volterra_two_01_defect, lotka_volterra_two_10_defect,
    lotka_volterra_two_11_defect]
  norm_num

/-- Accumulated rational growth and error after two equal steps. -/
def lotkaVolterraTwoStepGrowth : ℚ := lotkaVolterraGrowth * lotkaVolterraGrowth

def lotkaVolterraTwoStepTrajectoryError : ℚ :=
  lotkaVolterraTrajectoryError * lotkaVolterraGrowth + (lotkaVolterraGrowth - 1) / 3

theorem lotka_volterra_two_step_growth_cast :
    (lotkaVolterraTwoStepGrowth : ℝ) =
      (lotkaVolterraGrowth : ℝ) * (lotkaVolterraGrowth : ℝ) := by
  simp [lotkaVolterraTwoStepGrowth]

theorem lotka_volterra_two_step_growth_le_four : lotkaVolterraTwoStepGrowth ≤ 4 := by
  decide +kernel

theorem lotka_volterra_two_step_trajectory_error_le_one :
    lotkaVolterraTwoStepTrajectoryError ≤ 1 := by
  decide +kernel

theorem lotka_volterra_two_step_trajectory_error_cast :
    (lotkaVolterraTwoStepTrajectoryError : ℝ) =
      gronwallStep (lotkaVolterraTrajectoryError : ℝ) 1 lotkaVolterraGrowth 3 0 := by
  simp [lotkaVolterraTwoStepTrajectoryError, gronwallStep, lotkaVolterraTrajectoryError]

#print axioms vector_quadratic_lotka_volterra_second_residuals
#print axioms lotka_volterra_two_00_residual
#print axioms lotka_volterra_two_01_residual
#print axioms lotka_volterra_two_10_residual
#print axioms lotka_volterra_two_11_residual
#print axioms lotka_volterra_two_00_defect
#print axioms lotka_volterra_two_01_defect
#print axioms lotka_volterra_two_10_defect
#print axioms lotka_volterra_two_11_defect
#print axioms lotka_volterra_two_actual_defect
#print axioms lotka_volterra_two_step_growth_cast
#print axioms lotka_volterra_two_step_growth_le_four
#print axioms lotka_volterra_two_step_trajectory_error_le_one
#print axioms lotka_volterra_two_step_trajectory_error_cast

end SciCert.Nonlinear
