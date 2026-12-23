import SciCert.Dynamics.AffineMultirateTwoStepSource

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! Exact forcing transport and affine output semantics for one retained forced
history. The embedded stage equations and defects reuse `AffineMultirateSource`;
this module adds no general solver or arbitrary-history semantics. -/
namespace SciCert.Dynamics.ForcedMultirate

open SciCert.Nonlinear

structure OutputValue where
  center : ℚ
  lower : ℚ
  upper : ℚ
  radius : ℚ
  deriving DecidableEq

structure OutputRow where
  first : OutputValue
  second : OutputValue
  deriving DecidableEq

structure Claim where
  dynamics : AffineMultirateSource.Claim
  forcingError : ℚ
  totalError : ℚ
  initial : OutputRow
  middle : OutputRow
  final : OutputRow
  maxOutputRadius : ℚ
  outputTolerance : ℚ
  deriving DecidableEq

/-- One-stage additive forcing radius transported by integrated growth. -/
def forcingError : ℚ :=
  (1 / 1000) * ((SciCert.Nonlinear.affineMultirateGrowth - 1) / (9 / 4))

/-- The forcing contribution is added to, not substituted for, numerical error. -/
def totalError : ℚ := SciCert.Nonlinear.affineMultirateTrajectoryError + forcingError

def outputValue (center radius : ℚ) : OutputValue :=
  ⟨center, center - radius, center + radius, radius⟩

def initialOutput : OutputRow :=
  ⟨outputValue (1 / 10) 0, outputValue (-1 / 5) 0⟩

def middleOutput : OutputRow :=
  ⟨outputValue (279 / 640) ((3 / 2) * totalError),
    outputValue (-367 / 2560) ((5 / 4) * totalError)⟩

def finalOutput : OutputRow :=
  ⟨outputValue (237 / 320) ((3 / 2) * totalError),
    outputValue (-191 / 1280) ((5 / 4) * totalError)⟩

def rowMaximum (row : OutputRow) : ℚ := max row.first.radius row.second.radius

def maxOutputRadius : ℚ :=
  max (rowMaximum initialOutput) (max (rowMaximum middleOutput) (rowMaximum finalOutput))

def expectedClaim (dynamics : AffineMultirateSource.Claim) : Claim :=
  ⟨dynamics, forcingError, totalError, initialOutput, middleOutput, finalOutput,
    maxOutputRadius, 10⟩

/-- The decoder may propose only the retained values and a valid affine stage. -/
def Valid (claimed : Claim) : Prop :=
  AffineMultirateSource.Valid claimed.dynamics ∧ claimed = expectedClaim claimed.dynamics

instance (claimed : Claim) : Decidable (Valid claimed) := by
  unfold Valid
  infer_instance

def OutputValue.correct (value : OutputValue) (center radius : ℚ) : Prop :=
  value.center = center ∧ value.radius = radius ∧
    value.lower = center - radius ∧ value.upper = center + radius

def OutputRow.correct (row : OutputRow) (firstCenter firstRadius secondCenter secondRadius : ℚ) : Prop :=
  row.first.correct firstCenter firstRadius ∧ row.second.correct secondCenter secondRadius

/-- Exact forced recurrence, all three output rows, nonconstancy, nonvacuity and
frozen half-width tolerance. Lower and upper are interval endpoints, not widths. -/
def Claim.correct (claimed : Claim) : Prop :=
  claimed.dynamics.correct ∧
  claimed.forcingError = SciCert.Dynamics.ForcedMultirate.forcingError ∧
  claimed.totalError = SciCert.Nonlinear.affineMultirateTrajectoryError + claimed.forcingError ∧
  claimed.initial.correct (1 / 10) 0 (-1 / 5) 0 ∧
  claimed.middle.correct (279 / 640) ((3 / 2) * claimed.totalError)
    (-367 / 2560) ((5 / 4) * claimed.totalError) ∧
  claimed.final.correct (237 / 320) ((3 / 2) * claimed.totalError)
    (-191 / 1280) ((5 / 4) * claimed.totalError) ∧
  claimed.maxOutputRadius = max (rowMaximum claimed.initial)
    (max (rowMaximum claimed.middle) (rowMaximum claimed.final)) ∧
  claimed.outputTolerance = 10 ∧
  0 < claimed.maxOutputRadius ∧ claimed.maxOutputRadius ≤ claimed.outputTolerance ∧
  claimed.initial ≠ claimed.final

theorem valid_correct {claimed : Claim} (valid : Valid claimed) : claimed.correct := by
  rcases valid with ⟨dynamics, exact⟩
  rw [exact]
  refine ⟨AffineMultirateSource.valid_correct dynamics, rfl, rfl, ?_, ?_, ?_,
    rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [expectedClaim, initialOutput, OutputRow.correct, OutputValue.correct, outputValue]
  · norm_num [expectedClaim, middleOutput, OutputRow.correct, OutputValue.correct, outputValue]
  · norm_num [expectedClaim, finalOutput, OutputRow.correct, OutputValue.correct, outputValue]
  · have positive : 0 < maxOutputRadius := by decide +kernel
    exact positive
  · have bounded : maxOutputRadius ≤ 10 := by decide +kernel
    exact bounded
  · norm_num [expectedClaim, initialOutput, finalOutput, outputValue]

/-- Semantic negatives remain theorem-level obligations, not trusted test names. -/
theorem changed_forcing_recurrence_rejected :
    forcingError ≠ (2 / 1000) *
      ((SciCert.Nonlinear.affineMultirateGrowth - 1) / (9 / 4)) := by
  decide +kernel

theorem changed_total_recurrence_rejected :
    totalError ≠ SciCert.Nonlinear.affineMultirateTrajectoryError + 2 * forcingError := by
  decide +kernel

theorem changed_output_rejected : middleOutput.first.center ≠ 278 / 640 := by
  norm_num [middleOutput, outputValue]

theorem changed_tolerance_rejected : ¬maxOutputRadius ≤ 1 / 1000 := by
  decide +kernel

/-- The variable-ratio extension carries both forcing recurrences and reuses
exactly the same output interval semantics at the initial, stage-one and final
observation times. -/
structure TwoStepClaim where
  dynamics : AffineMultirateTwoStepSource.Claim
  firstForcingError : ℚ
  forcingError : ℚ
  totalError : ℚ
  initial : OutputRow
  middle : OutputRow
  final : OutputRow
  maxOutputRadius : ℚ
  outputTolerance : ℚ
  deriving DecidableEq

def secondForcingError : ℚ :=
  forcingError * SciCert.Nonlinear.affineMultirateSecondGrowth +
    (1 / 1000) * ((SciCert.Nonlinear.affineMultirateSecondGrowth - 1) / (9 / 4))

def twoStepTotalError : ℚ :=
  SciCert.Nonlinear.affineMultirateTwoStepTrajectoryError + secondForcingError

def twoStepMiddleOutput : OutputRow :=
  ⟨outputValue (237 / 320) ((3 / 2) * totalError),
    outputValue (-191 / 1280) ((5 / 4) * totalError)⟩

def twoStepFinalOutput : OutputRow :=
  ⟨outputValue (35861 / 40960) ((3 / 2) * twoStepTotalError),
    outputValue (-30513 / 163840) ((5 / 4) * twoStepTotalError)⟩

def twoStepMaxOutputRadius : ℚ :=
  max (rowMaximum initialOutput)
    (max (rowMaximum twoStepMiddleOutput) (rowMaximum twoStepFinalOutput))

def expectedTwoStepClaim (dynamics : AffineMultirateTwoStepSource.Claim) : TwoStepClaim :=
  ⟨dynamics, forcingError, secondForcingError, twoStepTotalError, initialOutput,
    twoStepMiddleOutput, twoStepFinalOutput, twoStepMaxOutputRadius, 20⟩

def TwoStepValid (claimed : TwoStepClaim) : Prop :=
  AffineMultirateTwoStepSource.Valid claimed.dynamics ∧
    claimed = expectedTwoStepClaim claimed.dynamics

instance (claimed : TwoStepClaim) : Decidable (TwoStepValid claimed) := by
  unfold TwoStepValid
  infer_instance

def TwoStepClaim.correct (claimed : TwoStepClaim) : Prop :=
  claimed.dynamics.correct ∧
  claimed.firstForcingError = SciCert.Dynamics.ForcedMultirate.forcingError ∧
  claimed.forcingError = claimed.firstForcingError *
      SciCert.Nonlinear.affineMultirateSecondGrowth +
    (1 / 1000) * ((SciCert.Nonlinear.affineMultirateSecondGrowth - 1) / (9 / 4)) ∧
  claimed.totalError = SciCert.Nonlinear.affineMultirateTwoStepTrajectoryError +
    claimed.forcingError ∧
  claimed.initial.correct (1 / 10) 0 (-1 / 5) 0 ∧
  claimed.middle.correct (237 / 320)
    ((3 / 2) * SciCert.Dynamics.ForcedMultirate.totalError)
    (-191 / 1280) ((5 / 4) * SciCert.Dynamics.ForcedMultirate.totalError) ∧
  claimed.final.correct (35861 / 40960) ((3 / 2) * claimed.totalError)
    (-30513 / 163840) ((5 / 4) * claimed.totalError) ∧
  claimed.maxOutputRadius = max (rowMaximum claimed.initial)
    (max (rowMaximum claimed.middle) (rowMaximum claimed.final)) ∧
  claimed.outputTolerance = 20 ∧
  0 < claimed.maxOutputRadius ∧ claimed.maxOutputRadius ≤ claimed.outputTolerance ∧
  claimed.initial ≠ claimed.final

theorem two_step_valid_correct {claimed : TwoStepClaim}
    (valid : TwoStepValid claimed) : claimed.correct := by
  rcases valid with ⟨dynamics, exact⟩
  rw [exact]
  refine ⟨AffineMultirateTwoStepSource.valid_correct dynamics, rfl, rfl, rfl,
    ?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [expectedTwoStepClaim, initialOutput, OutputRow.correct,
      OutputValue.correct, outputValue]
  · norm_num [expectedTwoStepClaim, twoStepMiddleOutput, OutputRow.correct,
      OutputValue.correct, outputValue]
  · norm_num [expectedTwoStepClaim, twoStepFinalOutput, OutputRow.correct,
      OutputValue.correct, outputValue]
  · have positive : 0 < twoStepMaxOutputRadius := by decide +kernel
    exact positive
  · have bounded : twoStepMaxOutputRadius ≤ 20 := by decide +kernel
    exact bounded
  · norm_num [expectedTwoStepClaim, initialOutput, twoStepFinalOutput, outputValue]

theorem changed_second_forcing_recurrence_rejected :
    secondForcingError ≠ forcingError * SciCert.Nonlinear.affineMultirateSecondGrowth +
      (2 / 1000) * ((SciCert.Nonlinear.affineMultirateSecondGrowth - 1) / (9 / 4)) := by
  decide +kernel

theorem changed_two_step_total_recurrence_rejected :
    twoStepTotalError ≠ SciCert.Nonlinear.affineMultirateTwoStepTrajectoryError +
      2 * secondForcingError := by
  decide +kernel

theorem changed_two_step_output_rejected :
    twoStepFinalOutput.first.center ≠ 35860 / 40960 := by
  norm_num [twoStepFinalOutput, outputValue]

theorem changed_two_step_tolerance_rejected : ¬twoStepMaxOutputRadius ≤ 1 / 1000 := by
  decide +kernel

#print axioms two_step_valid_correct
#print axioms changed_second_forcing_recurrence_rejected
#print axioms changed_two_step_total_recurrence_rejected
#print axioms changed_two_step_output_rejected
#print axioms changed_two_step_tolerance_rejected
#print axioms valid_correct
#print axioms changed_forcing_recurrence_rejected
#print axioms changed_total_recurrence_rejected
#print axioms changed_output_rejected
#print axioms changed_tolerance_rejected

end SciCert.Dynamics.ForcedMultirate
