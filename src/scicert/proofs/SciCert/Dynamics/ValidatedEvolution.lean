import SciCert.General.SolverCertificates

namespace SciCert.Dynamics

structure Stage (State : Type*) where
  realized : State
  start : ℝ
  finish : ℝ
  ordered : start < finish
  defect : ℝ
  roundoff : ℝ
  defect_nonnegative : 0 ≤ defect
  roundoff_nonnegative : 0 ≤ roundoff

/-- The continuous model and realized stage are source-indexed separately;
acceptance of a nonlinear iteration cannot construct this certificate. -/
structure Evolution (State : Type*) where
  modelDigest : String
  stages : List (Stage State)
  lipschitz : ℝ
  lipschitz_nonnegative : 0 ≤ lipschitz
  local_stable : ∀ stage, stage ∈ stages → lipschitz * (stage.finish - stage.start) < 1

structure NonlinearDomain (State : Type*) where
  domain : State → Prop
  contraction : ℝ
  contraction_nonnegative : 0 ≤ contraction
  contraction_small : contraction < 1
  invariant : ∀ state, domain state → domain state

/-- A single explicit local defect transport. -/
noncomputable def transportedError {State : Type*} (evolution : Evolution State)
    (stage : Stage State) (previous : ℝ) : ℝ :=
  previous + (stage.defect + stage.roundoff) /
    (1 - evolution.lipschitz * (stage.finish - stage.start))

structure Interface (A B : Type*) where
  transport : A → B
  unitEqual : Prop
  dimensionEqual : Prop
  typed : unitEqual ∧ dimensionEqual
  mismatch : ℝ
  mismatch_nonnegative : 0 ≤ mismatch

structure SmallGain where
  gains : List ℝ
  nonnegative : ∀ gain, gain ∈ gains → 0 ≤ gain
  product : ℝ
  product_eq : gains.prod = product
  stable : product < 1

/-- Feedback amplification includes both component errors and every interface
mismatch; the denominator is justified by the small-gain premise. -/
noncomputable def amplifiedError (gain : SmallGain) (componentError interfaceError : ℝ) : ℝ :=
  (componentError + interfaceError) / (1 - gain.product)

theorem interface_error_not_dropped (gain : SmallGain) (componentError interfaceError : ℝ)
    (nonnegative : 0 ≤ componentError) (positive : 0 < interfaceError)
    (product_nonnegative : 0 ≤ gain.product) :
    componentError / (1 - gain.product) < amplifiedError gain componentError interfaceError := by
  unfold amplifiedError
  apply (div_lt_div_iff_of_pos_right (sub_pos.mpr gain.stable)).mpr
  linarith

#print axioms interface_error_not_dropped

end SciCert.Dynamics
