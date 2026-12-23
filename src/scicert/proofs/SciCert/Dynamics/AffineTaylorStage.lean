import SciCert.Dynamics.AffineTaylorDefect
import SciCert.Dynamics.FEMForcingTransfer

/-! Compare the finite Taylor polynomial on one original stage using the same
rational Grönwall bound and forcing premises as the Euler checker. -/
namespace SciCert.Dynamics.AffineTaylorStage

open Set
open SciCert.Dynamics.AffineTaylorDefect SciCert.Dynamics.ForcedMultirateHistory
open SciCert.Dynamics.FEMForcingTransfer SciCert.Nonlinear

noncomputable def candidate (s : Stage) (c : ℕ → Point) (degree : Nat) (t : ℝ) : RealPoint :=
  polynomial (fun k => (c k).real) degree (t - (s.start : ℝ))

private theorem candidate_deriv (m : Model) (s : Stage) (slow : Bool) (c : ℕ → Point)
    (degree : Nat) (positive : 0 < degree) (checked : Recurrence m slow (m.nominalOffset slow) c degree)
    (t : ℝ) : HasDerivAt (candidate s c degree)
      (m.field (candidate s c degree t) - (t - (s.start : ℝ)) ^ degree •
        (rationalLinearPart m (c degree)).real) t := by
  have derivative := decoded_hasDerivAt m slow (m.nominalOffset slow) c degree positive checked
    (t - (s.start : ℝ))
  have shift : HasDerivAt (fun u : ℝ => u - (s.start : ℝ)) 1 t := by
    simpa [id] using (hasDerivAt_id t).sub_const (s.start : ℝ)
  have composed := HasDerivAt.scomp t derivative shift
  cases slow <;> simpa [candidate, Model.forcedField] using composed

private theorem defect_nonnegative (m : Model) (degree : Nat) (terminal : Point) (duration : ℚ)
    (nonnegative : 0 ≤ duration) : 0 ≤ defectBound m degree terminal duration := by
  unfold defectBound
  exact mul_nonneg (le_max_of_le_left (abs_nonneg _)) (pow_nonneg nonnegative _)

/-- The exact decoded Taylor recurrence replaces the Euler defect on this
stage. The original affine forcing image and the solution's stage law are the
same premises as in the checked forced-trajectory route. -/
theorem stage_error (m : Model) (s : Stage) (f : Forcing) (reg : Registration)
    (c : ℕ → Point) (degree growthDegree : Nat) (positive : 0 < degree)
    (checked : Recurrence m reg.slowForcing (m.nominalOffset reg.slowForcing) c degree)
    (duration : 0 ≤ s.finish - s.start)
    (centered : f.lower + f.upper = 2 * m.nominalOffset reg.slowForcing)
    (nonempty : f.lower ≤ f.upper)
    (tail : m.lipschitz * (s.finish - s.start) / ((growthDegree : ℚ) + 2) < 1)
    (solution : ℝ → RealPoint) {lower upper : ℚ} {q : ℝ}
    (q_in : q ∈ Icc (lower : ℝ) (upper : ℝ)) (endpoints : CoversEndpoints reg lower upper f)
    (law : FollowsConstant m reg.slowForcing s solution (reg.transferReal q))
    {incoming time : ℝ} (initial : dist (c 0).real (solution (s.start : ℝ)) ≤ incoming)
    (within : time ∈ Icc (s.start : ℝ) (s.finish : ℝ)) :
    let span := s.finish - s.start
    let growth := rationalExpUpper growthDegree (m.lipschitz * span)
    dist (candidate s c degree time) (solution time) ≤ incoming * (growth : ℝ) +
      ((defectBound m degree (c degree) span + f.radius : ℚ) : ℝ) *
        (integratedGrowth m.lipschitz span growth : ℝ) := by
  let span := s.finish - s.start
  let defect := defectBound m degree (c degree) span
  let fd := fun t => m.field (candidate s c degree t) - (t - (s.start : ℝ)) ^ degree •
    (rationalLinearPart m (c degree)).real
  let gd := fun t => m.forcedField reg.slowForcing (reg.transferReal q) (solution t)
  have span_eq : (s.finish : ℝ) - (s.start : ℝ) = (span : ℝ) := by simp [span]
  have deriv (t : ℝ) : HasDerivAt (candidate s c degree) (fd t) t :=
    candidate_deriv m s reg.slowForcing c degree positive checked t
  have bound : ∀ t ∈ Ico (s.start : ℝ) (s.finish : ℝ),
      dist (fd t) (m.field (candidate s c degree t)) ≤ (defect : ℝ) := by
    intro t ht
    have elapsed : t - (s.start : ℝ) ∈ Icc 0 (span : ℝ) :=
      ⟨sub_nonneg.mpr ht.1, span_eq ▸ sub_le_sub_right ht.2.le _⟩
    obtain ⟨d, hd, hbound⟩ := decoded_defect_bound m reg.slowForcing
      (m.nominalOffset reg.slowForcing) c degree positive checked span elapsed
    have exactDerivative := decoded_hasDerivAt m reg.slowForcing
      (m.nominalOffset reg.slowForcing) c degree positive checked (t - (s.start : ℝ))
    have fd_eq : d = fd t := by
      cases slow : reg.slowForcing <;>
        simpa [fd, candidate, Model.forcedField, slow] using hd.unique exactDerivative
    rw [← fd_eq]
    cases slow : reg.slowForcing <;>
      simpa [defect, candidate, Model.forcedField, slow] using hbound
  have initial_error : dist (candidate s c degree (s.start : ℝ)) (solution (s.start : ℝ)) ≤ incoming := by
    simpa only [candidate, sub_self, polynomial_zero] using initial
  have forcing_in := affine_image_mem q_in endpoints
  have residual_nonnegative : 0 ≤ ((defect : ℝ) + (f.radius : ℝ)) := by
    have defect_ok := defect_nonnegative m degree (c degree) span duration
    have radius_ok : 0 ≤ f.radius := div_nonneg (sub_nonneg.mpr nonempty) (by norm_num)
    exact_mod_cast add_nonneg defect_ok radius_ok
  simpa only [Rat.cast_add] using
    (trajectory_stage_bound growthDegree m.lipschitz span m.lipschitz_nonnegative
      (a := (s.start : ℝ)) (b := (s.finish : ℝ)) (field := fun _ => m.field)
      (candidateDerivative := fd) (solutionDerivative := gd)
      duration span_eq tail (fun _ => m.field_lipschitz)
      (continuous_iff_continuousAt.mpr (fun t => (deriv t).continuousAt)).continuousOn law.1
      (fun t _ => (deriv t).hasDerivWithinAt) law.2 bound
      (fun t _ => f.dist_to_nominal m reg.slowForcing centered (solution t) forcing_in)
      initial_error residual_nonnegative within)

/-- Reuse the exact original-stage checker for the clock, midpoint and growth
conditions. The separately selected Taylor coefficients start at its recorded
incoming point. -/
theorem checked_stage_error (m : Model) (s : Stage) (f : Forcing) (reg : Registration)
    (c : ℕ → Point) (degree growthDegree : Nat) (positive : 0 < degree)
    (checked : Recurrence m reg.slowForcing (m.nominalOffset reg.slowForcing) c degree)
    {previous next : State}
    (originalStage : checkStage m growthDegree reg.slowForcing previous (s,f) = some next)
    (matchingInitial : c 0 = previous.value)
    (solution : ℝ → RealPoint) {lower upper : ℚ} {q : ℝ}
    (q_in : q ∈ Icc (lower : ℝ) (upper : ℝ)) (endpoints : CoversEndpoints reg lower upper f)
    (law : FollowsConstant m reg.slowForcing s solution (reg.transferReal q))
    {incoming time : ℝ} (initial : dist previous.value.real (solution (s.start : ℝ)) ≤ incoming)
    (within : time ∈ Icc (s.start : ℝ) (s.finish : ℝ)) :
    let span := s.finish - s.start
    let growth := rationalExpUpper growthDegree (m.lipschitz * span)
    dist (candidate s c degree time) (solution time) ≤ incoming * (growth : ℝ) +
      ((defectBound m degree (c degree) span + f.radius : ℚ) : ℝ) *
        (integratedGrowth m.lipschitz span growth : ℝ) := by
  obtain ⟨_, _, ⟨⟨_, duration, _⟩, _, _, _, _, ⟨_, nonempty, centered⟩, tail⟩, _⟩ :=
    checkStage_conditions originalStage
  exact stage_error m s f reg c degree growthDegree positive checked duration.le centered nonempty tail
    solution q_in endpoints law (by simpa only [matchingInitial] using initial) within

#print axioms stage_error
#print axioms checked_stage_error

end SciCert.Dynamics.AffineTaylorStage
