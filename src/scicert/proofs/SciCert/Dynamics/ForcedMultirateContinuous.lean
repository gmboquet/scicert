import SciCert.Dynamics.ForcedMultirateHistory
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxHeartbeats 2000000

/-! Real trajectories associated with the affine microsegments used by the
original-history checker. The registered forcing interval bounds the additive
derivative term of one component. -/
namespace SciCert.Dynamics.ForcedMultirateHistory

open Set

abbrev RealPoint := ℝ × ℝ

noncomputable def Point.real (p : Point) : RealPoint := (p.slow,p.fast)

noncomputable def Rate.evalReal (r : Rate) (own other : ℝ) : ℝ :=
  (r.selfRate : ℝ)*own + (r.otherRate : ℝ)*other + (r.offset : ℝ)

noncomputable def Model.field (m : Model) (p : RealPoint) : RealPoint :=
  (m.slow.evalReal p.1 p.2, m.fast.evalReal p.2 p.1)

noncomputable def Model.forcedField (m : Model) (slowForcing : Bool) (value : ℝ)
    (p : RealPoint) : RealPoint :=
  let base := m.field p
  let shift := value-(m.nominalOffset slowForcing : ℝ)
  if slowForcing then (base.1+shift,base.2) else (base.1,base.2+shift)

theorem Model.lipschitz_nonnegative (m : Model) : 0 ≤ m.lipschitz := by
  unfold Model.lipschitz
  exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_max_left _ _)

private theorem rate_dist_bound (r : Rate) (own other own' other' bound : ℝ)
    (ownError : |own-own'| ≤ bound) (otherError : |other-other'| ≤ bound) :
    |r.evalReal own other - r.evalReal own' other'| ≤
      ((|r.selfRate| + |r.otherRate| : ℚ) : ℝ) * bound := by
  have difference : r.evalReal own other - r.evalReal own' other' =
    (r.selfRate : ℝ)*(own-own') + (r.otherRate : ℝ)*(other-other') := by
    unfold Rate.evalReal
    ring
  rw [difference, Rat.cast_add, Rat.cast_abs, Rat.cast_abs, add_mul]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ownError (abs_nonneg _))
      (mul_le_mul_of_nonneg_left otherError (abs_nonneg _)))

theorem Model.field_lipschitz (m : Model) :
    LipschitzWith ⟨(m.lipschitz : ℝ),by exact_mod_cast m.lipschitz_nonnegative⟩ m.field := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let distance := dist x y
  have slow : |x.1-y.1| ≤ distance := by
    simpa only [distance, Prod.dist_eq, Real.dist_eq] using
      (le_max_left (|x.1-y.1|) (|x.2-y.2|))
  have fast : |x.2-y.2| ≤ distance := by
    simpa only [distance, Prod.dist_eq, Real.dist_eq] using
      (le_max_right (|x.1-y.1|) (|x.2-y.2|))
  have slowRow : ((|m.slow.selfRate| + |m.slow.otherRate| : ℚ) : ℝ) ≤ (m.lipschitz : ℝ) := by
    exact_mod_cast (show |m.slow.selfRate| + |m.slow.otherRate| ≤ m.lipschitz from le_max_left _ _)
  have fastRow : ((|m.fast.selfRate| + |m.fast.otherRate| : ℚ) : ℝ) ≤ (m.lipschitz : ℝ) := by
    exact_mod_cast (show |m.fast.selfRate| + |m.fast.otherRate| ≤ m.lipschitz from le_max_right _ _)
  change dist (m.field x) (m.field y) ≤ (m.lipschitz : ℝ) * distance
  simp only [Model.field, Prod.dist_eq, Real.dist_eq, max_le_iff]
  exact ⟨(rate_dist_bound m.slow _ _ _ _ distance slow fast).trans
      (mul_le_mul_of_nonneg_right slowRow dist_nonneg),
    (rate_dist_bound m.fast _ _ _ _ distance fast slow).trans
      (mul_le_mul_of_nonneg_right fastRow dist_nonneg)⟩

theorem Forcing.dist_to_nominal (f : Forcing) (m : Model) (slowForcing : Bool)
    (centered : f.lower + f.upper = 2*m.nominalOffset slowForcing) (p : RealPoint)
    {value : ℝ} (enclosed : value ∈ Icc (f.lower : ℝ) (f.upper : ℝ)) :
    dist (m.forcedField slowForcing value p) (m.field p) ≤ (f.radius : ℝ) := by
  have midpoint : (f.lower : ℝ) + (f.upper : ℝ) = 2*(m.nominalOffset slowForcing : ℝ) := by
    exact_mod_cast centered
  have deviation : |value-(m.nominalOffset slowForcing : ℝ)| ≤ (f.radius : ℝ) := by
    apply abs_le.mpr
    simp only [Forcing.radius, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat]
    constructor <;> linarith only [midpoint, enclosed.1, enclosed.2]
  have nonnegative : 0 ≤ (f.radius : ℝ) := (abs_nonneg _).trans deviation
  cases slowForcing <;>
    simpa [Model.forcedField, Prod.dist_eq, Real.dist_eq, max_le_iff, nonnegative] using deviation

noncomputable def AffineSegment.realAt (segment : AffineSegment) (time : ℝ) : RealPoint :=
  segment.initial.real + (time-(segment.start : ℝ)) • segment.velocity.real

theorem AffineSegment.realAt_cast (segment : AffineSegment) (time : ℚ) :
    segment.realAt (time : ℝ) = (segment.at time).real := by
  apply Prod.ext <;>
    simp [AffineSegment.realAt, AffineSegment.at, Point.real, smul_eq_mul]

theorem AffineSegment.hasDerivAt (segment : AffineSegment) (time : ℝ) :
    HasDerivAt segment.realAt segment.velocity.real time := by
  have linear : HasDerivAt (fun x : ℝ => (x - (segment.start : ℝ)) • segment.velocity.real)
      segment.velocity.real time := by
    simpa using ((hasDerivAt_id time).sub_const (segment.start : ℝ)).smul_const segment.velocity.real
  exact linear.const_add segment.initial.real

noncomputable def AffineSegment.realResidual (segment : AffineSegment) (m : Model)
    (time : ℝ) : RealPoint := segment.velocity.real - m.field (segment.realAt time)

private theorem AffineSegment.residual_cast (segment : AffineSegment) (m : Model) (time : ℚ) :
    segment.realResidual m (time : ℝ) = (segment.residual m time).real := by
  rw [AffineSegment.realResidual, segment.realAt_cast]
  apply Prod.ext <;>
    simp [Model.field, Rate.evalReal, Rate.eval, AffineSegment.residual, Point.real]

theorem AffineSegment.real_defect_bound {segment : AffineSegment} {m : Model} {radius : ℚ}
    (valid : segment.Valid m radius) {time : ℝ}
    (within : time ∈ Icc (segment.start : ℝ) (segment.finish : ℝ)) :
    dist segment.velocity.real (m.field (segment.realAt time)) ≤ (radius : ℝ) := by
  obtain ⟨ordered,start,finish⟩ := valid
  let duration : ℝ := (segment.finish : ℝ)-(segment.start : ℝ)
  have duration_pos : 0 < duration := sub_pos.mpr (by exact_mod_cast ordered)
  have duration_ne : (segment.finish : ℝ)-(segment.start : ℝ) ≠ 0 := duration_pos.ne'
  let phase := (time-(segment.start : ℝ))/duration
  have phaseRange : 0 ≤ phase ∧ phase ≤ 1 :=
    ⟨div_nonneg (sub_nonneg.mpr within.1) duration_pos.le,
      (div_le_iff₀ duration_pos).mpr (by dsimp [duration]; linarith [within.2])⟩
  have time_eq : affineAt (segment.start : ℝ) (segment.finish : ℝ) phase = time := by
    unfold affineAt phase duration
    field_simp [duration_ne]
    <;> ring
  have startReal :
      |(segment.realResidual m (segment.start : ℝ)).1| ≤ (radius : ℝ) ∧
      |(segment.realResidual m (segment.start : ℝ)).2| ≤ (radius : ℝ) := by
    rw [segment.residual_cast]
    change |((segment.residual m segment.start).slow : ℝ)| ≤ _ ∧
      |((segment.residual m segment.start).fast : ℝ)| ≤ _
    exact ⟨by exact_mod_cast start.1, by exact_mod_cast start.2⟩
  have finishReal :
      |(segment.realResidual m (segment.finish : ℝ)).1| ≤ (radius : ℝ) ∧
      |(segment.realResidual m (segment.finish : ℝ)).2| ≤ (radius : ℝ) := by
    rw [segment.residual_cast]
    change |((segment.residual m segment.finish).slow : ℝ)| ≤ _ ∧
      |((segment.residual m segment.finish).fast : ℝ)| ≤ _
    exact ⟨by exact_mod_cast finish.1, by exact_mod_cast finish.2⟩
  have slow : (segment.realResidual m time).1 =
      affineAt (segment.realResidual m (segment.start : ℝ)).1
        (segment.realResidual m (segment.finish : ℝ)).1 phase := by
    conv_lhs => rw [← time_eq]
    simp only [AffineSegment.realResidual, AffineSegment.realAt, Model.field, Rate.evalReal,
      Point.real, affineAt, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul]
    ring
  have fast : (segment.realResidual m time).2 =
      affineAt (segment.realResidual m (segment.start : ℝ)).2
        (segment.realResidual m (segment.finish : ℝ)).2 phase := by
    conv_lhs => rw [← time_eq]
    simp only [AffineSegment.realResidual, AffineSegment.realAt, Model.field, Rate.evalReal,
      Point.real, affineAt, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  change |(segment.realResidual m time).1| ≤ _ ∧ |(segment.realResidual m time).2| ≤ _
  rw [slow, fast]
  exact ⟨affine_abs_bound startReal.1 finishReal.1 phaseRange,
    affine_abs_bound startReal.2 finishReal.2 phaseRange⟩

/-- Actual Euler microsegment compared to any continuous solution with the
registered additive forcing, at every elapsed time within that segment. -/
theorem AffineSegment.forced_error {segment : AffineSegment} {m : Model} {defect : ℚ}
    (valid : segment.Valid m defect) (f : Forcing) (slowForcing : Bool)
    (centered : f.lower + f.upper = 2*m.nominalOffset slowForcing)
    (solution : ℝ → RealPoint) (forcing : ℝ → ℝ)
    (continuous : ContinuousOn solution (Icc (segment.start : ℝ) (segment.finish : ℝ)))
    (equation : ∀ t ∈ Ico (segment.start : ℝ) (segment.finish : ℝ),
      HasDerivWithinAt solution (m.forcedField slowForcing (forcing t) (solution t)) (Ici t) t)
    (values : ∀ t ∈ Ico (segment.start : ℝ) (segment.finish : ℝ),
      forcing t ∈ Icc (f.lower : ℝ) (f.upper : ℝ))
    {incoming time : ℝ} (initial : dist (segment.realAt (segment.start : ℝ))
      (solution (segment.start : ℝ)) ≤ incoming)
    (within : time ∈ Icc (segment.start : ℝ) (segment.finish : ℝ)) :
    dist (segment.realAt time) (solution time) ≤
      gronwallBound incoming (m.lipschitz : ℝ) ((defect : ℝ)+(f.radius : ℝ))
        (time-(segment.start : ℝ)) :=
  dist_le_of_approx_trajectories_ODE (fun _ => m.field_lipschitz)
    (continuous_iff_continuousAt.mpr (fun t => (segment.hasDerivAt t).continuousAt)).continuousOn
    (fun t _ => (segment.hasDerivAt t).hasDerivWithinAt)
    (fun _ time => segment.real_defect_bound valid ⟨time.1,time.2.le⟩)
    continuous equation (fun t time => f.dist_to_nominal m slowForcing centered _ (values t time))
    initial _ within

private theorem gronwall_compose (incoming lip residual left right : ℝ) :
    gronwallBound (gronwallBound incoming lip residual left) lip residual right =
      gronwallBound incoming lip residual (left+right) := by
  by_cases zero : lip = 0
  · subst lip
    simp only [gronwallBound_K0]
    ring
  · simp only [gronwallBound_of_K_ne_0 zero, mul_add lip, Real.exp_add]
    ring

private theorem path_ordered {m : Model} {defect : ℚ} {segments : List AffineSegment}
    {start finish : ℚ} {initial terminal : Point}
    (geometry : checkSegmentPath segments start initial finish terminal = true)
    (valid : ∀ segment ∈ segments, segment.Valid m defect) : start ≤ finish := by
  induction segments generalizing start initial with
  | nil =>
    have closed : start = finish ∧ initial = terminal := of_decide_eq_true geometry
    exact closed.1.le
  | cons segment tail ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp geometry
    have first : segment.start = start ∧ segment.initial = initial := of_decide_eq_true head
    rw [← first.1]
    exact (valid segment (by simp)).1.le.trans
      (ih rest (fun next member => valid next (List.mem_cons.mpr (Or.inr member))))

/-- The analytical Grönwall flow composes across the exact candidate joints.
The same bound covers each interior observation and the terminal state. -/
theorem path_forced_error {m : Model} {defect : ℚ} (f : Forcing) (slowForcing : Bool)
    (centered : f.lower + f.upper = 2*m.nominalOffset slowForcing)
    (solution : ℝ → RealPoint) (forcing : ℝ → ℝ) {segments : List AffineSegment}
    {start finish : ℚ} {initial terminal : Point} {incoming : ℝ}
    (geometry : checkSegmentPath segments start initial finish terminal = true)
    (valid : ∀ segment ∈ segments, segment.Valid m defect)
    (continuous : ContinuousOn solution (Icc (start : ℝ) (finish : ℝ)))
    (equation : ∀ t ∈ Ico (start : ℝ) (finish : ℝ),
      HasDerivWithinAt solution (m.forcedField slowForcing (forcing t) (solution t)) (Ici t) t)
    (values : ∀ t ∈ Ico (start : ℝ) (finish : ℝ), forcing t ∈ Icc (f.lower : ℝ) (f.upper : ℝ))
    (initial_error : dist initial.real (solution (start : ℝ)) ≤ incoming) :
    dist terminal.real (solution (finish : ℝ)) ≤
        gronwallBound incoming (m.lipschitz : ℝ) ((defect : ℝ)+(f.radius : ℝ)) ((finish : ℝ)-(start : ℝ)) ∧
      ∀ segment ∈ segments, ∀ t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ),
        dist (segment.realAt t) (solution t) ≤
          gronwallBound incoming (m.lipschitz : ℝ) ((defect : ℝ)+(f.radius : ℝ)) (t-(start : ℝ)) := by
  induction segments generalizing start initial incoming with
  | nil =>
    have closed : start = finish ∧ initial = terminal := of_decide_eq_true geometry
    obtain ⟨rfl,rfl⟩ := closed
    constructor
    · simpa only [sub_self, gronwallBound_x0] using initial_error
    · intro segment member
      simp at member
  | cons segment tail ih =>
    obtain ⟨head,rest⟩ := Bool.and_eq_true_iff.mp geometry
    have first : segment.start = start ∧ segment.initial = initial := of_decide_eq_true head
    rcases first with ⟨rfl,rfl⟩
    have localValid := valid segment (by simp)
    have tailValid next (member : next ∈ tail) := valid next (List.mem_cons.mpr (Or.inr member))
    have head_le : (segment.start : ℝ) ≤ (segment.finish : ℝ) := by exact_mod_cast localValid.1.le
    have tail_le : (segment.finish : ℝ) ≤ (finish : ℝ) := by
      exact_mod_cast (path_ordered rest tailValid)
    have localInitial : dist (segment.realAt (segment.start : ℝ)) (solution (segment.start : ℝ)) ≤
        incoming := by simpa only [segment.realAt_cast, segment.at_start] using initial_error
    let residual : ℝ := (defect : ℝ)+(f.radius : ℝ)
    have localBound (t : ℝ) (within : t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ)) :
        dist (segment.realAt t) (solution t) ≤
          gronwallBound incoming (m.lipschitz : ℝ) residual (t-(segment.start : ℝ)) :=
      AffineSegment.forced_error localValid f slowForcing centered solution forcing
        (continuous.mono (Icc_subset_Icc le_rfl tail_le))
        (fun u hu => equation u ⟨hu.1,hu.2.trans_le tail_le⟩)
        (fun u hu => values u ⟨hu.1,hu.2.trans_le tail_le⟩) localInitial within
    let midpointError := gronwallBound incoming (m.lipschitz : ℝ) residual
      ((segment.finish : ℝ)-(segment.start : ℝ))
    have midpoint : dist (segment.at segment.finish).real (solution (segment.finish : ℝ)) ≤
        midpointError := by
      rw [← segment.realAt_cast]
      exact localBound _ ⟨head_le,le_rfl⟩
    obtain ⟨terminalBound,interiorBound⟩ := ih rest tailValid
      (continuous.mono (Icc_subset_Icc head_le le_rfl))
      (fun u hu => equation u ⟨head_le.trans hu.1,hu.2⟩)
      (fun u hu => values u ⟨head_le.trans hu.1,hu.2⟩) midpoint
    have total (t : ℝ) : gronwallBound midpointError (m.lipschitz : ℝ) residual
        (t-(segment.finish : ℝ)) =
        gronwallBound incoming (m.lipschitz : ℝ) residual (t-(segment.start : ℝ)) := by
      dsimp [midpointError]
      rw [gronwall_compose]
      congr 1
      ring
    constructor
    · rw [← total]
      exact terminalBound
    · intro next member t within
      rcases List.mem_cons.mp member with rfl | mem
      · exact localBound t within
      · rw [← total]
        exact interiorBound next mem t within

structure FollowsStage (m : Model) (slowForcing : Bool) (s : Stage) (f : Forcing)
    (solution : ℝ → RealPoint) (forcing : ℝ → ℝ) : Prop where
  continuous : ContinuousOn solution (Icc (s.start : ℝ) (s.finish : ℝ))
  equation : ∀ t ∈ Ico (s.start : ℝ) (s.finish : ℝ),
    HasDerivWithinAt solution (m.forcedField slowForcing (forcing t) (solution t)) (Ici t) t
  enclosure : ∀ t ∈ Ico (s.start : ℝ) (s.finish : ℝ),
    forcing t ∈ Icc (f.lower : ℝ) (f.upper : ℝ)

/-- An accepted macrostep supplies every candidate-side hypothesis of the
real inequality. The incoming bound splits the two errors only in the
recurrence, while their sum bounds the distance to the same solution. -/
theorem checked_stage_encloses {m : Model} {degree : Nat} {slowForcing : Bool}
    {previous next : State} {s : Stage} {f : Forcing} {solution : ℝ → RealPoint} {forcing : ℝ → ℝ}
    (checked : checkStage m degree slowForcing previous (s,f) = some next)
    (law : FollowsStage m slowForcing s f solution forcing)
    (initial : dist previous.value.real (solution (previous.time : ℝ)) ≤ (previous.totalError : ℝ)) :
    dist next.value.real (solution (next.time : ℝ)) ≤ (next.totalError : ℝ) ∧
      ∀ segment ∈ s.segments previous.value, ∀ t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ),
        t ≤ (s.finish : ℝ) → dist (segment.realAt t) (solution t) ≤ (next.totalError : ℝ) := by
  obtain ⟨first,last,conditions,rfl⟩ := checkStage_conditions checked
  obtain ⟨base,_,_,micro,geometry,forcingEvidence,tail⟩ := conditions
  obtain ⟨clock,duration,_,_,_,_,_,_,nonnegativeDefect,nonnegativeRoundoff⟩ := base
  obtain ⟨_,forcingOrder,centered⟩ := forcingEvidence
  have valid : ∀ segment ∈ s.segments previous.value, segment.Valid m s.defect := by
    intro segment member
    unfold Stage.segments at member
    obtain ⟨⟨⟨left,right⟩,i⟩,sample,rfl⟩ := List.mem_map.mp member
    exact checked_micro_valid (List.all_eq_true.mp micro _ sample)
  have initial' : dist previous.value.real (solution (s.start : ℝ)) ≤ (previous.totalError : ℝ) := by
    simpa only [clock] using initial
  obtain ⟨endpoint,interior⟩ := path_forced_error f slowForcing centered solution forcing geometry
    valid law.continuous law.equation law.enclosure initial'
  have nonnegativeIncoming : 0 ≤ (previous.totalError : ℝ) := dist_nonneg.trans initial
  have nonnegativeRadius : 0 ≤ f.radius := div_nonneg (sub_nonneg.mpr forcingOrder) (by norm_num)
  have nonnegativeResidual : 0 ≤ (s.defect : ℝ)+(f.radius : ℝ) := by
    exact_mod_cast add_nonneg nonnegativeDefect nonnegativeRadius
  have roundoff : 0 ≤ (s.roundoff : ℝ) := by exact_mod_cast nonnegativeRoundoff
  let step := s.finish-s.start
  let growth := SciCert.Nonlinear.rationalExpUpper degree (m.lipschitz*step)
  let integral := integratedGrowth m.lipschitz step growth
  have compare (t : ℝ) (inside : t ≤ (s.finish : ℝ)) :
      gronwallBound (previous.totalError : ℝ) (m.lipschitz : ℝ)
        ((s.defect : ℝ)+(f.radius : ℝ)) (t-(s.start : ℝ)) ≤
        ((s.advance m degree previous f last).totalError : ℝ) := by
    have elapsed : t-(s.start : ℝ) ≤ (step : ℝ) := by
      simp only [step, Rat.cast_sub]
      exact sub_le_sub_right inside _
    calc
      _ ≤ (previous.totalError : ℝ)*(growth : ℝ) +
          ((s.defect : ℝ)+(f.radius : ℝ))*(integral : ℝ) :=
        rational_stage_bound degree m.lipschitz step m.lipschitz_nonnegative duration.le
          tail elapsed nonnegativeIncoming nonnegativeResidual
      _ ≤ _ := by
        have exactAdvance : ((s.advance m degree previous f last).totalError : ℝ) =
            (previous.totalError : ℝ)*(growth : ℝ) +
              ((s.defect : ℝ)+(f.radius : ℝ))*(integral : ℝ) + (s.roundoff : ℝ) := by
          simp only [Stage.advance, State.totalError, step, growth, integral, Rat.cast_add, Rat.cast_mul]
          ring
        rw [exactAdvance]
        exact le_add_of_nonneg_right roundoff
  exact ⟨endpoint.trans (compare _ le_rfl),
    fun segment member t within inside => (interior segment member t within).trans (compare t inside)⟩

def TraceStep.Encloses (step : TraceStep) (solution : ℝ → RealPoint) : Prop :=
  dist step.next.value.real (solution (step.next.time : ℝ)) ≤ (step.next.totalError : ℝ) ∧
    ∀ segment ∈ step.stage.segments step.previous.value,
      ∀ t ∈ Icc (segment.start : ℝ) (segment.finish : ℝ),
        t ≤ (step.stage.finish : ℝ) →
          dist (segment.realAt t) (solution t) ≤ (step.next.totalError : ℝ)

/-- All checked stages bound one solution, with its endpoint error carried
into the next stage even when the declared forcing interval changes. -/
theorem checkChain_encloses {m : Model} {degree : Nat} {slowForcing : Bool}
    {initial : State} {stages : List (Stage × Forcing)} {trace : List TraceStep}
    {solution : ℝ → RealPoint} {forcing : ℝ → ℝ}
    (run : checkChain m degree slowForcing initial stages = some trace)
    (laws : ∀ entry ∈ stages, FollowsStage m slowForcing entry.1 entry.2 solution forcing)
    (start : dist initial.value.real (solution (initial.time : ℝ)) ≤ (initial.totalError : ℝ)) :
    ∀ entry ∈ trace, entry.Encloses solution := by
  induction stages generalizing initial trace with
  | nil =>
    have empty : ([] : List TraceStep) = trace := Option.some.inj run
    subst trace
    intro entry member
    simp at member
  | cons head tail ih =>
    rcases head with ⟨stage,interval⟩
    cases accepted : checkStage m degree slowForcing initial (stage,interval) with
    | none => simp [checkChain, accepted] at run
    | some reached =>
      cases continued : checkChain m degree slowForcing reached tail with
      | none => simp [checkChain, accepted, continued] at run
      | some remaining =>
        let first : TraceStep := ⟨initial,stage,interval,reached⟩
        have trace_eq : first::remaining = trace := by
          simpa [checkChain, accepted, continued, first] using run
        subst trace
        have firstBounds : first.Encloses solution :=
          checked_stage_encloses accepted (laws (stage,interval) (by simp)) start
        intro entry member
        rcases List.mem_cons.mp member with rfl | mem
        · exact firstBounds
        · exact ih continued
            (fun pair present => laws pair (List.mem_cons.mpr (Or.inr present))) firstBounds.1 entry mem

noncomputable def OutputMap.atReal (map : OutputMap) (p : RealPoint) : ℝ :=
  (⟨map.slowWeight,map.fastWeight,map.offset⟩ : Rate).evalReal p.1 p.2

def OutputValue.Encloses (bounds : OutputValue) (value : ℝ) : Prop :=
  (bounds.lower : ℝ) ≤ value ∧ value ≤ (bounds.upper : ℝ)

theorem outputValue_encloses_real (map : OutputMap) (candidate : Point) (exactValue : RealPoint)
    (error : ℚ) (bound : dist candidate.real exactValue ≤ (error : ℝ)) :
    (outputValue map candidate error).Encloses (map.atReal exactValue) := by
  let r : Rate := ⟨map.slowWeight,map.fastWeight,map.offset⟩
  have components : |exactValue.1-candidate.real.1| ≤ (error : ℝ) ∧
      |exactValue.2-candidate.real.2| ≤ (error : ℝ) := by
    rw [dist_comm] at bound
    simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using bound
  have center : r.evalReal candidate.real.1 candidate.real.2 = (map.at candidate : ℝ) := by
    simp only [r, Rate.evalReal, OutputMap.at, Point.real, Rat.cast_add, Rat.cast_mul]
    ring
  have errorBound := rate_dist_bound r exactValue.1 exactValue.2 candidate.real.1 candidate.real.2
    (error : ℝ) components.1 components.2
  rw [center] at errorBound
  simp only [r, Rat.cast_add] at errorBound
  have sides := abs_le.mp errorBound
  simp only [OutputValue.Encloses, outputValue, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  change _ ≤ r.evalReal exactValue.1 exactValue.2 ∧ r.evalReal exactValue.1 exactValue.2 ≤ _
  constructor <;> linarith only [sides.1,sides.2]

def History.PublishedRowEnclosed (h : History) (solution : ℝ → RealPoint)
    (row : ℚ × OutputValue × OutputValue) : Prop :=
  let (time,first,second) := row
  first.Encloses (h.maps.1.atReal (solution (time : ℝ))) ∧
    second.Encloses (h.maps.2.atReal (solution (time : ℝ)))

private theorem History.observation_encloses (h : History) (solution : ℝ → RealPoint)
    (time : ℚ) (point : Point) (error : ℚ)
    (bound : dist point.real (solution (time : ℝ)) ≤ (error : ℝ)) :
    h.PublishedRowEnclosed solution (observationBounds (h.observation time point error)) :=
  ⟨outputValue_encloses_real h.maps.1 point _ error bound,
    outputValue_encloses_real h.maps.2 point _ error bound⟩

theorem History.observe_encloses {h : History} {trace : List TraceStep} {time : ℚ}
    {row : ℚ × Point × OutputValue × OutputValue} {solution : ℝ → RealPoint}
    (lookup : h.observe trace time = some row)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (verified : ∀ step ∈ trace, step.Encloses solution) :
    h.PublishedRowEnclosed solution (observationBounds row) := by
  by_cases atInitial : time = h.initial.time
  · simp only [History.observe, if_pos atInitial, Option.some.injEq] at lookup
    rw [← lookup, atInitial]
    exact h.observation_encloses solution _ _ _ initial
  · simp only [History.observe, if_neg atInitial] at lookup
    obtain ⟨step,matched,atStep⟩ := Option.bind_eq_some_iff.mp lookup
    obtain ⟨point,found,returned⟩ := Option.bind_eq_some_iff.mp atStep
    have same : h.observation time point step.next.totalError = row := Option.some.inj returned
    rw [← same]
    apply h.observation_encloses
    have relevant : step.stage.start ≤ time ∧ time ≤ step.stage.finish :=
      of_decide_eq_true (List.find?_some
        (p := fun item : TraceStep => decide (item.stage.start ≤ time ∧ time ≤ item.stage.finish)) matched)
    have enclosed := verified step (List.mem_of_find?_eq_some matched)
    unfold pointAt at found
    obtain ⟨segment,selected,evaluation⟩ := Option.bind_eq_some_iff.mp found
    have onSegment : segment.start ≤ time ∧ time ≤ segment.finish :=
      of_decide_eq_true (List.find?_some
        (p := fun item : AffineSegment => decide (item.start ≤ time ∧ time ≤ item.finish)) selected)
    have pointValue : segment.at time = point := Option.some.inj evaluation
    rw [← pointValue, ← segment.realAt_cast]
    exact enclosed.2 segment (List.mem_of_find?_eq_some selected) _
      ⟨by exact_mod_cast onSegment.1, by exact_mod_cast onSegment.2⟩
      (by exact_mod_cast relevant.2)

theorem History.observe_time {h : History} {trace : List TraceStep} {time : ℚ}
    {row : ℚ × Point × OutputValue × OutputValue} (lookup : h.observe trace time = some row) :
    row.1 = time := by
  unfold History.observe at lookup
  split at lookup
  · exact congrArg Prod.fst (Option.some.inj lookup).symm
  · obtain ⟨step,_,found⟩ := Option.bind_eq_some_iff.mp lookup
    obtain ⟨point,_,published⟩ := Option.bind_eq_some_iff.mp found
    exact congrArg Prod.fst (Option.some.inj published).symm

theorem History.checked_observation_encloses {h : History} {trace : List TraceStep}
    {solution : ℝ → RealPoint} {forcing : ℝ → ℝ} {time : ℚ}
    {row : ℚ × Point × OutputValue × OutputValue}
    (chain : h.chain = some trace) (initialForcing : h.initial.forcing = 0)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (laws : ∀ entry ∈ h.stages, FollowsStage h.model h.slowForcing entry.1 entry.2 solution forcing)
    (lookup : h.observe trace time = some row) :
    h.PublishedRowEnclosed solution (observationBounds row) := by
  have initialTotal : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤
      (h.initial.totalError : ℝ) := by
    simpa only [State.totalError,initialForcing,add_zero] using initial
  exact h.observe_encloses lookup initial (checkChain_encloses chain laws initialTotal)

private theorem checked_mapM_member {α β : Type*} {f : α → Option β} {inputs : List α}
    {outputs : List β} (checked : inputs.mapM f = some outputs) :
    ∀ output ∈ outputs, ∃ input ∈ inputs, f input = some output := by
  induction inputs generalizing outputs with
  | nil =>
    have empty : ([] : List β) = outputs := Option.some.inj checked
    subst outputs
    intro output member
    simp at member
  | cons first remaining ih =>
    rw [List.mapM_cons] at checked
    obtain ⟨value,accepted,continued⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨values,mapped,returned⟩ := Option.bind_eq_some_iff.mp continued
    have shape : value::values = outputs := Option.some.inj returned
    subst outputs
    intro output member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨first,by simp,accepted⟩
    · obtain ⟨input,present,evaluated⟩ := ih mapped output later
      exact ⟨input,List.mem_cons.mpr (Or.inr present),evaluated⟩

/-- The exact published rows and terminal state bound one physical trajectory,
conditional on the registered initial error, ODE and additive forcing. -/
def History.ContinuousEnclosure (h : History) (result : Result) : Prop :=
  ∀ (solution : ℝ → RealPoint) (forcing : ℝ → ℝ),
    dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) →
      (∀ entry ∈ h.stages,
        FollowsStage h.model h.slowForcing entry.1 entry.2 solution forcing) →
      dist result.final.value.real (solution (result.final.time : ℝ)) ≤ (result.final.totalError : ℝ) ∧
        ∀ row ∈ result.rows, h.PublishedRowEnclosed solution row

theorem History.checked_report_encloses {h : History} {result : Result}
    (checked : h.check = some result) : h.ContinuousEnclosure result := by
  obtain ⟨conditions,trace,last,observations,chain,terminal,computed,rfl⟩ :=
    History.check_view checked
  intro solution forcing initial laws
  have entireInitial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤
      (h.initial.totalError : ℝ) := by
    simpa only [State.totalError, conditions.1, add_zero] using initial
  have enclosed := checkChain_encloses chain laws entireInitial
  constructor
  · exact (enclosed last (List.mem_of_getLast? terminal)).1
  · intro row published
    change row ∈ observations.map observationBounds at published
    obtain ⟨observation,member,rfl⟩ := List.mem_map.mp published
    obtain ⟨time,_,lookup⟩ := checked_mapM_member computed observation member
    exact History.observe_encloses lookup initial enclosed

theorem decoded_enclosure_sound {bits resultBits : Nat} {input : SciCert.Wire.Value} {expected : Enclosure}
    (replayed : (decodeAndCheck bits resultBits input).map Result.enclosure = some expected) :
    ∃ original result, decodeOriginalHistory bits resultBits input = some original ∧
      original.replay = some result ∧ result.enclosure = expected ∧
      original.history.ContinuousEnclosure result := by
  obtain ⟨result,checked,exactBounds⟩ := Option.map_eq_some_iff.mp replayed
  unfold decodeAndCheck at checked
  obtain ⟨original,decoded,adopted⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨original,result,decoded,adopted,exactBounds,
    History.checked_report_encloses (OriginalHistory.replay_checked adopted)⟩

#print axioms Model.field_lipschitz
#print axioms AffineSegment.forced_error
#print axioms path_forced_error
#print axioms checked_stage_encloses
#print axioms checkChain_encloses
#print axioms History.observe_encloses
#print axioms History.checked_observation_encloses
#print axioms decoded_enclosure_sound

end SciCert.Dynamics.ForcedMultirateHistory
