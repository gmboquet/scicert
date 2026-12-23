import SciCert.Nonlinear.RationalGronwall
import SciCert.Wire.Fields
import Mathlib.Analysis.ODE.Gronwall

/-! A bounded original-history replay for two affine components. In each
microstep the slow component is evaluated at its elapsed fraction of the
macrostep. Affine defect bounds use both endpoints of that actual segment. -/
namespace SciCert.Dynamics.ForcedMultirateHistory
open SciCert.Wire SciCert.Wire.Fields SciCert.Nonlinear

structure Point where
  slow : ℚ
  fast : ℚ
  deriving DecidableEq

structure Rate where
  selfRate : ℚ
  otherRate : ℚ
  offset : ℚ
  deriving DecidableEq

def Rate.eval (r : Rate) (own other : ℚ) : ℚ := r.selfRate*own + r.otherRate*other + r.offset

structure Model where
  slow : Rate
  fast : Rate
  bounds : Point × Point
  deriving DecidableEq

def Model.lipschitz (m : Model) : ℚ :=
  max (|m.slow.selfRate| + |m.slow.otherRate|) (|m.fast.selfRate| + |m.fast.otherRate|)

structure Stage where
  start : ℚ
  finish : ℚ
  ratio : Nat
  endSlow : ℚ
  fastPoints : List ℚ
  defect : ℚ
  roundoff : ℚ
  deriving DecidableEq

structure Forcing where
  lag : ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Forcing.radius (f : Forcing) : ℚ := (f.upper-f.lower)/2

def Model.nominalOffset (m : Model) (slowForcing : Bool) : ℚ :=
  if slowForcing then m.slow.offset else m.fast.offset

structure State where
  time : ℚ
  value : Point
  growth : ℚ
  numerical : ℚ
  forcing : ℚ
  deriving DecidableEq

def State.totalError (s : State) : ℚ := s.numerical+s.forcing

def affineAt {K : Type*} [Ring K] (left right fraction : K) : K := left + (right-left)*fraction

/-- An affine residual is bounded on the entire segment by its endpoint bounds. -/
theorem affine_abs_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b t radius : K} (ha : |a| ≤ radius) (hb : |b| ≤ radius)
    (ht : 0 ≤ t ∧ t ≤ 1) : |affineAt a b t| ≤ radius := by
  have left := abs_le.mp ha
  have right := abs_le.mp hb
  have complement : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have lowA := mul_le_mul_of_nonneg_left left.1 complement
  have highA := mul_le_mul_of_nonneg_left left.2 complement
  have lowB := mul_le_mul_of_nonneg_left right.1 ht.1
  have highB := mul_le_mul_of_nonneg_left right.2 ht.1
  unfold affineAt
  apply abs_le.mpr
  constructor <;> linarith [lowA, highA, lowB, highB]

def slowAtMicro (previous : Point) (s : Stage) (i : Nat) (fraction : ℚ) : ℚ :=
  affineAt previous.slow s.endSlow (((i : ℚ) + fraction) / (s.ratio : ℚ))

structure AffineSegment where
  start : ℚ
  finish : ℚ
  initial : Point
  velocity : Point
  deriving DecidableEq

def AffineSegment.at (segment : AffineSegment) (time : ℚ) : Point :=
  let elapsed := time-segment.start
  ⟨segment.initial.slow + elapsed*segment.velocity.slow,
    segment.initial.fast + elapsed*segment.velocity.fast⟩

theorem AffineSegment.at_start (segment : AffineSegment) : segment.at segment.start = segment.initial := by
  cases segment
  simp [AffineSegment.at]

def AffineSegment.residual (segment : AffineSegment) (m : Model) (time : ℚ) : Point :=
  let point := segment.at time
  ⟨segment.velocity.slow - m.slow.eval point.slow point.fast,
    segment.velocity.fast - m.fast.eval point.fast point.slow⟩

def Stage.microSegment (s : Stage) (previous : Point) (index : Nat)
    (left right : ℚ) : AffineSegment :=
  let step := s.finish-s.start
  let duration := step / (s.ratio : ℚ)
  ⟨s.start+(index : ℚ)*duration, s.start+((index : ℚ)+1)*duration,
    ⟨slowAtMicro previous s index 0,left⟩, ⟨(s.endSlow-previous.slow)/step,(right-left)/duration⟩⟩

def Stage.adjacentFastStates (s : Stage) : List ((ℚ × ℚ) × Nat) :=
  (s.fastPoints.zip s.fastPoints.tail).zipIdx

def Stage.segments (s : Stage) (previous : Point) : List AffineSegment :=
  s.adjacentFastStates.map fun ((left,right),i) => s.microSegment previous i left right

/-- All candidate pieces use the same boundary values at their exact times. -/
def checkSegmentPath : List AffineSegment → ℚ → Point → ℚ → Point → Bool
  | [], time, value, finish, terminal => decide (time = finish ∧ value = terminal)
  | segment::rest, time, value, finish, terminal =>
    decide (segment.start = time ∧ segment.initial = value) &&
      checkSegmentPath rest segment.finish (segment.at segment.finish) finish terminal

def residualAt (m : Model) (previous : Point) (s : Stage)
    (i : Nat) (left right fraction : ℚ) : Point :=
  let segment := s.microSegment previous i left right
  segment.residual m (affineAt segment.start segment.finish fraction)

def Point.bounded (p : Point) (radius : ℚ) : Prop :=
  |p.slow| ≤ radius ∧ |p.fast| ≤ radius

instance (p : Point) (radius : ℚ) : Decidable (p.bounded radius) := by
  unfold Point.bounded
  infer_instance

def AffineSegment.Valid (segment : AffineSegment) (m : Model) (radius : ℚ) : Prop :=
  segment.start < segment.finish ∧ (segment.residual m segment.start).bounded radius ∧
    (segment.residual m segment.finish).bounded radius

instance (segment : AffineSegment) (m : Model) (radius : ℚ) :
    Decidable (segment.Valid m radius) := by
  unfold AffineSegment.Valid
  infer_instance

def microCorrect (m : Model) (previous : Point) (s : Stage)
    (i : Nat) (left right : ℚ) : Bool :=
  let step := (s.finish-s.start) / (s.ratio : ℚ)
  decide (right = left + step * m.fast.eval left previous.slow) &&
    decide ((s.microSegment previous i left right).Valid m s.defect)

theorem checked_micro_valid {m : Model} {previous : Point} {s : Stage} {i : Nat}
    {left right : ℚ} (checked : microCorrect m previous s i left right = true) :
    (s.microSegment previous i left right).Valid m s.defect :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2

theorem micro_defect_bound {m : Model} {previous : Point} {s : Stage} {i : Nat}
    {left right fraction : ℚ} (checked : microCorrect m previous s i left right = true)
    (phase : 0 ≤ fraction ∧ fraction ≤ 1) :
    (residualAt m previous s i left right fraction).bounded s.defect := by
  let segment := s.microSegment previous i left right
  obtain ⟨_,start,finish⟩ := checked_micro_valid checked
  have slowAffine : (segment.residual m (affineAt segment.start segment.finish fraction)).slow =
      affineAt (segment.residual m segment.start).slow (segment.residual m segment.finish).slow fraction := by
    simp only [AffineSegment.residual, AffineSegment.at, affineAt, Rate.eval]
    ring
  have fastAffine : (segment.residual m (affineAt segment.start segment.finish fraction)).fast =
      affineAt (segment.residual m segment.start).fast (segment.residual m segment.finish).fast fraction := by
    simp only [AffineSegment.residual, AffineSegment.at, affineAt, Rate.eval]
    ring
  change (segment.residual m (affineAt segment.start segment.finish fraction)).bounded s.defect
  unfold Point.bounded at start finish ⊢
  rw [slowAffine, fastAffine]
  exact ⟨affine_abs_bound start.1 finish.1 phase, affine_abs_bound start.2 finish.2 phase⟩

def integratedGrowth (lip step growth : ℚ) : ℚ :=
  if lip = 0 then step else (growth-1)/lip

/-- The checked whole-stage rational coefficient dominates the continuous
Grönwall bound at every elapsed time in the stage. -/
theorem rational_stage_bound (degree : Nat) (lip step : ℚ) {elapsed incoming residual : ℝ}
    (lip_nonnegative : 0 ≤ lip) (step_nonnegative : 0 ≤ step)
    (tail : lip*step / ((degree : ℚ) + 2) < 1) (elapsed_le : elapsed ≤ (step : ℝ))
    (incoming_nonnegative : 0 ≤ incoming) (residual_nonnegative : 0 ≤ residual) :
    gronwallBound incoming (lip : ℝ) residual elapsed ≤
      incoming * (rationalExpUpper degree (lip*step) : ℝ) +
        residual * (integratedGrowth lip step (rationalExpUpper degree (lip*step)) : ℝ) := by
  let growth := rationalExpUpper degree (lip*step)
  change _ ≤ incoming * (growth : ℝ) + residual * (integratedGrowth lip step growth : ℝ)
  have lip_real : 0 ≤ (lip : ℝ) := by exact_mod_cast lip_nonnegative
  have full : Real.exp ((lip*step : ℚ) : ℝ) ≤ (growth : ℝ) := by
    dsimp [growth]
    rw [rationalExpUpper_cast]
    exact exp_le_expUpper _ _ (by exact_mod_cast mul_nonneg lip_nonnegative step_nonnegative)
      (by exact_mod_cast tail)
  have argument : (lip : ℝ) * elapsed ≤ ((lip*step : ℚ) : ℝ) := by
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left elapsed_le lip_real
  have upper := (Real.exp_le_exp.mpr argument).trans full
  by_cases zero : lip = 0
  · have zero_real : (lip : ℝ) = 0 := by exact_mod_cast zero
    rw [zero_real, gronwallBound_K0, integratedGrowth, if_pos zero]
    have gain : 1 ≤ (growth : ℝ) := by simpa [zero_real] using upper
    calc
      _ ≤ incoming * 1 + residual * (step : ℝ) := by
        rw [mul_one]
        exact add_le_add_left (mul_le_mul_of_nonneg_left elapsed_le residual_nonnegative) _
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left gain incoming_nonnegative) _
  · have nonzero : (lip : ℝ) ≠ 0 := by exact_mod_cast zero
    rw [gronwallBound_of_K_ne_0 nonzero, integratedGrowth, if_neg zero,
      Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    calc
      _ ≤ incoming * (growth : ℝ) + residual / (lip : ℝ) * ((growth : ℝ)-1) :=
        add_le_add (mul_le_mul_of_nonneg_left upper incoming_nonnegative)
          (mul_le_mul_of_nonneg_left (sub_le_sub_right upper 1) (div_nonneg residual_nonnegative lip_real))
      _ = _ := by ring

/-- Applies the rational recurrence to a continuous pair of trajectories with
right derivatives, allowing corners in the piecewise linear candidate. -/
theorem trajectory_stage_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (degree : Nat) (lip step : ℚ) (lip_nonnegative : 0 ≤ lip)
    {a b numerical forcing incoming : ℝ} {field : ℝ → E → E}
    {candidate solution candidateDerivative solutionDerivative : ℝ → E}
    (duration : 0 ≤ step) (span : b-a = (step : ℝ))
    (tail : lip*step / ((degree : ℚ) + 2) < 1)
    (lipschitz : ∀ t, LipschitzWith ⟨(lip : ℝ), by exact_mod_cast lip_nonnegative⟩ (field t))
    (candidate_cont : ContinuousOn candidate (Set.Icc a b))
    (solution_cont : ContinuousOn solution (Set.Icc a b))
    (candidate_deriv : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt candidate (candidateDerivative t) (Set.Ici t) t)
    (solution_deriv : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt solution (solutionDerivative t) (Set.Ici t) t)
    (defect : ∀ t ∈ Set.Ico a b, dist (candidateDerivative t) (field t (candidate t)) ≤ numerical)
    (perturbation : ∀ t ∈ Set.Ico a b, dist (solutionDerivative t) (field t (solution t)) ≤ forcing)
    (initial_error : dist (candidate a) (solution a) ≤ incoming)
    (residual_nonnegative : 0 ≤ numerical + forcing) {t : ℝ} (time : t ∈ Set.Icc a b) :
    dist (candidate t) (solution t) ≤
      incoming * (rationalExpUpper degree (lip*step) : ℝ) +
        (numerical + forcing) * (integratedGrowth lip step (rationalExpUpper degree (lip*step)) : ℝ) := by
  have bound := dist_le_of_approx_trajectories_ODE lipschitz candidate_cont candidate_deriv defect
    solution_cont solution_deriv perturbation initial_error t time
  have elapsed : t-a ≤ (step : ℝ) := by rw [← span]; exact sub_le_sub_right time.2 a
  exact bound.trans (rational_stage_bound degree lip step lip_nonnegative duration tail elapsed
    (dist_nonneg.trans initial_error) residual_nonnegative)

def Stage.Conditions (s : Stage) (m : Model) (degree : Nat) (slowForcing : Bool)
    (previous : State) (f : Forcing) (first last : ℚ) : Prop :=
  let step := s.finish-s.start
  (previous.time = s.start ∧ 0 < step ∧ 0 < s.ratio ∧ s.ratio ≤ 64 ∧
    s.fastPoints.length = s.ratio + 1 ∧ first = previous.value.fast ∧
    m.bounds.1.slow ≤ s.endSlow ∧ s.endSlow ≤ m.bounds.2.slow ∧
    0 ≤ s.defect ∧ 0 ≤ s.roundoff) ∧
  (s.fastPoints.all (fun point => decide (m.bounds.1.fast ≤ point ∧ point ≤ m.bounds.2.fast)) = true) ∧
  s.endSlow = previous.value.slow + step * m.slow.eval previous.value.slow last ∧
  (s.adjacentFastStates.all (fun ((a,b),i) => microCorrect m previous.value s i a b) = true) ∧
  checkSegmentPath (s.segments previous.value) s.start previous.value s.finish ⟨s.endSlow,last⟩ = true ∧
  (f.lag = step ∧ f.lower ≤ f.upper ∧ f.lower + f.upper = 2*m.nominalOffset slowForcing) ∧
  m.lipschitz*step / ((degree : ℚ) + 2) < 1

instance (s : Stage) (m : Model) (degree : Nat) (slowForcing : Bool)
    (previous : State) (f : Forcing) (first last : ℚ) :
    Decidable (s.Conditions m degree slowForcing previous f first last) := by
  unfold Stage.Conditions
  infer_instance

def Stage.advance (s : Stage) (m : Model) (degree : Nat) (previous : State) (f : Forcing)
    (last : ℚ) : State :=
  let step := s.finish-s.start
  let lip := m.lipschitz
  let growth := rationalExpUpper degree (lip*step)
  let integral := integratedGrowth lip step growth
  ⟨s.finish, ⟨s.endSlow,last⟩, previous.growth*growth,
    previous.numerical*growth + s.defect*integral + s.roundoff,
    previous.forcing*growth + f.radius*integral⟩

def checkStage (m : Model) (degree : Nat) (slowForcing : Bool) (previous : State)
    (entry : Stage × Forcing) : Option State :=
  let (s,f) := entry
  match s.fastPoints.head?, s.fastPoints.getLast? with
  | some first, some last =>
    if s.Conditions m degree slowForcing previous f first last then
      some (s.advance m degree previous f last)
    else none
  | _, _ => none

theorem checkStage_conditions {m : Model} {degree : Nat} {slowForcing : Bool}
    {previous next : State} {s : Stage} {f : Forcing}
    (checked : checkStage m degree slowForcing previous (s,f) = some next) :
    ∃ first last, s.Conditions m degree slowForcing previous f first last ∧
      s.advance m degree previous f last = next := by
  unfold checkStage at checked
  cases firstValue : s.fastPoints.head? with
  | none => simp [firstValue] at checked
  | some first =>
    cases lastValue : s.fastPoints.getLast? with
    | none => simp [firstValue,lastValue] at checked
    | some last =>
      simp only [firstValue,lastValue] at checked
      by_cases valid : s.Conditions m degree slowForcing previous f first last
      · rw [if_pos valid] at checked
        exact ⟨first,last,valid,Option.some.inj checked⟩
      · simp [valid] at checked

structure OutputMap where
  slowWeight : ℚ
  fastWeight : ℚ
  offset : ℚ
  deriving DecidableEq

def OutputMap.at (f : OutputMap) (p : Point) : ℚ :=
  f.offset + f.slowWeight*p.slow + f.fastWeight*p.fast

structure OutputValue where
  center : ℚ
  lower : ℚ
  upper : ℚ
  radius : ℚ
  deriving DecidableEq

def outputValue (f : OutputMap) (p : Point) (error : ℚ) : OutputValue :=
  let center := f.at p
  let radius := (|f.slowWeight| + |f.fastWeight|)*error
  ⟨center, center-radius, center+radius, radius⟩

theorem output_enclosure (f : OutputMap) (candidate exactValue : Point) (error : ℚ)
    (enclosed : (⟨exactValue.slow-candidate.slow,exactValue.fast-candidate.fast⟩ : Point).bounded
      error) :
    (outputValue f candidate error).lower ≤ f.at exactValue ∧
      f.at exactValue ≤ (outputValue f candidate error).upper := by
  have difference : f.at exactValue - f.at candidate =
      f.slowWeight*(exactValue.slow-candidate.slow) +
        f.fastWeight*(exactValue.fast-candidate.fast) := by
    unfold OutputMap.at
    ring
  have bound : |f.at exactValue - f.at candidate| ≤ (|f.slowWeight| + |f.fastWeight|)*error := by
    rw [difference]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left enclosed.1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left enclosed.2 (abs_nonneg _))
  have limits := abs_le.mp bound
  simp only [outputValue]
  constructor <;> linarith [limits.1, limits.2]

def pointAt (s : Stage) (previous : Point) (time : ℚ) : Option Point := do
  let segment ← (s.segments previous).find? fun segment =>
    decide (segment.start ≤ time ∧ time ≤ segment.finish)
  return segment.at time

structure History where
  model : Model
  degree : Nat
  growthLimit : ℚ
  accuracy : ℚ
  tolerance : ℚ
  initial : State
  slowForcing : Bool
  stages : List (Stage × Forcing)
  times : List ℚ
  maps : OutputMap × OutputMap

structure Result where
  final : State
  trajectory : List (ℚ × Point)
  fields : List (ℚ × Point)
  rows : List (ℚ × OutputValue × OutputValue)
  maxRadius : ℚ
  deriving DecidableEq

structure Enclosure where
  finalTime : ℚ
  growth : ℚ
  numerical : ℚ
  forcing : ℚ
  rows : List (ℚ × OutputValue × OutputValue)
  maxRadius : ℚ
  deriving DecidableEq

def Result.enclosure (r : Result) : Enclosure :=
  ⟨r.final.time,r.final.growth,r.final.numerical,r.final.forcing,r.rows,r.maxRadius⟩

structure TraceStep where
  previous : State
  stage : Stage
  forcing : Forcing
  next : State

def checkChain (m : Model) (degree : Nat) (slowForcing : Bool) (previous : State) :
    List (Stage × Forcing) → Option (List TraceStep)
  | [] => some []
  | (s,f)::remaining => do
    let next ← checkStage m degree slowForcing previous (s,f)
    let trace ← checkChain m degree slowForcing next remaining
    return ⟨previous,s,f,next⟩::trace

def History.chain (h : History) : Option (List TraceStep) :=
  checkChain h.model h.degree h.slowForcing h.initial h.stages

def History.observation (h : History) (time : ℚ) (point : Point) (error : ℚ) :
    ℚ × Point × OutputValue × OutputValue :=
  (time, point, outputValue h.maps.1 point error, outputValue h.maps.2 point error)

def History.observe (h : History) (chain : List TraceStep) (time : ℚ) :
    Option (ℚ × Point × OutputValue × OutputValue) :=
  if time = h.initial.time then
    some (h.observation time h.initial.value h.initial.numerical)
  else do
    let step ← chain.find? fun step => decide (step.stage.start ≤ time ∧ time ≤ step.stage.finish)
    let point ← pointAt step.stage step.previous.value time
    return h.observation time point step.next.totalError

def observationBounds : ℚ × Point × OutputValue × OutputValue → ℚ × OutputValue × OutputValue
  | (time, _, first, second) => (time,first,second)

def History.InputConditions (h : History) : Prop :=
  h.initial.forcing = 0 ∧ h.degree ≤ 64 ∧ 0 < h.tolerance ∧
    0 < h.stages.length ∧ h.stages.length ≤ 64 ∧
    0 ≤ h.initial.numerical ∧ h.initial.growth = 1 ∧
    h.model.bounds.1.slow ≤ h.initial.value.slow ∧ h.initial.value.slow ≤ h.model.bounds.2.slow ∧
    h.model.bounds.1.fast ≤ h.initial.value.fast ∧ h.initial.value.fast ≤ h.model.bounds.2.fast

instance (h : History) : Decidable h.InputConditions := by
  unfold History.InputConditions
  infer_instance

def History.report (h : History) (chain : List TraceStep) (last : TraceStep)
    (observations : List (ℚ × Point × OutputValue × OutputValue)) : Result :=
  let fields := observations.map fun (time, point, _, _) => (time, point)
  let rows := observations.map observationBounds
  let maxRadius := rows.foldl (fun radius (_,a,b) => max radius (max a.radius b.radius)) 0
  let trajectory := (h.initial.time, h.initial.value) ::
    chain.map (fun step => (step.next.time,step.next.value))
  ⟨last.next,trajectory,fields,rows,maxRadius⟩

def Result.useful (r : Result) (tolerance : ℚ) : Bool :=
  r.rows.head?.any (fun (_, first, second) =>
    r.rows.any (fun (_, a, b) => decide (a.center ≠ first.center ∨ b.center ≠ second.center))) &&
    decide (0 < r.maxRadius ∧ r.maxRadius ≤ tolerance)

def History.check (h : History) : Option Result :=
  if h.InputConditions then do
    let chain ← h.chain
    let last ← chain.getLast?
    if last.next.growth ≤ h.growthLimit ∧ last.next.numerical ≤ h.accuracy then
      let observations ← h.times.mapM (h.observe chain)
      let report := h.report chain last observations
      if report.useful h.tolerance then some report else none
    else none
  else none

theorem History.check_view {h : History} {r : Result} (checked : h.check = some r) :
    h.InputConditions ∧ ∃ chain last observations, h.chain = some chain ∧
      chain.getLast? = some last ∧ h.times.mapM (h.observe chain) = some observations ∧
      h.report chain last observations = r := by
  unfold History.check at checked
  split at checked
  next valid =>
    obtain ⟨chain, computed, continued⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨last, terminal, review⟩ := Option.bind_eq_some_iff.mp continued
    by_cases accuracy : last.next.growth ≤ h.growthLimit ∧ last.next.numerical ≤ h.accuracy
    · rw [if_pos accuracy] at review
      obtain ⟨observations, observed, adopted⟩ := Option.bind_eq_some_iff.mp review
      by_cases usable : (h.report chain last observations).useful h.tolerance
      · rw [if_pos usable] at adopted
        exact ⟨valid,chain,last,observations,computed,terminal,observed,Option.some.inj adopted⟩
      · rw [if_neg usable] at adopted
        contradiction
    · rw [if_neg accuracy] at review
      contradiction
  next =>
    contradiction

private abbrev Fields := List (String × Value)

private def string? : Value → Option String
  | .string text => some text
  | _ => none

private def read? (fields : Fields) (name : String) (decode : Value → Option α) : Option α :=
  (field? fields name).bind decode

private def point? (bits : Nat) (value : Value) : Option Point := do
  let fields ← object? ["slow","fast"] value
  return ⟨← read? fields "slow" (rational? bits), ← read? fields "fast" (rational? bits)⟩

private def rate? (bits : Nat) (value : Value) : Option Rate := do
  let fields ← object? ["self_rate","other_rate","offset"] value
  return ⟨← read? fields "self_rate" (rational? bits),
    ← read? fields "other_rate" (rational? bits), ← read? fields "offset" (rational? bits)⟩

private def band? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower","upper"] value
  return (← read? fields "lower" (rational? bits), ← read? fields "upper" (rational? bits))

private def model? (bits : Nat) (fields : Fields) (modelKey : String) : Option Model := do
  let rates ← read? fields modelKey (object? ["slow","fast"])
  let domain ← read? fields "domain" (object? ["slow","fast"])
  let (sl,su) ← read? domain "slow" (band? bits)
  let (fl,fu) ← read? domain "fast" (band? bits)
  return ⟨← read? rates "slow" (rate? bits), ← read? rates "fast" (rate? bits),
    ⟨sl,fl⟩, ⟨su,fu⟩⟩

private def gronwall? (bits : Nat) (value : Value) : Option (Nat × ℚ × ℚ) := do
  let fields ← object? ["series_degree","growth_bound","accuracy_bound"] value
  return (← read? fields "series_degree" (natural? 64), ← read? fields "growth_bound" (rational? bits),
    ← read? fields "accuracy_bound" (rational? bits))

private def maps? (bits : Nat) (value : Value) : Option (OutputMap × OutputMap) := do
  let fields ← object? ["linear","offset"] value
  let [[a,b],[c,d]] ← read? fields "linear" (array? (array? (rational? bits))) | none
  let [e,f] ← read? fields "offset" (array? (rational? bits)) | none
  return (⟨a,b,e⟩, ⟨c,d,f⟩)

private def stage? (bits : Nat) (value : Value) : Option (String × Stage) := do
  let fields ← object? ["stage_digest","state_digest","start","end","micro_steps","slow_state",
    "fast_states","defect_bound","roundoff_bound"] value
  let id ← read? fields "stage_digest" string?
  return (id, ⟨← read? fields "start" (rational? bits), ← read? fields "end" (rational? bits),
    ← read? fields "micro_steps" (natural? 64), ← read? fields "slow_state" (rational? bits),
    ← read? fields "fast_states" (array? (rational? bits)),
    ← read? fields "defect_bound" (rational? bits), ← read? fields "roundoff_bound" (rational? bits)⟩)

private def forcing? (bits : Nat) (value : Value) : Option (String × Forcing) := do
  let fields ← object? ["stage_digest","exchange_lag","lower","upper"] value
  return (← read? fields "stage_digest" string?, ⟨← read? fields "exchange_lag" (rational? bits),
    ← read? fields "lower" (rational? bits), ← read? fields "upper" (rational? bits)⟩)

private def timedPoint? (bits : Nat) (value : Value) : Option (ℚ × Point) := do
  let fields ← object? ["time","slow","fast"] value
  return (← read? fields "time" (rational? bits),
    ⟨← read? fields "slow" (rational? bits), ← read? fields "fast" (rational? bits)⟩)

private def timedOutput? (bits : Nat) (value : Value) : Option (ℚ × ℚ × ℚ) := do
  let fields ← object? ["time","values"] value
  let [a,b] ← read? fields "values" (array? (rational? bits)) | none
  return (← read? fields "time" (rational? bits),a,b)

private def sourceKeys : List String := ["format","case_id","model","domain","initial_time",
  "initial_state","final_time","macro_steps","observation_times","observation","gronwall",
  "reference_series_degree"]

structure OriginalHistory where
  history : History
  finalTime : ℚ
  declaredTime : ℚ
  declaredNumerical : ℚ
  trajectory : List (ℚ × Point)
  fields : List (ℚ × Point)
  observations : List (ℚ × ℚ × ℚ)

/-- Original source plus the producer's actual candidate and a declared forcing premise. -/
def decodeOriginalHistory (bits resultBits : Nat) (original : Value) : Option OriginalHistory := do
  let root ← object? ["format","history_digest","source","producer_output","forcing_enclosure",
    "output_tolerance"] original
  read? root "format" (literal? "scicert-forced-multirate-history/0.1")
  let sourceValue ← field? root "source"
  let uniform := object? ("micro_steps"::sourceKeys) sourceValue
  let source ← uniform.or (object? ("stage_durations"::"micro_step_ratios"::sourceKeys) sourceValue)
  read? source "format" (literal? "scicert-e2e-affine-source/0.1")
  let caseId ← read? source "case_id" string?
  let model ← model? bits source "model"
  let gronwall ← read? source "gronwall" (gronwall? bits)
  let initialTime ← read? source "initial_time" (rational? bits)
  let initial ← read? source "initial_state" (point? bits)
  let finalTime ← read? source "final_time" (rational? bits)
  let count ← read? source "macro_steps" (natural? 64)
  guard (0 < count ∧ initialTime < finalTime)
  let duration := finalTime-initialTime
  let (steps, ratios) ← if uniform.isSome then
      (read? source "micro_steps" (natural? 64)).map fun ratio =>
        (List.replicate count (duration / (count : ℚ)), List.replicate count ratio)
    else do
      let steps ← read? source "stage_durations" (array? (rational? bits))
      let ratios ← read? source "micro_step_ratios" (array? (natural? 64))
      pure (steps, ratios)
  let times ← read? source "observation_times" (array? (rational? bits))
  guard ((times.zip times.tail).all fun (a,b) => decide (a < b))
  let maps ← read? source "observation" (maps? bits)
  let output ← read? root "producer_output" (object? ["format","case_id","source_digest",
    "implementation","execution","raw_observations","candidate_field","trajectory",
    "dynamics_witness","verification","not_established"])
  read? output "format" (literal? "scicert-e2e-producer-output/0.1")
  read? output "case_id" (literal? caseId)
  read? output "implementation" (literal? "explicit-euler-frozen-slow-fast-micro-slow-macro/v1")
  let executed ← read? output "execution" (object? ["status"])
  read? executed "status" (literal? "COMPLETED")
  let witness ← read? output "dynamics_witness" (object? ["format","model_digest","scheme",
    "models","domain","initial_time","initial_slow","initial_fast","initial_error",
    "stages","events","gronwall"])
  read? witness "format" (literal? "scicert-multirate-coupling/0.1")
  read? witness "scheme" (literal? "frozen-slow-fast-micro-slow-macro/v1")
  let .array [] ← field? witness "events" | none
  let witnessModel ← model? bits witness "models"
  let witnessGronwall ← read? witness "gronwall" (gronwall? bits)
  let time ← read? witness "initial_time" (rational? bits)
  let slow ← read? witness "initial_slow" (rational? bits)
  let fast ← read? witness "initial_fast" (rational? bits)
  let numerical ← read? witness "initial_error" (rational? bits)
  guard (witnessModel = model ∧ witnessGronwall = gronwall ∧ time = initialTime ∧
    slow = initial.slow ∧ fast = initial.fast)
  let stages ← read? witness "stages" (array? (stage? bits))
  guard (stages.length = count ∧ steps.length = count ∧ ratios.length = count ∧
    stages.map (fun (_,s) => s.finish-s.start) = steps ∧ stages.map (fun (_,s) => s.ratio) = ratios)
  let forcing ← read? root "forcing_enclosure" (object? ["format","source_digest","component","stages"])
  read? forcing "format" (literal? "scicert-e2e-forcing-enclosure/0.1")
  let component ← read? forcing "component" string?
  guard (component = "slow" ∨ component = "fast")
  let enclosures ← read? forcing "stages" (array? (forcing? bits))
  guard (stages.map Prod.fst = enclosures.map Prod.fst)
  let (degree,growth,accuracy) := gronwall
  let tolerance ← read? root "output_tolerance" (rational? bits)
  let history : History := ⟨model,degree,growth,accuracy,tolerance,⟨initialTime,initial,1,numerical,0⟩,
    component == "slow", (stages.map Prod.snd).zip (enclosures.map Prod.snd),times,maps⟩
  let trajectory ← read? output "trajectory" (array? (timedPoint? bits))
  let fields ← read? output "candidate_field" (array? (timedPoint? bits))
  let observations ← read? output "raw_observations" (array? (timedOutput? bits))
  let verification ← read? output "verification" (object? ["status","final_time","trajectory_error"])
  read? verification "status" (literal? "BOUND_VERIFIED")
  let declaredTime ← read? verification "final_time" (rational? bits)
  let declaredNumerical ← read? verification "trajectory_error" (rational? resultBits)
  return ⟨history,finalTime,declaredTime,declaredNumerical,trajectory,fields,observations⟩

def OriginalHistory.replay (original : OriginalHistory) : Option Result := do
  let result ← original.history.check
  if result.final.time = original.finalTime ∧ original.declaredTime = original.finalTime ∧
    original.declaredNumerical = result.final.numerical ∧ original.trajectory = result.trajectory ∧
    original.fields = result.fields ∧ original.observations = result.rows.map (fun (t,a,b) => (t,a.center,b.center))
  then some result else none

theorem OriginalHistory.replay_checked {original : OriginalHistory} {r : Result}
    (checked : original.replay = some r) : original.history.check = some r := by
  unfold OriginalHistory.replay at checked
  obtain ⟨result,evaluated,adopted⟩ := Option.bind_eq_some_iff.mp checked
  split at adopted
  · rw [← Option.some.inj adopted]
    exact evaluated
  · contradiction

def decodeAndCheck (bits resultBits : Nat) (original : Value) : Option Result :=
  (decodeOriginalHistory bits resultBits original).bind OriginalHistory.replay

private def publishedBand? (bits : Nat) (value : Value) : Option OutputValue := do
  let row ← object? ["center","lower","upper","radius"] value
  return ⟨← read? row "center" (rational? bits), ← read? row "lower" (rational? bits),
    ← read? row "upper" (rational? bits), ← read? row "radius" (rational? bits)⟩

private def publishedRow? (bits : Nat) (value : Value) :
    Option (ℚ × OutputValue × OutputValue) := do
  let row ← object? ["time","values"] value
  let [first,second] ← read? row "values" (array? (publishedBand? bits)) | none
  return (← read? row "time" (rational? bits),first,second)

/-- Select the quantitative readout and its history, source and forcing roles
from the actual publication. The caller relates it to the replayed enclosure. -/
def decodePublishedEnclosure (bits : Nat) (original publication : Value) : Option Enclosure := do
  let .object history := original | none
  let report ← object? ["status","scheme","source_digest","history_digest","forcing_source_digest",
    "forcing_component","dynamics_status","final_time","growth_enclosure","numerical_trajectory_error",
    "forcing_error","total_trajectory_error","stage_bounds","output_bounds","max_output_radius",
    "output_tolerance","unresolved","native_replay","not_established","resource_profile"] publication
  let .object producer ← field? history "producer_output" | none
  let .object forcing ← field? history "forcing_enclosure" | none
  read? report "status" (literal? "BOUND_VERIFIED")
  read? report "dynamics_status" (literal? "BOUND_VERIFIED")
  read? report "scheme" (literal? "forced-two-component-affine-multirate-history/v1")
  read? report "history_digest" (literal? (← read? history "history_digest" string?))
  read? report "source_digest" (literal? (← read? producer "source_digest" string?))
  read? report "forcing_source_digest" (literal? (← read? forcing "source_digest" string?))
  read? report "forcing_component" (literal? (← read? forcing "component" string?))
  let .array [] ← field? report "unresolved" | none
  let tolerance ← read? report "output_tolerance" (rational? bits)
  let radius ← read? report "max_output_radius" (rational? bits)
  let numerical ← read? report "numerical_trajectory_error" (rational? bits)
  let forcingError ← read? report "forcing_error" (rational? bits)
  let total ← read? report "total_trajectory_error" (rational? bits)
  let adoptedTolerance ← read? history "output_tolerance" (rational? bits)
  guard (tolerance = adoptedTolerance ∧
    0 < radius ∧ radius ≤ tolerance ∧ total = numerical + forcingError)
  return ⟨← read? report "final_time" (rational? bits),
    ← read? report "growth_enclosure" (rational? bits), numerical, forcingError,
    ← read? report "output_bounds" (array? (publishedRow? bits)), radius⟩

#print axioms affine_abs_bound
#print axioms micro_defect_bound
#print axioms trajectory_stage_bound
#print axioms output_enclosure

end SciCert.Dynamics.ForcedMultirateHistory
