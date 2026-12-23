import SciCert.Dynamics.NonlinearMultirateEnvelope

/-! Chain the rounded radii on the checked merged segments. A domain stop
includes the failed tube row. A growth stop occurs before a row is issued. -/
namespace SciCert.Dynamics.NonlinearMultirateTransport

open SciCert.Dynamics.NonlinearMultirateEndpointSource (Band Model Request Segment State Trajectory)
open SciCert.Dynamics.NonlinearMultirateComparison (segmentCandidate segmentSpan)
open SciCert.Dynamics.NonlinearMultirateDefect (SegmentDefects foldMaximum_ge normalizedPoint)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability)
open SciCert.Dynamics.NonlinearMultirateEnvelope (Envelope EnvelopeSound stepEnvelope? stepEnvelope_sound)

structure Stage where
  interval : Band
  weightedDefect : Rat
  envelope : Envelope
  reconstructionTube : List Band
  interiorChecked : Bool
  deriving DecidableEq

inductive Stop where
  | complete
  | domain (interval : Band)
  | growth (interval : Band)
  deriving DecidableEq

structure Transport where
  stages : List Stage
  stop : Stop
  deriving DecidableEq

def initialRadius (model : Model) (request : Request) (trajectory : Trajectory) : Rat :=
  (List.ofFn fun i : Fin model.states.length =>
    let initial := (request.initial[i.val]?).getD (0, 0)
    let candidate := (trajectory.openingValues[i.val]?).getD 0
    max |initial.1 - candidate| |initial.2 - candidate| / model.states[i].scale).foldl max 0

theorem initialRadius_contains {model : Model} (stability : CheckedStability model)
    (request : Request) (trajectory : Trajectory) (i : Fin model.states.length) {band : Band}
    (initial : request.initial[i.val]? = some band) {value : ℝ}
    (bounds : (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)) :
    let center : ℝ := (trajectory.openingValues[i.val]?).getD 0
    |value - center| ≤ (stability.source.state i).scale * (initialRadius model request trajectory : ℝ) := by
  let center : Rat := (trajectory.openingValues[i.val]?).getD 0
  let scale : Rat := (stability.source.state i).scale
  let width := max |band.1 - center| |band.2 - center|
  have quotient : width / scale ≤ initialRadius model request trajectory := by
    unfold initialRadius
    apply foldMaximum_ge
    refine List.mem_ofFn.mpr ⟨i, ?_⟩
    simp only [initial, Option.getD_some] <;> rfl
  have positive : (0 : ℝ) < scale := Rat.cast_pos.mpr (stability.source.scale_positive i)
  have quotientReal : (width : ℝ) / (scale : ℝ) ≤ (initialRadius model request trajectory : ℝ) := by
    simpa only [Rat.cast_div] using (Rat.cast_le.mpr quotient : (↑(width / scale) : ℝ) ≤ _)
  have enclosed : |value - (center : ℝ)| ≤ (width : ℝ) := by
    simp only [width, Rat.cast_max, Rat.cast_abs, Rat.cast_sub]
    apply abs_le.mpr
    exact ⟨(abs_le.mp (le_max_left _ _)).1.trans (sub_le_sub_right bounds.1 _),
      (sub_le_sub_right bounds.2 _).trans (abs_le.mp (le_max_right _ _)).2⟩
  change |value - (center : ℝ)| ≤ (scale : ℝ) * (initialRadius model request trajectory : ℝ)
  rw [mul_comm (scale : ℝ)]
  exact enclosed.trans ((div_le_iff₀ positive).mp quotientReal)

def stageTube (model : Model) (segment : Segment) (weightedRadius : Rat) : List Band :=
  List.ofFn fun i : Fin model.states.length =>
    let left := (segment.left[i.val]?).getD 0
    let right := (segment.right[i.val]?).getD 0
    let radius := weightedRadius * model.states[i].scale
    (min left right - radius, max left right + radius)

private def insideBox (model : Model) (tube : List Band) : Bool :=
  (model.states.zip tube).all fun (state, (lo, hi)) => decide (state.domain.1 < lo ∧ hi < state.domain.2)

def stageReport (model : Model) (checked : SegmentDefects) (bound : Envelope) : Stage :=
  let tube := stageTube model checked.segment bound.tube
  ⟨checked.segment.interval, checked.weightedDefect model, bound, tube, insideBox model tube⟩

theorem stageReport_interior_bounds {model : Model} {checked : SegmentDefects} {bound : Envelope}
    {state : State} {tube : Band} (interior : (stageReport model checked bound).interiorChecked = true)
    (present : (state, tube) ∈ model.states.zip (stageReport model checked bound).reconstructionTube) :
    state.domain.1 < tube.1 ∧ tube.2 < state.domain.2 := by
  unfold stageReport insideBox at interior
  exact of_decide_eq_true (List.all_eq_true.mp interior _ present)

def transportPath? (model : Model) (rate : Rat) : List SegmentDefects → Rat → Option Transport
  | [], _ => some ⟨[], .complete⟩
  | checked :: rest, incoming => do
    let duration := checked.segment.interval.2 - checked.segment.interval.1
    let defect := checked.weightedDefect model
    guard (0 ≤ duration ∧ 0 ≤ incoming ∧ 0 ≤ defect)
    match stepEnvelope? rate duration incoming defect with
    | none => return ⟨[], .growth checked.segment.interval⟩
    | some bound =>
      let stage := stageReport model checked bound
      if stage.interiorChecked then
        let later ← transportPath? model rate rest bound.endpoint
        return ⟨stage :: later.stages, later.stop⟩
      else return ⟨[stage], .domain stage.interval⟩

def transport? (model : Model) (rate : Rat) (request : Request) (trajectory : Trajectory)
    (segments : List SegmentDefects) : Option Transport :=
  transportPath? model rate segments (initialRadius model request trajectory)

/-- The exact reported rows retain the original segment, incoming radius,
scalar enclosure and stopping branch. A later step receives the rounded
endpoint of the preceding checked interior tube. -/
inductive TransportSound (model : Model) (rate : Rat) : List SegmentDefects → Rat → Transport → Prop where
  | complete (incoming : Rat) : TransportSound model rate [] incoming ⟨[], .complete⟩
  | growth (segment : SegmentDefects) (rest : List SegmentDefects) (incoming duration : Rat)
      (span : duration = segment.segment.interval.2 - segment.segment.interval.1)
      (rejected : stepEnvelope? rate duration incoming (segment.weightedDefect model) = none) :
      TransportSound model rate (segment :: rest) incoming ⟨[], .growth segment.segment.interval⟩
  | domain (segment : SegmentDefects) (rest : List SegmentDefects) (incoming duration : Rat)
      (bound : Envelope) (span : duration = segment.segment.interval.2 - segment.segment.interval.1)
      (accepted : stepEnvelope? rate duration incoming (segment.weightedDefect model) = some bound)
      (enclosed : EnvelopeSound rate duration incoming (segment.weightedDefect model) bound)
      (outside : (stageReport model segment bound).interiorChecked = false) :
      TransportSound model rate (segment :: rest) incoming
        ⟨[stageReport model segment bound], .domain segment.segment.interval⟩
  | step (segment : SegmentDefects) (rest : List SegmentDefects) (incoming duration : Rat)
      (bound : Envelope) (span : duration = segment.segment.interval.2 - segment.segment.interval.1)
      (accepted : stepEnvelope? rate duration incoming (segment.weightedDefect model) = some bound)
      (enclosed : EnvelopeSound rate duration incoming (segment.weightedDefect model) bound)
      (inside : (stageReport model segment bound).interiorChecked = true) (later : Transport)
      (continued : TransportSound model rate rest bound.endpoint later) :
      TransportSound model rate (segment :: rest) incoming ⟨stageReport model segment bound :: later.stages, later.stop⟩

theorem transportPath_sound {model : Model} {rate : Rat} {segments : List SegmentDefects}
    {incoming : Rat} {result : Transport} (accepted : transportPath? model rate segments incoming = some result) :
    TransportSound model rate segments incoming result := by
  induction segments generalizing incoming result with
  | nil =>
    have issued : (⟨[], Stop.complete⟩ : Transport) = result := Option.some.inj accepted
    rw [← issued]
    exact .complete incoming
  | cons segment rest ih =>
    rw [transportPath?] at accepted
    obtain ⟨valid, checked, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    cases valid
    obtain ⟨durationNonnegative, incomingNonnegative, defectNonnegative⟩ := (Option.guard_eq_some' ()).mp checked
    let duration := segment.segment.interval.2 - segment.segment.interval.1
    change (match stepEnvelope? rate duration incoming (segment.weightedDefect model) with
      | none => some ⟨[], .growth segment.segment.interval⟩
      | some bound => if (stageReport model segment bound).interiorChecked then
          (transportPath? model rate rest bound.endpoint).bind (fun later => some
            ⟨stageReport model segment bound :: later.stages, later.stop⟩)
        else some ⟨[stageReport model segment bound], .domain segment.segment.interval⟩) = some result at remaining
    cases computed : stepEnvelope? rate duration incoming (segment.weightedDefect model) with
    | none =>
      simp only [computed] at remaining
      rw [← Option.some.inj remaining]
      exact .growth segment rest incoming duration rfl computed
    | some bound =>
      have enclosed := stepEnvelope_sound durationNonnegative incomingNonnegative defectNonnegative computed
      simp only [computed] at remaining
      cases tube : (stageReport model segment bound).interiorChecked with
      | false =>
        simp only [tube, Bool.false_eq_true, if_false] at remaining
        rw [← Option.some.inj remaining]
        exact .domain segment rest incoming duration bound rfl computed enclosed tube
      | true =>
        simp only [tube, eq_self_iff_true, if_true] at remaining
        obtain ⟨later, next, issued⟩ := Option.bind_eq_some_iff.mp remaining
        rw [← Option.some.inj issued]
        exact .step segment rest incoming duration bound rfl computed enclosed tube later (ih next)

/-- A state within the weighted radius of the affine reconstruction lies
in the exact reported coordinate tube, including at both segment ends. -/
theorem stageTube_contains (model : Model) (segment : Segment) (weightedRadius : Rat)
    (i : Fin model.states.length) {time value : ℝ} (positive : 0 < segmentSpan segment)
    (elapsed : time ∈ Set.Icc 0 (segmentSpan segment))
    (error : |value - segmentCandidate segment time i| ≤ (weightedRadius : ℝ) * model.states[i].scale) :
    ∃ tube, (stageTube model segment weightedRadius)[i.val]? = some tube ∧ (tube.1 : ℝ) ≤ value ∧ value ≤ (tube.2 : ℝ) := by
  let left := (segment.left[i.val]?).getD 0
  let right := (segment.right[i.val]?).getD 0
  let radius := weightedRadius * model.states[i].scale
  let fraction := time / segmentSpan segment
  let center := segmentCandidate segment time i
  let lo : ℝ := min (left : ℝ) (right : ℝ)
  let hi : ℝ := max (left : ℝ) (right : ℝ)
  have fractionNonnegative : 0 ≤ fraction := div_nonneg elapsed.1 positive.le
  have fractionBound : fraction ≤ 1 := (div_le_iff₀ positive).mpr (by simpa only [one_mul] using elapsed.2)
  have remaining : 0 ≤ 1 - fraction := sub_nonneg.mpr fractionBound
  have lower := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (left : ℝ) (right : ℝ)) remaining)
    (mul_le_mul_of_nonneg_left (min_le_right (left : ℝ) (right : ℝ)) fractionNonnegative)
  have upper := add_le_add (mul_le_mul_of_nonneg_left (le_max_left (left : ℝ) (right : ℝ)) remaining)
    (mul_le_mul_of_nonneg_left (le_max_right (left : ℝ) (right : ℝ)) fractionNonnegative)
  have centered : center = (left : ℝ) + ((right : ℝ) - left) * fraction := by
    rfl
  have leftBound : lo ≤ center := by rw [centered]; dsimp only [lo]; nlinarith only [lower]
  have rightBound : center ≤ hi := by rw [centered]; dsimp only [hi]; nlinarith only [upper]
  have admissible := abs_le.mp error
  refine ⟨(min left right - radius, max left right + radius), ?_, ?_, ?_⟩
  · simp only [stageTube, List.getElem?_ofFn, dif_pos i.isLt, left, right, radius]
  · simp only [Rat.cast_sub, Rat.cast_min, Rat.cast_mul, radius]
    change lo - (weightedRadius : ℝ) * model.states[i].scale ≤ value
    linarith only [leftBound, admissible.1]
  · simp only [Rat.cast_add, Rat.cast_max, Rat.cast_mul, radius]
    change value ≤ hi + (weightedRadius : ℝ) * model.states[i].scale
    linarith only [rightBound, admissible.2]

#print axioms transportPath_sound
#print axioms stageTube_contains
#print axioms initialRadius_contains

end SciCert.Dynamics.NonlinearMultirateTransport
