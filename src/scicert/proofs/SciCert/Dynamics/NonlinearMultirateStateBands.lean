import SciCert.Dynamics.NonlinearMultirateContinuation

/-! Query a checked reconstruction at a dated time. Shared knots use the
preceding row's endpoint radius. Interior queries use its whole-step radius. -/
namespace SciCert.Dynamics.NonlinearMultirateStateBands

open SciCert.Dynamics.NonlinearMultirateEndpointSource (Band Model Segment)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability)
open SciCert.Dynamics.NonlinearMultirateDefect (SegmentDefects normalizedPoint)
open SciCert.Dynamics.NonlinearMultirateComparison (segmentCandidate segmentSpan)
open SciCert.Dynamics.NonlinearMultirateEnvelope (Envelope)
open SciCert.Dynamics.NonlinearMultirateContinuation (EnclosedRun SegmentEnclosure onSegment)
open SciCert.Dynamics.NonlinearMultirateTransport (Stage Stop Transport)
open Set

private def centerAt (segment : Segment) (time : Rat) (i : Nat) : Rat :=
  let left := (segment.left[i]?).getD 0
  let right := (segment.right[i]?).getD 0
  left + (right - left) * ((time - segment.interval.1) / (segment.interval.2 - segment.interval.1))

private def radiusAt (segment : Segment) (envelope : Envelope) (time : Rat) : Rat :=
  if time = segment.interval.2 then envelope.endpoint else envelope.tube

private def stateBandAt (model : Model) (segment : Segment) (envelope : Envelope) (time : Rat)
    (i : Fin model.states.length) : Band :=
  let center := centerAt segment time i.val
  let error := model.states[i].scale * radiusAt segment envelope time
  (center - error, center + error)

private def pathStateBands? (model : Model) (time : Rat) : List SegmentDefects → List Stage → Option (List Band)
  | row :: rest, stage :: later =>
    if time ≤ row.segment.interval.2 then
      if row.segment.interval.1 ≤ time then some (List.ofFn (stateBandAt model row.segment stage.envelope time)) else none
    else pathStateBands? model time rest later
  | _, _ => none

/-- Dated intervals are emitted only for a complete transport and a time on
one of its original reconstruction segments. The result uses model order. -/
def runStateBands? (model : Model) (rows : List SegmentDefects) (result : Transport) (time : Rat) : Option (List Band) :=
  if result.stop = Stop.complete then pathStateBands? model time rows result.stages else none

def DatedStateBands {model : Model} (rows : List SegmentDefects) (result : Transport)
    (solution : ℝ → Fin model.states.length → ℝ) : Prop :=
  ∀ (time : Rat) (bands : List Band), runStateBands? model rows result time = some bands →
    ∀ i : Fin model.states.length, ∃ band, bands[i.val]? = some band ∧
      (band.1 : ℝ) ≤ solution (time : ℝ) i ∧ solution (time : ℝ) i ≤ (band.2 : ℝ)

private theorem stateBandAt_contains {model : Model} (stability : CheckedStability model)
    (row : SegmentDefects) (envelope : Envelope) (solution : ℝ → Fin model.states.length → ℝ)
    (enclosed : SegmentEnclosure stability row envelope (onSegment solution row.segment))
    {time : Rat} (within : row.segment.interval.1 ≤ time ∧ time ≤ row.segment.interval.2) (i : Fin model.states.length) :
    let band := stateBandAt model row.segment envelope time i
    (band.1 : ℝ) ≤ solution (time : ℝ) i ∧ solution (time : ℝ) i ≤ (band.2 : ℝ) := by
  let elapsed : ℝ := (↑(time - row.segment.interval.1) : ℝ)
  have elapsedWithin : elapsed ∈ Icc 0 (segmentSpan row.segment) := by
    refine ⟨Rat.cast_nonneg.mpr (sub_nonneg.mpr within.1), ?_⟩
    exact Rat.cast_le.mpr (sub_le_sub_right within.2 _)
  have absoluteTime : (row.segment.interval.1 : ℝ) + elapsed = (time : ℝ) := by
    simp only [elapsed, Rat.cast_sub] <;> ring
  have center : (centerAt row.segment time i.val : ℝ) = segmentCandidate row.segment elapsed i := by
    simp only [centerAt, segmentCandidate, normalizedPoint, elapsed, segmentSpan, Rat.cast_add, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_div]
  have error : |onSegment solution row.segment elapsed i - segmentCandidate row.segment elapsed i| ≤
      (stability.source.state i).scale * (radiusAt row.segment envelope time : ℝ) := by
    by_cases atEnd : time = row.segment.interval.2
    · have elapsedAtEnd : elapsed = segmentSpan row.segment := by simp only [elapsed, atEnd, segmentSpan]
      simp only [elapsedAtEnd, radiusAt, if_pos atEnd]
      exact enclosed.2.2 i
    · simp only [radiusAt, if_neg atEnd]
      exact enclosed.2.1 elapsed elapsedWithin i
  rw [onSegment, absoluteTime, ← center] at error
  have limits := abs_le.mp error
  simp only [stateBandAt, Rat.cast_add, Rat.cast_sub, Rat.cast_mul]
  change (centerAt row.segment time i.val : ℝ) - (stability.source.state i).scale * (radiusAt row.segment envelope time : ℝ) ≤
    solution (time : ℝ) i ∧ solution (time : ℝ) i ≤
      (centerAt row.segment time i.val : ℝ) + (stability.source.state i).scale * (radiusAt row.segment envelope time : ℝ)
  exact ⟨by linarith only [limits.1], by linarith only [limits.2]⟩

private theorem pathStateBands_sound {model : Model} (stability : CheckedStability model)
    (solution : ℝ → Fin model.states.length → ℝ) (time : Rat) {rows : List SegmentDefects} {stages : List Stage}
    (enclosed : EnclosedRun stability solution rows stages) {bands : List Band}
    (read : pathStateBands? model time rows stages = some bands) :
    ∀ i : Fin model.states.length, ∃ band, bands[i.val]? = some band ∧
      (band.1 : ℝ) ≤ solution (time : ℝ) i ∧ solution (time : ℝ) i ≤ (band.2 : ℝ) := by
  induction rows generalizing stages bands with
  | nil => cases stages <;> simp [pathStateBands?] at read
  | cons row rest ih =>
    cases stages with
    | nil => simp [pathStateBands?] at read
    | cons stage later =>
      by_cases beforeEnd : time ≤ row.segment.interval.2
      · by_cases afterStart : row.segment.interval.1 ≤ time
        · have computed := Option.some.inj (show some (List.ofFn (stateBandAt model row.segment stage.envelope time)) =
              some bands from by simpa only [pathStateBands?, if_pos beforeEnd, if_pos afterStart] using read)
          intro i
          rw [← computed]
          refine ⟨stateBandAt model row.segment stage.envelope time i, ?_,
            stateBandAt_contains stability row stage.envelope solution enclosed.1 ⟨afterStart, beforeEnd⟩ i⟩
          simp only [List.getElem?_ofFn, dif_pos i.isLt]
        · simp [pathStateBands?, beforeEnd, afterStart] at read
      · exact ih (stages := later) (bands := bands) enclosed.2
          (by simpa only [pathStateBands?, if_neg beforeEnd] using read)

theorem runStateBands_sound {model : Model} (stability : CheckedStability model)
    {solution : ℝ → Fin model.states.length → ℝ} {rows : List SegmentDefects} {result : Transport}
    (enclosed : EnclosedRun stability solution rows result.stages) {time : Rat} {bands : List Band}
    (read : runStateBands? model rows result time = some bands) :
    ∀ i : Fin model.states.length, ∃ band, bands[i.val]? = some band ∧
      (band.1 : ℝ) ≤ solution (time : ℝ) i ∧ solution (time : ℝ) i ≤ (band.2 : ℝ) := by
  unfold runStateBands? at read
  split at read
  · exact pathStateBands_sound stability solution time enclosed read
  · contradiction

#print axioms runStateBands?
#print axioms runStateBands_sound

end SciCert.Dynamics.NonlinearMultirateStateBands
