import SciCert.Dynamics.NonlinearMultirateTransport
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered

/-! A closed-time first-exit argument for a strictly interior multirate
tube. The differential equation is required only while the solution is in
the original box, so the theorem also applies to an ambient extension. -/
namespace SciCert.Dynamics.NonlinearMultirateContinuation

open SciCert.Dynamics.NonlinearMultirateEndpointSource (LinkedSegments Model Request Segment State Trajectory)
open SciCert.Dynamics.NonlinearMultirateJacobian (CheckedStability Inside fieldValue)
open SciCert.Dynamics.NonlinearMultirateDefect
  (RunDefectsSound SegmentDefects normalizedPoint runDefects_cover runDefects_ordered segmentDefects_source)
open SciCert.Dynamics.NonlinearMultirateComparison
  (SegmentComparisonSound acceptedSegment_comparison comparison_zero segmentCandidate segmentSpan)
open SciCert.Dynamics.NonlinearMultirateEnvelope (Envelope EnvelopeSound)
open SciCert.Dynamics.NonlinearMultirateTransport
  (Stage Stop Transport TransportSound initialRadius initialRadius_contains stageReport stageTube_contains)
open Set
open scoped Topology

noncomputable section

def StrictInside {n : Nat} (states : Fin n → State) (point : Fin n → ℝ) : Prop :=
  ∀ i, ((states i).domain.1 : ℝ) < point i ∧ point i < ((states i).domain.2 : ℝ)

theorem StrictInside.inside {n : Nat} {states : Fin n → State} {point : Fin n → ℝ}
    (strict : StrictInside states point) : Inside states point :=
  fun i => ⟨(strict i).1.le, (strict i).2.le⟩

private theorem weightedBoxInterior {model : Model} (stability : CheckedStability model)
    (checked : SegmentDefects) (bound : Envelope) (positive : 0 < segmentSpan checked.segment)
    (interior : (stageReport model checked bound).interiorChecked = true)
    (point : Fin model.states.length → ℝ) {time : ℝ} (elapsed : time ∈ Icc 0 (segmentSpan checked.segment))
    (error : ∀ i, |point i - segmentCandidate checked.segment time i| ≤ (bound.tube : ℝ) * (stability.source.state i).scale) :
    StrictInside stability.source.state point := by
  intro i
  obtain ⟨tube, present, lower, upper⟩ := stageTube_contains model checked.segment bound.tube i positive elapsed (error i)
  have paired : (model.states.zip (stageReport model checked bound).reconstructionTube)[i.val]? =
      some (model.states[i], tube) := by
    exact List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem i.isLt, present⟩
  have inside := NonlinearMultirateTransport.stageReport_interior_bounds interior (List.mem_of_getElem? paired)
  exact ⟨(Rat.cast_lt.mpr inside.1).trans_le lower, upper.trans_lt (Rat.cast_lt.mpr inside.2)⟩

private theorem no_first_exit {n : Nat} (states : Fin n → State) (path : ℝ → Fin n → ℝ) (span : ℝ)
    (continuous : ∀ i, ContinuousOn (fun t => path t i) (Icc 0 span)) (startsInside : StrictInside states (path 0))
    (staysStrict : ∀ endTime ∈ Icc 0 span, (∀ t ∈ Icc 0 endTime, Inside states (path t)) → StrictInside states (path endTime)) :
    ∀ time ∈ Icc 0 span, StrictInside states (path time) := by
  classical
  let openBox : Set (Fin n → ℝ) := univ.pi fun i => Ioo ((states i).domain.1 : ℝ) ((states i).domain.2 : ℝ)
  let closedBox : Set (Fin n → ℝ) := univ.pi fun i => Icc ((states i).domain.1 : ℝ) ((states i).domain.2 : ℝ)
  have openRegion : IsOpen openBox := isOpen_set_pi (finite_univ : (univ : Set (Fin n)).Finite) fun _ _ => isOpen_Ioo
  have closedRegion : IsClosed closedBox := isClosed_set_pi fun _ _ => isClosed_Icc
  have continuousPath : ContinuousOn path (Icc 0 span) := continuousOn_pi.mpr continuous
  let outside := Icc 0 span ∩ path ⁻¹' openBoxᶜ
  have closedOutside : IsClosed outside := continuousPath.preimage_isClosed_of_isClosed isClosed_Icc openRegion.isClosed_compl
  intro time elapsed
  by_contra fails
  have violation : time ∈ outside := ⟨elapsed, fun inside => fails (fun i => inside i (mem_univ i))⟩
  obtain ⟨first, firstMem, minimal⟩ := (isCompact_Icc.inter_right closedOutside).exists_isMinOn
    ⟨time, elapsed, violation⟩ (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) (Icc 0 span ∩ outside))
  have firstIn : first ∈ Icc 0 span := firstMem.1
  have firstOutside : ¬ StrictInside states (path first) := fun strict => firstMem.2.2 (fun i _ => strict i)
  have positive : 0 < first := by
    apply lt_of_le_of_ne firstIn.1
    intro zero
    exact firstOutside (zero ▸ startsInside)
  have earlier (t : ℝ) (inside : t ∈ Ico 0 first) : StrictInside states (path t) := by
    by_contra failsEarlier
    have elapsed : t ∈ Icc 0 span := ⟨inside.1, inside.2.le.trans firstIn.2⟩
    have bad : t ∈ outside := ⟨elapsed, fun openMem => failsEarlier (fun i => openMem i (mem_univ i))⟩
    exact inside.2.not_ge (isMinOn_iff.mp minimal t ⟨elapsed, bad⟩)
  let closedTimes := Icc 0 span ∩ path ⁻¹' closedBox
  have closed : IsClosed closedTimes := continuousPath.preimage_isClosed_of_isClosed isClosed_Icc closedRegion
  have prior : Ico 0 first ⊆ closedTimes := fun t ht =>
    ⟨⟨ht.1, ht.2.le.trans firstIn.2⟩, fun i _ => (earlier t ht).inside i⟩
  have atBoundary : first ∈ closure (Ico 0 first) := by
    rw [closure_Ico positive.ne]
    exact ⟨positive.le, le_rfl⟩
  have endpointClosed : first ∈ closedTimes := closure_minimal prior closed atBoundary
  have reached (t : ℝ) (ht : t ∈ Icc 0 first) : Inside states (path t) := by
    rcases lt_or_eq_of_le ht.2 with before | rfl
    · exact (earlier t ⟨ht.1, before⟩).inside
    · exact fun i => endpointClosed.2 i (mem_univ i)
  exact firstOutside (staysStrict first firstIn reached)

def EquationInBox {model : Model} (stability : CheckedStability model) (solution : ℝ → Fin model.states.length → ℝ)
    (elapsed : ℝ) : Prop :=
  (∀ i, ContinuousOn (fun t => solution t i) (Icc 0 elapsed)) ∧
  ∀ i t, t ∈ Ioo 0 elapsed → Inside stability.source.state (solution t) →
    HasDerivAt (fun u => solution u i) (fieldValue (stability.source.equation i) (solution t)) t

def SegmentEnclosure {model : Model} (stability : CheckedStability model) (checked : SegmentDefects) (bound : Envelope)
    (solution : ℝ → Fin model.states.length → ℝ) : Prop :=
  let duration := segmentSpan checked.segment
  (∀ t ∈ Icc 0 duration, StrictInside stability.source.state (solution t)) ∧
  (∀ t ∈ Icc 0 duration, ∀ i, |solution t i - segmentCandidate checked.segment t i| ≤
    (stability.source.state i).scale * (bound.tube : ℝ)) ∧
  ∀ i, |solution duration i - segmentCandidate checked.segment duration i| ≤
    (stability.source.state i).scale * (bound.endpoint : ℝ)

/-- The rounded whole-step tube removes the a priori state-box premise of
the differential comparison. The endpoint retains its own rounded radius. -/
theorem interiorTube_encloses {model : Model} (stability : CheckedStability model) (checked : SegmentDefects)
    (incoming : Rat) (bound : Envelope) (solution : ℝ → Fin model.states.length → ℝ)
    (positive : 0 < segmentSpan checked.segment) (comparison : SegmentComparisonSound stability checked)
    (rounded : EnvelopeSound stability.upper (checked.segment.interval.2 - checked.segment.interval.1)
      incoming (checked.weightedDefect model) bound)
    (interior : (stageReport model checked bound).interiorChecked = true)
    (equation : EquationInBox stability solution (segmentSpan checked.segment))
    (start : ∀ i, |solution 0 i - segmentCandidate checked.segment 0 i| ≤
      (stability.source.state i).scale * (incoming : ℝ)) : SegmentEnclosure stability checked bound solution := by
  let duration := segmentSpan checked.segment
  let scale := fun i => ((stability.source.state i).scale : ℝ)
  have scalePositive (i : Fin model.states.length) : 0 < scale i :=
    Rat.cast_pos.mpr (stability.source.scale_positive i)
  have incomingNonnegative : (0 : ℝ) ≤ incoming :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (start stability.first)) (scalePositive stability.first)
  have incomingInTube : (incoming : ℝ) ≤ bound.tube := by
    have zeroMem : (0 : ℝ) ∈ Icc 0 duration := ⟨le_rfl, positive.le⟩
    simpa only [comparison_zero] using rounded.2 0 zeroMem
  have radiusNonnegative : (0 : ℝ) ≤ bound.tube := incomingNonnegative.trans incomingInTube
  have candidateInside (t : ℝ) (ht : t ∈ Icc 0 duration) : Inside stability.source.state (segmentCandidate checked.segment t) :=
    (weightedBoxInterior stability checked bound positive interior (segmentCandidate checked.segment t) ht
      (fun i => by simpa only [sub_self, abs_zero] using mul_nonneg radiusNonnegative (scalePositive i).le)).inside
  have zeroMem : (0 : ℝ) ∈ Icc 0 duration := ⟨le_rfl, positive.le⟩
  have startStrict : StrictInside stability.source.state (solution 0) :=
    weightedBoxInterior stability checked bound positive interior (solution 0) zeroMem (fun i => by
      rw [mul_comm]
      exact (start i).trans (mul_le_mul_of_nonneg_left incomingInTube (scalePositive i).le))
  have prefixBound (endTime : ℝ) (within : endTime ∈ Icc 0 duration)
      (inside : ∀ t ∈ Icc 0 endTime, Inside stability.source.state (solution t))
      (i : Fin model.states.length) (t : ℝ) (ht : t ∈ Icc 0 endTime) :=
    comparison solution incoming endTime within.2
      (fun j => (equation.1 j).mono (Icc_subset_Icc_right within.2))
      (fun j t ht => equation.2 j t ⟨ht.1, ht.2.trans_le within.2⟩ (inside t ⟨ht.1.le, ht.2.le⟩))
      inside (fun t ht => candidateInside t ⟨ht.1, ht.2.trans within.2⟩) start i t ht
  have safe : ∀ t ∈ Icc 0 duration, StrictInside stability.source.state (solution t) :=
    no_first_exit stability.source.state solution duration equation.1 startStrict (fun t ht inside =>
      weightedBoxInterior stability checked bound positive interior (solution t) ht (fun i => by
        rw [mul_comm]
        exact (prefixBound t ht inside i t ⟨ht.1, le_rfl⟩).trans
          (mul_le_mul_of_nonneg_left (rounded.2 t ht) (scalePositive i).le)))
  have fullMem : duration ∈ Icc 0 duration := ⟨positive.le, le_rfl⟩
  have estimate := prefixBound duration fullMem (fun t ht => (safe t ht).inside)
  refine ⟨safe, ?_, ?_⟩
  · intro t ht i
    exact (estimate i t ht).trans (mul_le_mul_of_nonneg_left (rounded.2 t ht) (scalePositive i).le)
  · intro i
    exact (estimate i duration fullMem).trans (mul_le_mul_of_nonneg_left rounded.1 (scalePositive i).le)

/-- Accepted rows transfer the independently rounded endpoint radius to the
next row. A failed interior row contributes no trajectory enclosure. -/
def PrefixEnclosures {model : Model} (stability : CheckedStability model) :
    List SegmentDefects → List Stage → Rat → Prop
  | _, [], _ => True
  | [], _ :: _, _ => False
  | checked :: rest, stage :: later, incoming =>
    (stage.interiorChecked = true →
      ∀ solution : ℝ → Fin model.states.length → ℝ,
        EquationInBox stability solution (segmentSpan checked.segment) →
        (∀ i, |solution 0 i - segmentCandidate checked.segment 0 i| ≤ (stability.source.state i).scale * (incoming : ℝ)) →
        SegmentEnclosure stability checked stage.envelope solution) ∧
    PrefixEnclosures stability rest later stage.envelope.endpoint

private theorem transport_tubes {model : Model} (stability : CheckedStability model) {segments : List SegmentDefects}
    {incoming : Rat} {result : Transport} (transport : TransportSound model stability.upper segments incoming result)
    (sound : ∀ checked ∈ segments, 0 < segmentSpan checked.segment ∧ SegmentComparisonSound stability checked) :
    PrefixEnclosures stability segments result.stages incoming := by
  revert sound
  induction transport with
  | complete => intro _; trivial
  | growth => intro _; trivial
  | domain checked rest opening duration bound span accepted enclosed outside =>
    intro _
    refine ⟨?_, by cases rest <;> trivial⟩
    intro agrees
    rw [outside] at agrees
    contradiction
  | step checked rest opening duration bound span accepted enclosed inside later continued ih =>
    intro sound
    obtain ⟨positive, comparison⟩ := sound checked List.mem_cons_self
    have rounded : EnvelopeSound stability.upper (checked.segment.interval.2 - checked.segment.interval.1)
        opening (checked.weightedDefect model) bound := span ▸ enclosed
    exact ⟨fun _ solution equation start => interiorTube_encloses stability checked opening bound solution
      positive comparison rounded inside equation start,
      ih (fun segment member => sound segment (List.mem_cons_of_mem _ member))⟩

theorem checkedTransport_tubes {model : Model} (stability : CheckedStability model) {request : Request}
    {trajectory : Trajectory} {segments : List SegmentDefects} {incoming : Rat} {result : Transport}
    (defects : RunDefectsSound model request trajectory segments)
    (transport : TransportSound model stability.upper segments incoming result) :
    PrefixEnclosures stability segments result.stages incoming := by
  apply transport_tubes stability transport
  intro checked member
  obtain ⟨_, _, issued, _⟩ := defects
  obtain ⟨segment, _, accepted⟩ := SciCert.Wire.Fields.mapM_member_input issued member
  obtain ⟨source, ordered, _, _, _⟩ := segmentDefects_source accepted
  refine ⟨?_, acceptedSegment_comparison stability accepted⟩
  rw [source]
  unfold segmentSpan
  exact_mod_cast sub_pos.mpr ordered

def onSegment {n : Nat} (solution : ℝ → Fin n → ℝ) (segment : Segment) (elapsed : ℝ) : Fin n → ℝ :=
  solution ((segment.interval.1 : ℝ) + elapsed)

def OpeningWithin {model : Model} (stability : CheckedStability model) (solution : ℝ → Fin model.states.length → ℝ)
    (segments : List SegmentDefects) (incoming : Rat) : Prop :=
  match segments with
  | [] => True
  | checked :: _ => ∀ i, |onSegment solution checked.segment 0 i - segmentCandidate checked.segment 0 i| ≤
      (stability.source.state i).scale * (incoming : ℝ)

def RegisteredInitial {model : Model} (request : Request) (point : Fin model.states.length → ℝ) : Prop :=
  ∀ i, ∃ band, request.initial[i.val]? = some band ∧ (band.1 : ℝ) ≤ point i ∧ point i ≤ (band.2 : ℝ)

theorem openingWithin_of_initial {model : Model} (stability : CheckedStability model) {request : Request}
    {trajectory : Trajectory} {rows : List SegmentDefects} (defects : RunDefectsSound model request trajectory rows)
    (solution : ℝ → Fin model.states.length → ℝ)
    (initial : RegisteredInitial (model := model) request (solution request.horizon.1)) :
    OpeningWithin stability solution rows (initialRadius model request trajectory) := by
  cases rows with
  | nil => trivial
  | cons first rest =>
    obtain ⟨_, startsAt, _, openValues⟩ := runDefects_cover defects
    have time := Option.some.inj (show some first.segment.interval.1 = some request.horizon.1 from startsAt)
    have values := Option.some.inj (show some first.segment.left = some trajectory.openingValues from openValues)
    intro i
    obtain ⟨band, exactBand, bounds⟩ := initial i
    have enclosed := initialRadius_contains stability request trajectory i exactBand bounds
    simpa only [onSegment, time, add_zero, segmentCandidate, zero_div, normalizedPoint, mul_zero, values] using enclosed

def EnclosedRun {model : Model} (stability : CheckedStability model) (solution : ℝ → Fin model.states.length → ℝ) :
    List SegmentDefects → List Stage → Prop
  | [], [] => True
  | checked :: rest, stage :: later =>
    SegmentEnclosure stability checked stage.envelope (onSegment solution checked.segment) ∧
      EnclosedRun stability solution rest later
  | _, _ => False

theorem EnclosedRun.segment_inside {model : Model} {stability : CheckedStability model}
    {solution : ℝ → Fin model.states.length → ℝ} {rows : List SegmentDefects} {stages : List Stage}
    (enclosed : EnclosedRun stability solution rows stages) {row : SegmentDefects} (member : row ∈ rows)
    {time : ℝ} (within : time ∈ Icc (row.segment.interval.1 : ℝ) (row.segment.interval.2 : ℝ)) :
    StrictInside stability.source.state (solution time) := by
  induction rows generalizing stages with
  | nil => simp at member
  | cons first rest ih =>
    cases stages with
    | nil => exact False.elim enclosed
    | cons stage later =>
      rcases List.mem_cons.mp member with same | tail
      · subst row
        let elapsed := time - (first.segment.interval.1 : ℝ)
        have bounds : elapsed ∈ Icc 0 (segmentSpan first.segment) := by
          refine ⟨sub_nonneg.mpr within.1, ?_⟩
          unfold elapsed segmentSpan
          rw [Rat.cast_sub]
          exact sub_le_sub_right within.2 _
        have time_eq : (first.segment.interval.1 : ℝ) + elapsed = time := by
          dsimp [elapsed]
          ring
        simpa only [onSegment, time_eq] using enclosed.1.1 elapsed bounds
      · exact ih (stages := later) enclosed.2 tail

private theorem linked_covers_time {first : Segment} {rest : List Segment} {finish : Rat}
    (linked : LinkedSegments (first :: rest))
    (ordered : ∀ row ∈ first :: rest, row.interval.1 ≤ row.interval.2)
    (terminal : (first :: rest).getLast?.map (fun row => row.interval.2) = some finish) :
    ∀ time : ℝ, time ∈ Icc (first.interval.1 : ℝ) (finish : ℝ) ↔
      ∃ row ∈ first :: rest, time ∈ Icc (row.interval.1 : ℝ) (row.interval.2 : ℝ) := by
  induction rest generalizing first with
  | nil =>
    have same := Option.some.inj (show some first.interval.2 = some finish from terminal)
    subst finish
    intro time
    constructor
    · exact fun ht => ⟨first, List.mem_cons_self, ht⟩
    · rintro ⟨row, member, ht⟩
      rcases List.mem_singleton.mp member with rfl
      exact ht
  | cons next rest ih =>
    obtain ⟨knot, _, linkedTail⟩ := linked
    have tail := ih (first := next) linkedTail (fun row hm => ordered row (List.mem_cons_of_mem _ hm))
      (by simpa only [List.getLast?_cons_cons] using terminal)
    have startsBeforeKnot : (first.interval.1 : ℝ) ≤ (next.interval.1 : ℝ) := by
      rw [← knot]
      exact Rat.cast_le.mpr (ordered first List.mem_cons_self)
    have knotBeforeFinish : (next.interval.1 : ℝ) ≤ (finish : ℝ) :=
      ((tail _).mpr ⟨next, List.mem_cons_self, le_rfl,
        Rat.cast_le.mpr (ordered next (List.mem_cons_of_mem _ List.mem_cons_self))⟩).2
    intro time
    constructor
    · intro ht
      by_cases before : time ≤ (next.interval.1 : ℝ)
      · exact ⟨first, List.mem_cons_self, ht.1, by simpa only [knot] using before⟩
      · obtain ⟨row, member, inRow⟩ := (tail time).mp ⟨(lt_of_not_ge before).le, ht.2⟩
        exact ⟨row, List.mem_cons_of_mem _ member, inRow⟩
    · rintro ⟨row, member, atRow⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨atRow.1, (by simpa only [knot] using atRow.2 : time ≤ (next.interval.1 : ℝ)).trans knotBeforeFinish⟩
      · have ht := (tail time).mpr ⟨row, later, atRow⟩
        exact ⟨startsBeforeKnot.trans ht.1, ht.2⟩

/-- The ordered, exactly joined reconstruction covers the real request horizon. -/
theorem runDefects_covers_time {model : Model} {request : Request} {trajectory : Trajectory} {rows : List SegmentDefects}
    (defects : RunDefectsSound model request trajectory rows) (time : ℝ) :
    time ∈ Icc (request.horizon.1 : ℝ) (request.horizon.2 : ℝ) ↔
      ∃ row ∈ rows, time ∈ Icc (row.segment.interval.1 : ℝ) (row.segment.interval.2 : ℝ) := by
  obtain ⟨linked, startsAt, stopsAt, _⟩ := runDefects_cover defects
  cases rows with
  | nil => simp at startsAt
  | cons first rest =>
    have start := Option.some.inj (show some first.segment.interval.1 = some request.horizon.1 from startsAt)
    have cover := linked_covers_time linked (fun segment member => by
      change segment ∈ (first :: rest).map SegmentDefects.segment at member
      obtain ⟨row, inRun, rfl⟩ := List.mem_map.mp member
      exact (runDefects_ordered defects row inRun).le) stopsAt time
    constructor
    · intro onHorizon
      obtain ⟨segment, member, atSegment⟩ := cover.mp (by simpa only [start] using onHorizon)
      change segment ∈ (first :: rest).map SegmentDefects.segment at member
      obtain ⟨row, inRun, rfl⟩ := List.mem_map.mp member
      exact ⟨row, inRun, atSegment⟩
    · rintro ⟨row, inRun, atSegment⟩
      have within := cover.mpr ⟨row.segment, List.mem_map.mpr ⟨row, inRun, rfl⟩, atSegment⟩
      simpa only [start] using within

private theorem sharedKnot_value {n : Nat} (before after : Segment) (same : before.right = after.left)
    (positive : 0 < segmentSpan before) (i : Fin n) :
    segmentCandidate before (segmentSpan before) i = segmentCandidate after 0 i := by
  simp only [segmentCandidate, normalizedPoint, div_self positive.ne', zero_div, mul_zero, add_zero, mul_one, same] <;> ring

private theorem sharedKnot_time {n : Nat} (solution : ℝ → Fin n → ℝ) (before after : Segment)
    (same : before.interval.2 = after.interval.1) :
    onSegment solution before (segmentSpan before) = onSegment solution after 0 := by
  have stop : (before.interval.1 : ℝ) + segmentSpan before = (after.interval.1 : ℝ) := by
    simp only [segmentSpan, Rat.cast_sub, same] <;> ring
  simp only [onSegment, stop, add_zero]

private theorem complete_path {model : Model} (stability : CheckedStability model)
    (solution : ℝ → Fin model.states.length → ℝ) {segments : List SegmentDefects} {incoming : Rat} {result : Transport}
    (transport : TransportSound model stability.upper segments incoming result)
    (tubes : PrefixEnclosures stability segments result.stages incoming)
    (linked : LinkedSegments (segments.map SegmentDefects.segment))
    (ordered : ∀ row ∈ segments, 0 < segmentSpan row.segment)
    (equation : ∀ row ∈ segments, EquationInBox stability (onSegment solution row.segment) (segmentSpan row.segment))
    (opening : OpeningWithin stability solution segments incoming) (complete : result.stop = Stop.complete) :
    EnclosedRun stability solution segments result.stages := by
  revert tubes linked ordered equation opening complete
  induction transport with
  | complete => intros; trivial
  | growth => intros; contradiction
  | domain => intros; contradiction
  | step checked rest incoming duration bound span accepted enclosed inside later followed ih =>
    intro tubes linked ordered equation opening complete
    have here := tubes.1 inside (onSegment solution checked.segment) (equation checked List.mem_cons_self) opening
    have nextOpening : OpeningWithin stability solution rest bound.endpoint := by
      cases rest with
      | nil => trivial
      | cons next remaining =>
        obtain ⟨sameTime, sameValue, _⟩ := linked
        intro i
        have incomingAtKnot := here.2.2 i
        rw [sharedKnot_time solution checked.segment next.segment sameTime,
          sharedKnot_value checked.segment next.segment sameValue (ordered checked List.mem_cons_self) i] at incomingAtKnot
        exact incomingAtKnot
    have tailLinked : LinkedSegments (rest.map SegmentDefects.segment) := by
      cases rest with
      | nil => trivial
      | cons next remaining => exact linked.2.2
    exact ⟨here, ih tubes.2 tailLinked (fun row member => ordered row (List.mem_cons_of_mem _ member))
      (fun row member => equation row (List.mem_cons_of_mem _ member)) nextOpening complete⟩

/-- One absolute-time solution is enclosed across the original retained
segments of a completed run. The tube proof transfers the rounded endpoint
bound at each exact shared knot. The horizon is the original request's. -/
theorem completedRun_encloses {model : Model} (stability : CheckedStability model) {request : Request}
    {trajectory : Trajectory} {segments : List SegmentDefects} {incoming : Rat} {result : Transport}
    (defects : RunDefectsSound model request trajectory segments)
    (transport : TransportSound model stability.upper segments incoming result)
    (solution : ℝ → Fin model.states.length → ℝ)
    (equation : ∀ row ∈ segments, EquationInBox stability (onSegment solution row.segment) (segmentSpan row.segment))
    (opening : OpeningWithin stability solution segments incoming) (complete : result.stop = Stop.complete) :
    (segments.head?.map (fun checked => checked.segment.interval.1)) = some request.horizon.1 ∧
    (segments.getLast?.map (fun checked => checked.segment.interval.2)) = some request.horizon.2 ∧
    EnclosedRun stability solution segments result.stages := by
  obtain ⟨linked, startsAt, stopsAt, _⟩ := runDefects_cover defects
  have ordered (checked : SegmentDefects) (member : checked ∈ segments) : 0 < segmentSpan checked.segment := by
    unfold segmentSpan
    exact_mod_cast sub_pos.mpr (runDefects_ordered defects checked member)
  refine ⟨?_, ?_, complete_path stability solution transport (checkedTransport_tubes stability defects transport)
    linked ordered equation opening complete⟩
  · simpa only [List.head?_map, Option.map_map, Function.comp_def] using startsAt
  · simpa only [List.getLast?_map, Option.map_map, Function.comp_def] using stopsAt

def RunContinuationSound {model : Model} (stability : CheckedStability model) (request : Request) (trajectory : Trajectory)
    (segments : List SegmentDefects) (result : Transport) : Prop :=
  PrefixEnclosures stability segments result.stages (initialRadius model request trajectory) ∧
  ∀ solution : ℝ → Fin model.states.length → ℝ,
    (∀ row ∈ segments, EquationInBox stability (onSegment solution row.segment) (segmentSpan row.segment)) →
    RegisteredInitial (model := model) request (solution request.horizon.1) → result.stop = Stop.complete →
    (segments.head?.map (fun row => row.segment.interval.1)) = some request.horizon.1 ∧
    (segments.getLast?.map (fun row => row.segment.interval.2)) = some request.horizon.2 ∧
    EnclosedRun stability solution segments result.stages

theorem runContinuation_of_checks {model : Model} (stability : CheckedStability model) {request : Request}
    {trajectory : Trajectory} {segments : List SegmentDefects} {result : Transport}
    (defects : RunDefectsSound model request trajectory segments)
    (transport : TransportSound model stability.upper segments (initialRadius model request trajectory) result) :
    RunContinuationSound stability request trajectory segments result :=
  ⟨checkedTransport_tubes stability defects transport, fun solution equation initial complete =>
    completedRun_encloses stability defects transport solution equation
      (openingWithin_of_initial stability defects solution initial) complete⟩

end

#print axioms interiorTube_encloses
#print axioms checkedTransport_tubes
#print axioms openingWithin_of_initial
#print axioms runDefects_covers_time
#print axioms completedRun_encloses
#print axioms runContinuation_of_checks

end SciCert.Dynamics.NonlinearMultirateContinuation
