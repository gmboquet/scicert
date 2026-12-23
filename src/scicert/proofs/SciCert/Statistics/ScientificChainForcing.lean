import SciCert.Dynamics.AffineMultirateSchedule
import SciCert.Statistics.ScientificChainFossil

namespace SciCert.Statistics.ScientificChainForcing

open Set SciCert.Wire SciCert.Wire.Fields SciCert.Dynamics.AffineMultirateSchedule
open SciCert.Dynamics.ForcedMultirateHistory (AffineSegment Point RealPoint)
open ScientificChainObservations

structure ForcingReadout where
  stageIndex : Nat
  microIndex : Nat
  fastState : ℚ
  mapped : ℚ
  time : Option ℚ
  error : Option ℚ
  enclosure : Option Band
  deriving DecidableEq

structure WindowReadout where
  interval : Band
  nominal : Band
  timeVariation : ℚ
  numericalError : ℚ
  deriving DecidableEq

structure ForcingReport where
  trajectoryError : ℚ
  accuracyMet : Bool
  inverse : ForcingReadout
  heldOut : ForcingReadout
  window : Option WindowReadout
  deriving DecidableEq

private def expand (band : Band) (radius : ℚ) : Band :=
  (band.1 - radius, band.2 + radius)

private def hull (left right : Band) : Band :=
  (min left.1 right.1, max left.2 right.2)

private def around (center : ℚ) (band : Band) : ℚ :=
  max |band.1 - center| |band.2 - center|

/-- The published interval and radius both bound the same forcing value. -/
structure ForcingReadout.Contains (report : ForcingReadout) (value : ℝ) : Prop where
  interval : ∃ band, report.enclosure = some band ∧ value ∈ realBand band
  radius : ∃ radius, report.error = some radius ∧ |value - (report.mapped : ℝ)| ≤ (radius : ℝ)

private theorem symm_radius {center radius : ℚ} {value : ℝ}
    (within : value ∈ realBand (expand (center, center) radius)) :
    |value - (center : ℝ)| ≤ (radius : ℝ) := by
  have lo := within.1
  have hi := within.2
  change (((center - radius : ℚ) : ℝ) ≤ value) at lo
  change (value ≤ ((center + radius : ℚ) : ℝ)) at hi
  simp only [Rat.cast_sub] at lo
  simp only [Rat.cast_add] at hi
  exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩

private theorem around_radius (center : ℚ) {band : Band} {value : ℝ}
    (within : value ∈ realBand band) : |value - (center : ℝ)| ≤ (around center band : ℝ) := by
  let c : ℝ := center
  let lo : ℝ := band.1
  let hi : ℝ := band.2
  have upper := (sub_le_sub_right within.2 c).trans ((le_abs_self (hi - c)).trans (le_max_right |lo - c| |hi - c|))
  have lower := (neg_le_neg (le_max_left |lo - c| |hi - c|)).trans
    ((neg_abs_le (lo - c)).trans (sub_le_sub_right within.1 c))
  simpa only [around, Rat.cast_max, Rat.cast_abs, Rat.cast_sub, c, lo, hi] using abs_le.mpr ⟨lower, upper⟩

/-- Any signed gain carries the same published absolute radius into its
    affine contribution. -/
theorem ForcingReadout.gain_error {report : ForcingReadout} {value : ℝ} {radius : ℚ}
    (contains : report.Contains value) (recorded : report.error = some radius) (gain : ℚ) :
    |(gain : ℝ) * (value - (report.mapped : ℝ))| ≤ ((|gain| * radius : ℚ) : ℝ) := by
  obtain ⟨actual, found, bounded⟩ := contains.radius
  have same : actual = radius := Option.some.inj (found.symm.trans recorded)
  subst actual
  rw [abs_mul, Rat.cast_mul, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left bounded (abs_nonneg _)

private def bandSubset (a b : Band) : Prop := b.1 ≤ a.1 ∧ a.2 ≤ b.2

private theorem bandSubset.trans {a b c : Band} (ab : bandSubset a b) (bc : bandSubset b c) :
    bandSubset a c := ⟨bc.1.trans ab.1, ab.2.trans bc.2⟩

private theorem bandSubset.mem {a b : Band} {x : ℝ}
    (ab : bandSubset a b) (inA : x ∈ realBand a) : x ∈ realBand b := by
  have lo : (b.1 : ℝ) ≤ a.1 := by exact_mod_cast ab.1
  have hi : (a.2 : ℝ) ≤ b.2 := by exact_mod_cast ab.2
  exact ⟨lo.trans inA.1, inA.2.trans hi⟩

private theorem left_hull (a b : Band) : bandSubset a (hull a b) :=
  ⟨min_le_left _ _, le_max_left _ _⟩

private theorem right_hull (a b : Band) : bandSubset b (hull a b) :=
  ⟨min_le_right _ _, le_max_right _ _⟩

private theorem subset_fold_hull {α : Type} (band : α → Band) (merge : α → α → α)
    (merged : ∀ a b, band (merge a b) = hull (band a) (band b))
    (first : α) (rest : List α) {piece : α} (member : piece ∈ first :: rest) :
    bandSubset (band piece) (band (rest.foldl merge first)) := by
  induction rest generalizing first piece with
  | nil =>
    have eq : piece = first := by simpa using member
    subst piece
    exact ⟨le_rfl, le_rfl⟩
  | cons next rest ih =>
    change bandSubset (band piece) (band (rest.foldl merge (merge first next)))
    rcases List.mem_cons.mp member with same | later
    · subst piece
      have forward := ih (merge first next) (piece := merge first next) (by simp)
      exact bandSubset.trans (by rw [merged]; exact left_hull _ _) forward
    · rcases List.mem_cons.mp later with same | tail
      · subst piece
        have forward := ih (merge first next) (piece := merge first next) (by simp)
        exact bandSubset.trans (by rw [merged]; exact right_hull _ _) forward
      · exact ih (merge first next) (piece := piece) (List.mem_cons_of_mem _ tail)

theorem affine_window_extrema (left right t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    min left right ≤ left + t * (right - left) ∧ left + t * (right - left) ≤ max left right := by
  rcases le_total left right with ascending | descending
  · rw [min_eq_left ascending, max_eq_right ascending]
    have difference := sub_nonneg.mpr ascending
    constructor <;> nlinarith [mul_nonneg lo difference, mul_nonneg (sub_nonneg.mpr hi) difference]
  · rw [min_eq_right descending, max_eq_left descending]
    have difference := sub_nonneg.mpr descending
    constructor <;> nlinarith [mul_nonneg lo difference, mul_nonneg (sub_nonneg.mpr hi) difference]

/-- A clipped segment's exact affine readout and its checked path error
    enclose the mapped fast coordinate of the same ODE solution. -/
theorem clipped_fast_band_encloses (segment : AffineSegment) (lo hi scale offset error : ℚ)
    (scaleNonnegative : 0 ≤ scale) {t : ℝ} {point : RealPoint}
    (inside : t ∈ Icc (lo : ℝ) (hi : ℝ)) (bounded : dist (segment.realAt t) point ≤ (error : ℝ)) :
    let a := (segment.at lo).fast
    let b := (segment.at hi).fast
    ((scale * min a b + offset - scale * error : ℚ) : ℝ) ≤ (scale : ℝ) * point.2 + offset ∧
      (scale : ℝ) * point.2 + offset ≤ ((scale * max a b + offset + scale * error : ℚ) : ℝ) := by
  let value := fun time : ℝ => (segment.realAt time).2
  have formula (time : ℝ) : value time =
      (segment.initial.fast : ℝ) + (time - (segment.start : ℝ)) * (segment.velocity.fast : ℝ) := by
    simp [value, AffineSegment.realAt, Point.real, smul_eq_mul]
  have gridValue (time : ℚ) : ((segment.at time).fast : ℝ) = value (time : ℝ) := by
    simp only [value, segment.realAt_cast, Point.real]
  have nominal : min (value (lo : ℝ)) (value (hi : ℝ)) ≤ value t ∧
      value t ≤ max (value (lo : ℝ)) (value (hi : ℝ)) := by
    by_cases rising : 0 ≤ (segment.velocity.fast : ℝ)
    · have left : value (lo : ℝ) ≤ value t := by
        simp only [formula]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right inside.1 _) rising) _
      have right : value t ≤ value (hi : ℝ) := by
        simp only [formula]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_right inside.2 _) rising) _
      exact ⟨(min_le_left _ _).trans left, right.trans (le_max_right _ _)⟩
    · have falling := le_of_not_ge rising
      have left : value (hi : ℝ) ≤ value t := by
        simp only [formula]
        exact add_le_add_left (mul_le_mul_of_nonpos_right (sub_le_sub_right inside.2 _) falling) _
      have right : value t ≤ value (lo : ℝ) := by
        simp only [formula]
        exact add_le_add_left (mul_le_mul_of_nonpos_right (sub_le_sub_right inside.1 _) falling) _
      exact ⟨(min_le_right _ _).trans left, right.trans (le_max_left _ _)⟩
  have component : |value t - point.2| ≤ (error : ℝ) := by
    simp only [Prod.dist_eq, Real.dist_eq, max_le_iff] at bounded
    exact bounded.2
  have bounds := abs_le.mp component
  have nonnegative : 0 ≤ (scale : ℝ) := by exact_mod_cast scaleNonnegative
  have lower : min (value (lo : ℝ)) (value (hi : ℝ)) - error ≤ point.2 := by
    linarith [nominal.1, bounds.2]
  have upper : point.2 ≤ max (value (lo : ℝ)) (value (hi : ℝ)) + error := by
    linarith [nominal.2, bounds.1]
  dsimp only
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_min, Rat.cast_max, gridValue]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left lower nonnegative]
  · linarith only [mul_le_mul_of_nonneg_left upper nonnegative]

private def fastKnot (stage : CheckedStage) (index : Nat) : ℚ :=
  stage.start + (stage.finish - stage.start) * (index : ℚ) / (stage.microSteps : ℚ)

private def readout (stages : List CheckedStage) (selection : Fields) (scale offset : ℚ)
    (includeTime propagate : Bool) : Option ForcingReadout := do
  let stageValue ← field? selection "stage_index"
  let stageIndex ← natural? 512 stageValue
  let microValue ← field? selection "micro_state_index"
  let microIndex ← natural? 64 microValue
  let stage ← stages[stageIndex]?
  let fast ← stage.fast[microIndex]?
  let time := fastKnot stage microIndex
  let segment ← stage.segments.find? (fun row => decide (row.start ≤ time ∧ time ≤ row.finish ∧ time ≤ stage.finish))
  guard ((segment.at time).fast = fast)
  let mapped := scale * fast + offset
  let radius := scale * stage.error
  return ⟨stageIndex, microIndex, fast, mapped,
    if includeTime then some time else none,
    if propagate then some radius else none,
    if propagate then some (expand (mapped, mapped) radius) else none⟩

def ForcingReadout.AnchorEncloses (report : ForcingReadout) (scale offset : ℚ)
    (solution : ℝ → RealPoint) : Prop :=
  match report.error with
  | none => True
  | some _ =>
    ∃ time, report.time = some time ∧
      report.Contains ((scale : ℝ) * (solution (time : ℝ)).2 + offset)

private theorem readout_encloses {stages : List CheckedStage} {selection : Fields} {scale offset : ℚ}
    {includeTime propagate : Bool} (hasTime : propagate = true → includeTime = true)
    {report : ForcingReadout} (accepted : readout stages selection scale offset includeTime propagate = some report)
    (nonnegative : 0 ≤ scale) {solution : ℝ → RealPoint}
    (enclosed : ∀ stage ∈ stages, stage.Encloses solution) :
    report.AnchorEncloses scale offset solution := by
  unfold readout at accepted
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨microIndex, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨stage, fromStages, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨fast, _, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  let time := fastKnot stage microIndex
  obtain ⟨segment, fromSegments, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨passed, anchored, output⟩ := Option.bind_eq_some_iff.mp accepted
  have published := Option.some.inj output
  rw [← published]
  cases propagate with
  | false => trivial
  | true =>
    have publishesTime := hasTime rfl
    have timePublished : (if includeTime then some time else none) = some time := by
      simp [publishesTime]
    have fastMatches : (segment.at time).fast = fast := by
      change (guard ((segment.at time).fast = fast) : Option Unit) = some passed at anchored
      by_contra different
      simp [guard, different] at anchored
    have selectedSegment := List.find?_some fromSegments
    have inside : segment.start ≤ time ∧ time ≤ segment.finish ∧ time ≤ stage.finish :=
      of_decide_eq_true selectedSegment
    have inSegment : (time : ℝ) ∈ Icc (segment.start : ℝ) (segment.finish : ℝ) :=
      ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2.1⟩
    have inStage : (time : ℝ) ≤ (stage.finish : ℝ) := by exact_mod_cast inside.2.2
    have near := (enclosed stage (List.mem_of_getElem? fromStages)).1
      segment (List.mem_of_find?_eq_some fromSegments) _ inSegment inStage
    have bounds := clipped_fast_band_encloses segment time time scale offset stage.error nonnegative
      (show (time : ℝ) ∈ Icc (time : ℝ) (time : ℝ) from ⟨le_rfl, le_rfl⟩) near
    let center := scale * fast + offset
    let radius := scale * stage.error
    have within : (scale : ℝ) * (solution (time : ℝ)).2 + offset ∈
        realBand (expand (center, center) radius) := by
      simpa [realBand, expand, center, radius, fastMatches] using bounds
    exact ⟨time, timePublished, ⟨_, rfl, within⟩, ⟨radius, rfl, symm_radius within⟩⟩

private def clippedMicrostep (window : Band) (segment : AffineSegment) : Option Band :=
  let lo := max segment.start window.1
  let hi := min segment.finish window.2
  if lo ≤ hi then
    let initial := (segment.at lo).fast
    let final := (segment.at hi).fast
    some (min initial final, max initial final)
  else
    none

private def windowPiece (window : Band) (scale offset : ℚ) (stage : CheckedStage) :
    Option (Band × Band × ℚ) := do
  let first :: rest := stage.segments.filterMap (clippedMicrostep window) | none
  let nominal := mapBand scale offset (rest.foldl hull first)
  let radius := scale * stage.error
  return (nominal, expand nominal radius, radius)

private def windowStages (window : Band) (stages : List CheckedStage) : List CheckedStage :=
  if window.1 = window.2 then
    (stages.find? fun stage => decide (stage.start ≤ window.1) && decide (window.2 ≤ stage.finish)).toList
  else
    stages.filter fun stage => decide (max stage.start window.1 < min stage.finish window.2)

private theorem windowStages_member {window : Band} {stages : List CheckedStage}
    {stage : CheckedStage} (selected : stage ∈ windowStages window stages) : stage ∈ stages := by
  unfold windowStages at selected
  split at selected
  · cases found : stages.find? (fun row => decide (row.start ≤ window.1) && decide (window.2 ≤ row.finish)) with
    | none => simp [found] at selected
    | some picked =>
      have same : stage = picked := by simpa [found] using selected
      subst stage
      exact List.mem_of_find?_eq_some found
  · exact (List.mem_filter.mp selected).1

/-- The selected stages must cover the entire real window. Traversal follows
    their registered order and accepts exact contacts between consecutive stages. -/
private def coversWindow (cursor finish : ℚ) : List CheckedStage → Bool
  | [] => false
  | stage :: rest =>
    if stage.start ≤ cursor ∧ cursor ≤ stage.finish then
      if finish ≤ stage.finish then true else coversWindow stage.finish finish rest
    else false

private theorem coversWindow_sound {cursor finish : ℚ} {stages : List CheckedStage}
    (covered : coversWindow cursor finish stages = true) {t : ℝ}
    (inside : t ∈ realBand (cursor, finish)) :
    ∃ stage ∈ stages, t ∈ realBand (stage.start, stage.finish) := by
  induction stages generalizing cursor with
  | nil => simp [coversWindow] at covered
  | cons stage rest ih =>
    by_cases starts : stage.start ≤ cursor ∧ cursor ≤ stage.finish
    · have preceding : (stage.start : ℝ) ≤ cursor := by exact_mod_cast starts.1
      have lo := preceding.trans inside.1
      by_cases ends : finish ≤ stage.finish
      · have hi : t ≤ (stage.finish : ℝ) :=
          inside.2.trans (by exact_mod_cast ends : (finish : ℝ) ≤ stage.finish)
        exact ⟨stage, by simp, lo, hi⟩
      · by_cases here : t ≤ (stage.finish : ℝ)
        · exact ⟨stage, by simp, lo, here⟩
        · have tail : coversWindow stage.finish finish rest = true := by
            simpa [coversWindow, starts, ends] using covered
          obtain ⟨found, member, span⟩ := ih tail ⟨le_of_lt (lt_of_not_ge here), inside.2⟩
          exact ⟨found, List.mem_cons_of_mem _ member, span⟩
    · simp [coversWindow, starts] at covered

private abbrev WindowPiece := Band × Band × ℚ

private def mergeWindow (left right : WindowPiece) : WindowPiece :=
  (hull left.1 right.1, hull left.2.1 right.2.1, max left.2.2 right.2.2)

private def composeWindow (window : Band) (anchor : ℚ) : List WindowPiece → Option (WindowReadout × Band)
  | [] => none
  | first :: rest =>
    let result := rest.foldl mergeWindow first
    some (⟨window, result.1, around anchor result.1, result.2.2⟩, result.2.1)

private def validWindow (checked : CheckedSchedule) (window : Band) : Prop :=
  checked.start ≤ window.1 ∧ window.1 ≤ window.2 ∧ window.2 ≤ checked.finish ∧
    coversWindow window.1 window.2 (windowStages window checked.stages) = true

private instance (checked : CheckedSchedule) (window : Band) : Decidable (validWindow checked window) := by
  unfold validWindow
  infer_instance

private def windowReadout (checked : CheckedSchedule) (window : Band) (scale offset anchor : ℚ) :
    Option (WindowReadout × Band) :=
  if validWindow checked window then
    ((windowStages window checked.stages).mapM (windowPiece window scale offset)).bind (composeWindow window anchor)
  else none

private theorem map_expand_subset (scale offset radius : ℚ) (nonnegative : 0 ≤ scale)
    {a b : Band} (sub : bandSubset a b) :
    bandSubset (expand (mapBand scale offset a) radius) (expand (mapBand scale offset b) radius) := by
  change (scale * b.1 + offset - radius ≤ scale * a.1 + offset - radius) ∧
    (scale * a.2 + offset + radius ≤ scale * b.2 + offset + radius)
  constructor
  · exact sub_le_sub_right (add_le_add_right (mul_le_mul_of_nonneg_left sub.1 nonnegative) _) _
  · exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left sub.2 nonnegative) _) _

private theorem windowPiece_encloses {window : Band} {scale offset : ℚ} {stage : CheckedStage}
    {piece : WindowPiece} (accepted : windowPiece window scale offset stage = some piece)
    (nonnegative : 0 ≤ scale) {solution : ℝ → RealPoint} (enclosed : stage.Encloses solution) {t : ℝ}
    (within : t ∈ realBand window) (inStage : t ∈ realBand (stage.start, stage.finish)) :
    (scale : ℝ) * (solution t).2 + offset ∈ realBand piece.2.1 := by
  obtain ⟨segment, present, inSegment, near⟩ := enclosed.2 t inStage
  let lo := max segment.start window.1
  let hi := min segment.finish window.2
  have loBound : (lo : ℝ) ≤ t := by
    simpa only [lo, Rat.cast_max, max_le_iff] using And.intro inSegment.1 within.1
  have hiBound : t ≤ (hi : ℝ) := by
    simpa only [hi, Rat.cast_min, le_min_iff] using And.intro inSegment.2 within.2
  have ordered : lo ≤ hi := by exact_mod_cast loBound.trans hiBound
  let clip : Band := (min (segment.at lo).fast (segment.at hi).fast, max (segment.at lo).fast (segment.at hi).fast)
  have member : clip ∈ stage.segments.filterMap (clippedMicrostep window) :=
    List.mem_filterMap.mpr ⟨segment, present, by
      unfold clippedMicrostep
      change (if lo ≤ hi then some clip else none) = some clip
      rw [if_pos ordered]⟩
  cases pieces : stage.segments.filterMap (clippedMicrostep window) with
  | nil => simp [pieces] at member
  | cons first rest =>
    have published :
        (mapBand scale offset (rest.foldl hull first),
          expand (mapBand scale offset (rest.foldl hull first)) (scale * stage.error), scale * stage.error) =
          piece := by simpa [windowPiece, pieces] using accepted
    rw [← published]
    have sub : bandSubset clip (rest.foldl hull first) :=
      subset_fold_hull id hull (fun _ _ => rfl) first rest (by simpa only [pieces] using member)
    exact (map_expand_subset scale offset (scale * stage.error) nonnegative sub).mem
      (clipped_fast_band_encloses segment lo hi scale offset stage.error nonnegative ⟨loBound, hiBound⟩ near)

private theorem windowReadout_encloses {checked : CheckedSchedule} {window : Band} {scale offset anchor : ℚ}
    {readout : WindowReadout × Band} (accepted : windowReadout checked window scale offset anchor = some readout)
    (nonnegative : 0 ≤ scale) {solution : ℝ → RealPoint}
    (enclosed : ∀ stage ∈ checked.stages, stage.Encloses solution) :
    readout.1.interval = window ∧
      ∀ t ∈ realBand readout.1.interval, (scale : ℝ) * (solution t).2 + offset ∈ realBand readout.2 := by
  unfold windowReadout at accepted
  split at accepted <;> rename_i valid
  · obtain ⟨pieces, mapped, finished⟩ := Option.bind_eq_some_iff.mp accepted
    cases pieces with
    | nil => simp [composeWindow] at finished
    | cons first rest =>
      have published := Option.some.inj finished
      rw [← published]
      change window = window ∧
        ∀ t ∈ realBand window, (scale : ℝ) * (solution t).2 + offset ∈
          realBand (rest.foldl mergeWindow first).2.1
      refine ⟨rfl, ?_⟩
      intro t within
      obtain ⟨stage, selected, inStage⟩ := coversWindow_sound valid.2.2.2 within
      obtain ⟨piece, member, computed⟩ := mapM_contains mapped selected
      have sub := subset_fold_hull (fun (p : WindowPiece) => p.2.1) mergeWindow
        (fun _ _ => rfl) first rest member
      exact sub.mem (windowPiece_encloses computed nonnegative
        (enclosed stage (windowStages_member selected)) within inStage)
  · simp at accepted

private structure ForcingInputs where
  scale : ℚ
  offset : ℚ
  propagate : Bool
  inverseSelection : Fields
  heldSelection : Fields
  inverseForcing : ℚ
  heldForcing : ℚ
  window : Option Band

private def forcingInputs (source : Fields) (checked : CheckedSchedule) : Option ForcingInputs := do
  let request ← objectField source "request"
  let horizon ← objectField request "target_horizon"
  let start ← rationalField horizon "start"
  let finish ← rationalField horizon "end"
  guard (start = checked.start ∧ finish = checked.finish)
  let propagate : Bool ← match field? request "forcing_propagation" with
    | none => some false
    | some method => do
      let _ ← forcingMethod method
      pure true
  let map ← objectField (← objectField source "scale_maps") "forcing"
  let scale ← rationalField map "scale"
  let offset ← rationalField map "offset"
  let inverse ← objectField map "inverse_state"
  let held ← objectField map "held_out_state"
  let identification ← objectField source "historical_identification"
  let history ← objectField identification "historical_uq"
  let inverseForcing ← rationalField (← objectField history "inverse_observation") "forcing"
  let heldForcing ← rationalField (← objectField history "held_out") "forcing"
  let proxy ← objectField source "climate_proxy"
  let window ← match field? proxy "age_window" with
    | none => some none
    | some ageWindow => do
      guard propagate
      let [lo, hi] ← array? (rational? 4096) ageWindow | none
      pure (some (lo, hi))
  return ⟨scale, offset, propagate, inverse, held, inverseForcing, heldForcing, window⟩

private def reportWithWindow (checked : CheckedSchedule) (inverse held : ForcingReadout)
    (result : WindowReadout × Band) : ForcingReport :=
  let (window, band) := result
  let updated := { held with error := some (around held.mapped band), enclosure := some band }
  ⟨checked.error, checked.accuracyMet, inverse, updated, some window⟩

private def attachWindow (inputs : ForcingInputs) (checked : CheckedSchedule)
    (inverse held : ForcingReadout) : Option ForcingReport :=
  if inverse.mapped = inputs.inverseForcing ∧ held.mapped = inputs.heldForcing then
    match inputs.window with
    | none => some ⟨checked.error, checked.accuracyMet, inverse, held, none⟩
    | some times =>
      (windowReadout checked times inputs.scale inputs.offset held.mapped).map (reportWithWindow checked inverse held)
  else none

private def forcingReadouts (inputs : ForcingInputs) (checked : CheckedSchedule) : Option ForcingReport :=
  if 0 < inputs.scale then do
    let inverse ← readout checked.stages inputs.inverseSelection inputs.scale inputs.offset inputs.propagate inputs.propagate
    let held ← readout checked.stages inputs.heldSelection inputs.scale inputs.offset true inputs.propagate
    attachWindow inputs checked inverse held
  else none

/-- The same trajectory bounds the fitted and withheld forcing at the
    published anchors or throughout the withheld time window. -/
def ForcingReport.ForcingEncloses (report : ForcingReport) (scale offset : ℚ)
    (window : Option Band) (solution : ℝ → RealPoint) : Prop :=
  report.inverse.AnchorEncloses scale offset solution ∧
  match window with
  | none => report.window = none ∧ report.heldOut.AnchorEncloses scale offset solution
  | some times =>
    ∃ window, report.window = some window ∧ window.interval = times ∧
      ∀ t ∈ realBand times, report.heldOut.Contains ((scale : ℝ) * (solution t).2 + offset)

def ForcingReport.HeldTime (report : ForcingReport) (time : ℝ) : Prop :=
  match report.window with
  | none => ∃ anchor : ℚ, report.heldOut.time = some anchor ∧ time = (anchor : ℝ)
  | some window => time ∈ realBand window.interval

/-- Both forcing values are evaluations of the same trajectory. The inverse
    time is its registered knot and the withheld time is its knot or one
    real time in the registered closed observation window. -/
def ForcingReport.Reads (report : ForcingReport) (scale offset : ℚ)
    (solution : ℝ → RealPoint) (fitted held : ℝ) : Prop :=
  ∃ (fittedTime : ℚ) (heldTime : ℝ),
    report.inverse.time = some fittedTime ∧ report.HeldTime heldTime ∧
    fitted = (scale : ℝ) * (solution (fittedTime : ℝ)).2 + offset ∧
    held = (scale : ℝ) * (solution heldTime).2 + offset

private theorem ForcingReadout.AnchorEncloses.at_time {report : ForcingReadout} {scale offset time : ℚ}
    {solution : ℝ → RealPoint} (enclosed : report.AnchorEncloses scale offset solution)
    (recorded : report.error.isSome = true) (selected : report.time = some time) :
    report.Contains ((scale : ℝ) * (solution (time : ℝ)).2 + offset) := by
  cases error : report.error with
  | none => simp [error] at recorded
  | some radius =>
    have found : ∃ anchor, report.time = some anchor ∧
        report.Contains ((scale : ℝ) * (solution (anchor : ℝ)).2 + offset) := by
      simpa only [ForcingReadout.AnchorEncloses, error] using enclosed
    obtain ⟨anchor, known, inside⟩ := found
    have same := Option.some.inj (known.symm.trans selected)
    simpa only [same] using inside

theorem ForcingReport.ForcingEncloses.contains_readings {report : ForcingReport} {scale offset : ℚ}
    {window : Option Band} {solution : ℝ → RealPoint} {fitted held : ℝ}
    (enclosed : report.ForcingEncloses scale offset window solution)
    (fittedRecorded : report.inverse.error.isSome = true) (heldRecorded : report.heldOut.error.isSome = true)
    (selected : report.Reads scale offset solution fitted held) :
    report.inverse.Contains fitted ∧ report.heldOut.Contains held := by
  obtain ⟨fittedTime, heldTime, atFit, atHeld, rfl, rfl⟩ := selected
  refine ⟨ForcingReadout.AnchorEncloses.at_time enclosed.1 fittedRecorded atFit, ?_⟩
  cases window with
  | none =>
    have fixed : report.window = none ∧ report.heldOut.AnchorEncloses scale offset solution := enclosed.2
    have anchoring : ∃ anchor : ℚ, report.heldOut.time = some anchor ∧ heldTime = (anchor : ℝ) := by
      simpa only [ForcingReport.HeldTime, fixed.1] using atHeld
    obtain ⟨anchor, selected, rfl⟩ := anchoring
    exact ForcingReadout.AnchorEncloses.at_time fixed.2 heldRecorded selected
  | some times =>
    have inside : ∃ window, report.window = some window ∧ window.interval = times ∧
        ∀ t ∈ realBand times, report.heldOut.Contains ((scale : ℝ) * (solution t).2 + offset) := enclosed.2
    obtain ⟨published, named, interval, covers⟩ := inside
    apply covers
    simpa only [ForcingReport.HeldTime, named, interval] using atHeld

private theorem forcingReadouts_encloses {inputs : ForcingInputs} {checked : CheckedSchedule}
    {report : ForcingReport} (accepted : forcingReadouts inputs checked = some report) :
    checked.error = report.trajectoryError ∧
    ∀ solution : ℝ → RealPoint, (∀ stage ∈ checked.stages, stage.Encloses solution) →
      report.ForcingEncloses inputs.scale inputs.offset inputs.window solution := by
  unfold forcingReadouts at accepted
  split at accepted <;> rename_i positive
  · obtain ⟨inverse, inverseRead, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨held, heldRead, result⟩ := Option.bind_eq_some_iff.mp rest
    unfold attachWindow at result
    split at result
    · cases times : inputs.window with
      | none =>
        have published :
            (⟨checked.error, checked.accuracyMet, inverse, held, none⟩ : ForcingReport) = report :=
          Option.some.inj (by simpa only [times] using result)
        rw [← published]
        refine ⟨rfl, fun solution enclosed => ?_⟩
        simp only [ForcingReport.ForcingEncloses]
        exact ⟨readout_encloses id inverseRead positive.le enclosed, trivial,
          readout_encloses (fun _ => rfl) heldRead positive.le enclosed⟩
      | some window =>
        have projected :
            (windowReadout checked window inputs.scale inputs.offset held.mapped).map
              (reportWithWindow checked inverse held) = some report := by
          simpa only [times] using result
        obtain ⟨⟨windowRead, band⟩, computed, output⟩ := Option.map_eq_some_iff.mp projected
        rw [← output]
        refine ⟨rfl, fun solution enclosed => ?_⟩
        obtain ⟨interval, covers⟩ := windowReadout_encloses computed positive.le enclosed
        simp only [ForcingReport.ForcingEncloses]
        refine ⟨readout_encloses id inverseRead positive.le enclosed, windowRead, rfl, interval, ?_⟩
        intro t within
        have included := covers t (interval.symm ▸ within)
        exact ⟨⟨band, rfl, included⟩, ⟨around held.mapped band, rfl, around_radius held.mapped included⟩⟩
    · simp at result
  · simp at accepted

def reconstructForcing (source : Fields) : Option ForcingReport := do
  let physics ← field? source "coupled_physics"
  let checked ← schedule physics
  let inputs ← forcingInputs source checked
  forcingReadouts inputs checked

def OriginalTrajectory (source : Fields) (forcing : ForcingReport) : Prop :=
  ∃ physics checked inputs, field? source "coupled_physics" = some physics ∧
    schedule physics = some checked ∧ forcingInputs source checked = some inputs ∧
    checked.error = forcing.trajectoryError ∧ ContinuousEnclosure physics checked ∧
    ∀ solution : ℝ → RealPoint, (∀ stage ∈ checked.stages, stage.Encloses solution) →
      forcing.ForcingEncloses inputs.scale inputs.offset inputs.window solution

theorem reconstructForcing_trajectory {source : Fields} {report : ForcingReport}
    (accepted : reconstructForcing source = some report) : OriginalTrajectory source report := by
  unfold reconstructForcing at accepted
  obtain ⟨physics, selected, replayed⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨checked, proved, readout⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨inputs, decoded, result⟩ := Option.bind_eq_some_iff.mp readout
  obtain ⟨error, enclosed⟩ := forcingReadouts_encloses result
  exact ⟨physics, checked, inputs, selected, proved, decoded, error, decoded_schedule_encloses proved, enclosed⟩

/-- The registered field, schedule and scale map were decoded from the
    original coupled-physics and forcing sections. -/
def OriginalForcingLaw (source : Fields) (original : OriginalSchedule) (scale offset : ℚ) : Prop :=
  ∃ physics checked inputs, field? source "coupled_physics" = some physics ∧
    decodeSchedule physics = some original ∧ schedule physics = some checked ∧
    forcingInputs source checked = some inputs ∧ inputs.scale = scale ∧ inputs.offset = offset

theorem OriginalTrajectory.contains_readings {source : Fields} {report : ForcingReport}
    (proof : OriginalTrajectory source report)
    (fittedRecorded : report.inverse.error.isSome = true) (heldRecorded : report.heldOut.error.isSome = true) :
    ∃ original scale offset, OriginalForcingLaw source original scale offset ∧
      ∀ solution : ℝ → RealPoint, original.Follows solution →
        dist original.initialPoint.real (solution (original.initialTime : ℝ)) ≤ (original.initialError : ℝ) →
        ∀ fitted held, report.Reads scale offset solution fitted held →
          report.inverse.Contains fitted ∧ report.heldOut.Contains held := by
  obtain ⟨physics, schedule, inputs, found, verified, input, _, path, forcing⟩ := proof
  obtain ⟨original, _, _, decoded, _, _, _, _, covers⟩ := path
  refine ⟨original, inputs.scale, inputs.offset, ⟨physics, schedule, inputs, found, decoded, verified, input, rfl, rfl⟩,
    ?_⟩
  intro solution follows error fitted held readings
  exact ForcingReport.ForcingEncloses.contains_readings
    (forcing solution (covers solution follows error).2) fittedRecorded heldRecorded readings

structure Report where
  observations : ScientificChainFossil.Report
  forcing : ForcingReport
  deriving DecidableEq

def reconstruct (value : Value) (materials : Materials) (limits : Limits) : Option Report := do
  let observations ← ScientificChainFossil.reconstruct value materials limits
  let source ← fields? value
  let forcing ← reconstructForcing source
  return ⟨observations, forcing⟩

theorem reconstruct_trajectory {value materials limits report}
    (accepted : reconstruct value materials limits = some report) :
    ∃ source, fields? value = some source ∧ OriginalTrajectory source report.forcing := by
  unfold reconstruct at accepted
  obtain ⟨observations, _, readout⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨source, decoded, evaluated⟩ := Option.bind_eq_some_iff.mp readout
  obtain ⟨forcing, acceptedForcing, result⟩ := Option.bind_eq_some_iff.mp evaluated
  have same := congrArg Report.forcing (Option.some.inj result)
  exact ⟨source, decoded, same ▸ reconstructForcing_trajectory acceptedForcing⟩

def replay (source : List UInt8) (materials : Materials) (limits : Limits) : Option Report :=
  decodeBytes (fun value => reconstruct value materials limits) source limits

theorem source_decoded {source materials limits report} (checked : replay source materials limits = some report) :
    ∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
      reconstruct value materials limits = some report :=
  decodeBytes_sound checked

#print axioms affine_window_extrema
#print axioms clipped_fast_band_encloses
#print axioms ForcingReadout.gain_error
#print axioms reconstructForcing_trajectory
#print axioms OriginalTrajectory.contains_readings
#print axioms reconstruct_trajectory
#print axioms source_decoded
end SciCert.Statistics.ScientificChainForcing
