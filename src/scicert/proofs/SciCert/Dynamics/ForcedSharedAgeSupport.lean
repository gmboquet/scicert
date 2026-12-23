import SciCert.Dynamics.FEMReservoirSampling
import SciCert.Dynamics.AffineForcedFlow
import SciCert.Dynamics.FittedReadoutRoster
import SciCert.Statistics.FiniteFittedLikelihood
import SciCert.Wire.StableSort

namespace SciCert.Dynamics.ForcedSharedAgeSupport

open Set ForcedMultirateHistory FEMForcingTransfer OriginalGroupInput
open FEMReservoirSampling (physicalOutput physicalOutput_mem)
open SciCert.FEM.AnisotropicSource (Packet)
open SciCert.Wire SciCert.Wire.Fields
open SciCert.Statistics.E2EChronologyObservations (Roster DateGroup)
open SciCert.Statistics.E2EChronologyObservations.EpochFrame (calendarYear)
open SciCert.Statistics.E2EAffineLikelihood (AffineReading)

abbrev ObservedRow := ℚ × Point × OutputValue × OutputValue

private def Reading.bounds (reading : Reading) (row : ObservedRow) : OutputValue :=
  if reading.secondChannel then row.2.2.2 else row.2.2.1

private def Reading.intersects (reading : Reading) (lower upper : ℚ) : Bool :=
  decide (reading.value - reading.error ≤ upper ∧ lower ≤ reading.value + reading.error)

private def compatibleReading (h : History) (trace : List TraceStep) (g : Group)
    (age : ℕ) (reading : Reading) : Option Bool := do
  let row ← h.observe trace (g.timeAt reading age)
  let bound := reading.bounds row
  return reading.intersects bound.lower bound.upper

private def compatible (checkReading : Reading → Option Bool) : List Reading → Option Bool
  | [] => some true
  | head :: tail => do
    let first ← checkReading head
    let rest ← compatible checkReading tail
    return first && rest

private def retain (checkAge : ℕ → Option Bool) : List ℕ → Option (List ℕ)
  | [] => some []
  | age :: ages => do
    let accepted ← checkAge age
    let remaining ← retain checkAge ages
    return if accepted then age :: remaining else remaining

private abbrev ValidScan (g : Group) : Prop :=
  g.lowerAge ≤ g.referenceAge ∧ g.referenceAge ≤ g.upperAge ∧
    0 < g.modelTimePerYear ∧ 0 < g.readings.length ∧
    (g.upperAge - g.lowerAge + 1) * g.readings.length ≤ 4096 ∧
    g.readings.all (fun r => decide (0 ≤ r.error))

/-- Every requested age and acquisition must have an observation enclosure.
    Missing trajectory support leaves the whole check unresolved. -/
def check (h : History) (trace : List TraceStep) (g : Group) : Option (List ℕ) := do
  guard (ValidScan g)
  retain (fun age => compatible (compatibleReading h trace g age) g.readings) g.ages

structure ReadoutAgeWindows where
  individual : List (String × List ℕ)
  shared : List ℕ
  separateWithoutShared : Bool
  deriving DecidableEq

structure RegisteredReadoutAgeWindows where
  dateGroup : String
  readoutGroup : String
  lowerAge : ℕ
  upperAge : ℕ
  windows : ReadoutAgeWindows
  deriving DecidableEq

private def checkReadoutAgeWindows (g : Group) (names : List String)
    (possible : ℕ → Reading → Option Bool) : Option ReadoutAgeWindows := do
  guard (ValidScan g ∧ names.length = g.readings.length ∧ names.Nodup)
  let windows ← (names.zip g.readings).mapM fun (name, reading) => do
    return (name, ← retain (fun age => possible age reading) g.ages)
  let shared := g.ages.filter fun age => windows.all (fun row => row.2.contains age)
  let ordered := windows.stableSort fun a b => compare a.1 b.1 != .gt
  return ⟨ordered, shared, shared.isEmpty && windows.all (fun row => !row.2.isEmpty)⟩

/-- Reconstruct the individually possible windows with the source reading IDs.
The shared window uses their intersection on the same registered age grid. -/
def replayOriginalReadoutWindows (bits resultBits : Nat) (ids : OriginalIdentities)
    (protocol alignment trajectory : Value) (dateBytes readoutBytes : List UInt8) :
    Option (List RegisteredReadoutAgeWindows) := do
  let original ← decodeOriginalHistory bits resultBits trajectory
  let trace ← original.history.chain
  let dates ← SciCert.Statistics.E2EChronologyObservations.reconstruct protocol dateBytes
  let readings ← SciCert.Statistics.E2EAffineLikelihood.readAffineRoster protocol readoutBytes
  let groups ← decodeGroupRows (fun date readout g rows => (date.name, readout, g, rows.map AffineReading.name))
    bits ids dates readings alignment
  groups.mapM fun (date, readout, g, names) => do
    let windows ← checkReadoutAgeWindows g names (compatibleReading original.history trace g)
    return ⟨date, readout, g.lowerAge, g.upperAge, windows⟩

/-- Two exact linear readouts admit ages separately and reject a shared age. -/
def splitAcquisitionAgeControl : Option ReadoutAgeWindows :=
  let g : Group := ⟨100, 101, 101, 1, [⟨0, false, 0, 0⟩, ⟨0, true, 0, 0⟩], "fit"⟩
  checkReadoutAgeWindows g ["first", "second"] fun age reading =>
    let time := g.timeAt reading age
    let value := if reading.secondChannel then 1 - time else time
    some (reading.intersects value value)

theorem splitAcquisitionAgeControl_replayed :
    splitAcquisitionAgeControl = some ⟨[("first", [101]), ("second", [100])], [], true⟩ := by
  decide +kernel

#print axioms splitAcquisitionAgeControl_replayed

private theorem reading_enclosed {h : History} {trace : List TraceStep} {g : Group} {age : ℕ}
    {reading : Reading} {row : ObservedRow} {solution : ℝ → RealPoint}
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (observed : h.observe trace (g.timeAt reading age) = some row) :
    (reading.bounds row).Encloses (reading.actual h (solution (g.timeAt reading age : ℝ))) := by
  obtain ⟨time,point,first,second⟩ := row
  have reported : time = g.timeAt reading age := History.observe_time observed
  subst time
  have output := covers _ _ observed
  cases channel : reading.secondChannel
  · simpa only [Reading.bounds,Reading.actual,channel,Bool.false_eq_true,if_false,
      observationBounds,History.PublishedRowEnclosed] using output.1
  · simpa only [Reading.bounds,Reading.actual,channel,eq_self,if_true,
      observationBounds,History.PublishedRowEnclosed] using output.2

private theorem reading_possible {h : History} {trace : List TraceStep} {g : Group} {age : ℕ}
    {reading : Reading} {accepted : Bool} {solution : ℝ → RealPoint}
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (run : compatibleReading h trace g age reading = some accepted)
    (fits : FitsReading g reading h solution age) : accepted = true := by
  unfold compatibleReading at run
  obtain ⟨row,replayed,decided⟩ := Option.bind_eq_some_iff.mp run
  have enclosure := reading_enclosed covers replayed
  unfold FitsReading at fits
  have lower : reading.value - reading.error ≤ (reading.bounds row).upper := by
    exact_mod_cast fits.1.trans enclosure.2
  have upper : (reading.bounds row).lower ≤ reading.value + reading.error := by
    exact_mod_cast enclosure.1.trans fits.2
  rw [← Option.some.inj decided]
  unfold Reading.intersects
  exact decide_eq_true ⟨lower,upper⟩

private theorem compatible_true {query : Reading → Option Bool} {rows : List Reading} {value : Bool}
    (checked : compatible query rows = some value)
    (possible : ∀ reading ∈ rows, ∀ pass, query reading = some pass → pass = true) : value = true := by
  induction rows generalizing value with
  | nil => exact (Option.some.inj checked).symm
  | cons head tail ih =>
    unfold compatible at checked
    obtain ⟨first,queried,remaining⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rest,recur,result⟩ := Option.bind_eq_some_iff.mp remaining
    have accepted := possible head (by simp) first queried
    have tailAccepted := ih recur (fun r member => possible r (List.mem_cons_of_mem _ member))
    simpa [accepted,tailAccepted] using (Option.some.inj result).symm

private theorem retain_preserves {query : ℕ → Option Bool} {ages kept : List ℕ} {age : ℕ}
    (checked : retain query ages = some kept) (member : age ∈ ages)
    (possible : ∀ pass, query age = some pass → pass = true) : age ∈ kept := by
  induction ages generalizing kept with
  | nil => simp at member
  | cons head tail ih =>
    unfold retain at checked
    obtain ⟨first,queried,remaining⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rest,recur,result⟩ := Option.bind_eq_some_iff.mp remaining
    rw [← Option.some.inj result]
    rcases List.mem_cons.mp member with rfl | later
    · rw [possible first queried]
      simp
    · have retained := ih recur later
      cases first <;> simp [retained]

def AgeSupportAt (reg : Registration) (h : History) (q : ℝ) (g : Group) (kept : List ℕ) : Prop :=
  ∀ solution : ℝ → RealPoint,
    dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) →
    (∀ entry ∈ h.stages,
      FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q)) →
    ∀ age ∈ g.ages, (∀ reading ∈ g.readings, FitsReading g reading h solution age) → age ∈ kept

abbrev FEMAgeSupport (reg : Registration) (p : Packet) (h : History) : Group → List ℕ → Prop :=
  AgeSupportAt reg h (physicalOutput p)

/-- All physically compatible ages survive. In particular, an empty list
    excludes the history under the declared shared-age and readout model. -/
theorem bounded_age_sound {reg : Registration} {p : Packet} {h : History} {lo hi : ℚ} {q : ℝ}
    {trace : List TraceStep} {g : Group} {kept : List ℕ}
    (enclosed : q ∈ Icc (lo : ℝ) (hi : ℝ)) (transfer : TransferConditions reg p h lo hi)
    (chain : h.chain = some trace) (initialForcing : h.initial.forcing = 0)
    (checked : check h trace g = some kept) : AgeSupportAt reg h q g kept := by
  intro solution initial laws age member fits
  have allStages := constant_stage_laws enclosed transfer laws
  have covers time row (lookup : h.observe trace time = some row) :=
    h.checked_observation_encloses chain initialForcing initial allStages lookup
  unfold check at checked
  obtain ⟨_,_,scanned⟩ := Option.bind_eq_some_iff.mp checked
  apply retain_preserves scanned member
  intro pass possible
  exact compatible_true possible (fun reading included _ evaluated =>
    reading_possible covers evaluated (fits reading included))

theorem coupled_sound {reg : Registration} {p : Packet} {h : History} {lo hi : ℚ}
    {trace : List TraceStep} {g : Group} {kept : List ℕ}
    (fem : QoI p lo hi) (transfer : TransferConditions reg p h lo hi)
    (chain : h.chain = some trace) (initialForcing : h.initial.forcing = 0)
    (checked : check h trace g = some kept) : FEMAgeSupport reg p h g kept :=
  bounded_age_sound (physicalOutput_mem fem) transfer chain initialForcing checked

theorem bounded_groups_sound {reg : Registration} {p : Packet} {h : History} {lo hi : ℚ} {q : ℝ}
    {trace : List TraceStep} {groups : List Group} {kept : List (List ℕ)}
    (enclosed : q ∈ Icc (lo : ℝ) (hi : ℝ)) (transfer : TransferConditions reg p h lo hi)
    (chain : h.chain = some trace) (initialForcing : h.initial.forcing = 0)
    (accepted : groups.mapM (check h trace) = some kept) :
    List.Forall₂ (AgeSupportAt reg h q) groups kept := by
  induction groups generalizing kept with
  | nil =>
    have empty : [] = kept := Option.some.inj accepted
    subst kept
    exact .nil
  | cons group rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨first,checked,continued⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨remaining,replayed,returned⟩ := Option.bind_eq_some_iff.mp continued
    have shape : first :: remaining = kept := Option.some.inj returned
    subst kept
    exact .cons (bounded_age_sound enclosed transfer chain initialForcing checked) (ih replayed)

theorem coupled_groups_sound {reg : Registration} {p : Packet} {h : History} {lo hi : ℚ}
    {trace : List TraceStep} {groups : List Group} {kept : List (List ℕ)}
    (fem : QoI p lo hi) (transfer : TransferConditions reg p h lo hi)
    (chain : h.chain = some trace) (initialForcing : h.initial.forcing = 0)
    (accepted : groups.mapM (check h trace) = some kept) :
    List.Forall₂ (FEMAgeSupport reg p h) groups kept :=
  bounded_groups_sound (physicalOutput_mem fem) transfer chain initialForcing accepted

/-- The candidate changes the registered additive derivative by the change in
its nominal offset. The same continuum FEM coefficient and packet apply. -/
def candidateRegistration (reg : Registration) (base candidate : History) : Registration :=
  { reg with offset := reg.offset + (candidate.model.nominalOffset reg.slowForcing -
      base.model.nominalOffset reg.slowForcing) }

theorem candidateRegistration_self (reg : Registration) (base : History) :
    candidateRegistration reg base base = reg := by
  cases reg
  simp [candidateRegistration]

private def stageStamp (entry : Stage × Forcing) : ℚ × ℚ × ℕ :=
  (entry.1.start,entry.1.finish,entry.1.ratio)

private def schedule (h : History) : List (ℚ × ℚ × ℕ) :=
  h.stages.map stageStamp

private def readCandidates (protocol : Value) : Option (List SciCert.E2EReservoirProjection.History) := do
  let .object fields := protocol | none
  array? SciCert.E2EReservoirProjection.history? (← field? fields "candidates")

def registeredCandidateNames (protocol : Value) : Option (List String) := do
  let rows ← readCandidates protocol
  let names := rows.map SciCert.E2EReservoirProjection.History.name
  guard (names.Nodup)
  return names

/-- The original physical model selects the registered row with both of its offsets. -/
def registeredPrimaryCandidate (protocol : Value) (base : History) : Option String := do
  let candidates ← readCandidates protocol
  let [row] := candidates.filter (fun row =>
    decide (row.slow = base.model.slow.offset ∧ row.fast = base.model.fast.offset)) | none
  return row.name

def checkCandidateInput (protocol alignment : Value) (name : String) (base h : History) : Option Unit := do
  let .object clock := alignment | none
  checkCandidateLaw clock
  let candidates ← readCandidates protocol
  let [candidate] := candidates.filter (fun row => row.name == name) | none
  let model : Model :=
    { base.model with
      slow := { base.model.slow with offset := candidate.slow }
      fast := { base.model.fast with offset := candidate.fast } }
  guard (h.model = model ∧ h.initial = base.initial ∧ h.maps = base.maps ∧ h.times = base.times ∧
    h.degree = base.degree ∧ h.growthLimit = base.growthLimit ∧ h.accuracy = base.accuracy ∧
    h.tolerance = base.tolerance ∧ schedule h = schedule base)

def replayCandidateAges (bits resultBits : Nat) (protocol alignment baseDoc candidateDoc : Value)
    (name : String) (reg : Registration) (p : Packet) (lo hi : ℚ) (groups : Option (List Group))
    (expected : List (List ℕ)) : Option Unit := do
  let base ← decodeOriginalHistory bits resultBits baseDoc
  let original ← decodeOriginalHistory bits resultBits candidateDoc
  let result ← original.replay
  checkCandidateInput protocol alignment name base.history original.history
  if TransferConditions (candidateRegistration reg base.history original.history) p original.history lo hi then
    let trace ← original.history.chain
    let roster ← groups
    let kept ← roster.mapM (check original.history trace)
    if kept = expected then some () else none
  else none

theorem replayCandidateAges_sound {bits resultBits : Nat} {protocol alignment baseDoc candidateDoc : Value}
    {name : String} {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)}
    {expected : List (List ℕ)} (fem : QoI p lo hi)
    (replayed : replayCandidateAges bits resultBits protocol alignment baseDoc candidateDoc
      name reg p lo hi groups expected = some ()) :
    ∃ base original roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
      decodeOriginalHistory bits resultBits candidateDoc = some original ∧ groups = some roster ∧
      checkCandidateInput protocol alignment name base.history original.history = some () ∧
      List.Forall₂ (FEMAgeSupport (candidateRegistration reg base.history original.history) p original.history)
        roster expected := by
  unfold replayCandidateAges at replayed
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨original, originalRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨result, bounded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, linked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  split at remaining
  next transfer =>
    obtain ⟨trace, traceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨roster, rosterRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨kept, checked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    split at remaining
    next same =>
      have initial := (History.check_view (OriginalHistory.replay_checked bounded)).1.1
      exact ⟨base,original,roster,baseRead,originalRead,rosterRead,linked,
        coupled_groups_sound fem transfer traceRead initial (checked.trans (congrArg some same))⟩
    next _ => contradiction
  next _ => contradiction

private def recenter (m : Model) (slow : Bool) (center : ℚ) : Model :=
  if slow then { m with slow := { m.slow with offset := center } }
  else { m with fast := { m.fast with offset := center } }

private theorem recenter_forced (m : Model) (slow : Bool) (center : ℚ) (value : ℝ) (x : RealPoint) :
    (recenter m slow center).forcedField slow value x = m.forcedField slow value x := by
  cases slow <;>
    apply Prod.ext <;>
    simp [recenter, Model.forcedField, Model.field, Model.nominalOffset, Rate.evalReal] <;> ring

private def CellIsRecentered (reg : Registration) (candidate h : History) (lo hi : ℚ) : Prop :=
  h.model = recenter candidate.model reg.slowForcing (reg.transfer ((lo + hi) / 2)) ∧
  h.initial = candidate.initial ∧ h.maps = candidate.maps ∧ schedule h = schedule candidate

private instance (reg : Registration) (candidate h : History) (lo hi : ℚ) :
    Decidable (CellIsRecentered reg candidate h lo hi) := by
  unfold CellIsRecentered
  infer_instance

private theorem recentered_laws {reg : Registration} {candidate h : History} {lo hi : ℚ}
    {q : ℝ} {solution : ℝ → RealPoint} (same : CellIsRecentered reg candidate h lo hi)
    (laws : ∀ entry ∈ candidate.stages,
      FollowsConstant candidate.model reg.slowForcing entry.1 solution (reg.transferReal q)) :
    ∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q) := by
  intro entry included
  have tagged : stageStamp entry ∈ schedule candidate := by
    rw [← same.2.2.2]
    exact List.mem_map.mpr ⟨entry,included,rfl⟩
  obtain ⟨counterpart, present, stamped⟩ := List.mem_map.mp tagged
  have starts : counterpart.1.start = entry.1.start := congrArg Prod.fst stamped
  have ends : counterpart.1.finish = entry.1.finish := congrArg (fun t => t.2.1) stamped
  simpa only [FollowsConstant, same.1, recenter_forced, starts, ends] using laws counterpart present

private theorem recentered_support {reg : Registration} {candidate h : History} {lo hi : ℚ}
    {q : ℝ} {g : Group} {kept : List ℕ}
    (same : CellIsRecentered reg candidate h lo hi) (support : AgeSupportAt reg h q g kept) :
    AgeSupportAt reg candidate q g kept := by
  intro solution initial laws age member fits
  refine support solution ?_ (recentered_laws same laws) age member ?_
  · simpa only [same.2.1] using initial
  · intro reading present
    simpa only [FitsReading, Reading.actual, same.2.2.1] using fits reading present

private theorem recentered_groups {reg : Registration} {candidate h : History} {lo hi : ℚ}
    {q : ℝ} {groups : List Group} {kept : List (List ℕ)}
    (same : CellIsRecentered reg candidate h lo hi)
    (support : List.Forall₂ (AgeSupportAt reg h q) groups kept) :
    List.Forall₂ (AgeSupportAt reg candidate q) groups kept := by
  induction support with
  | nil => exact .nil
  | cons first _ ih => exact .cons (recentered_support same first) ih

def replayCellAges (bits resultBits : Nat) (baseDoc candidateDoc cellDoc : Value)
    (reg : Registration) (p : Packet) (lo hi : ℚ) (groups : Option (List Group))
    (expected : List (List ℕ)) : Option Unit := do
  let base ← decodeOriginalHistory bits resultBits baseDoc
  let candidate ← decodeOriginalHistory bits resultBits candidateDoc
  let cell ← decodeOriginalHistory bits resultBits cellDoc
  let result ← cell.replay
  let law := candidateRegistration reg base.history candidate.history
  if CellIsRecentered law candidate.history cell.history lo hi ∧
      TransferConditions law p cell.history lo hi then
    let trace ← cell.history.chain
    let roster ← groups
    let kept ← roster.mapM (check cell.history trace)
    if kept = expected then some () else none
  else none

theorem replayCellAges_sound {bits resultBits : Nat} {baseDoc candidateDoc cellDoc : Value}
    {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)}
    {expected : List (List ℕ)}
    (replayed : replayCellAges bits resultBits baseDoc candidateDoc cellDoc reg p lo hi groups expected = some ()) :
    ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
      decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
      ∀ q ∈ Icc (lo : ℝ) (hi : ℝ),
        List.Forall₂ (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q)
          roster expected := by
  unfold replayCellAges at replayed
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨candidate, candidateRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨cell, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨result, bounded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  dsimp only at remaining
  split at remaining
  next verified =>
    obtain ⟨trace, traceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨roster, rosterRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨kept, checked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    split at remaining
    next same =>
      refine ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,?_⟩
      intro q enclosed
      have initial := (History.check_view (OriginalHistory.replay_checked bounded)).1.1
      exact recentered_groups verified.1
        (bounded_groups_sound enclosed verified.2 traceRead initial (checked.trans (congrArg some same)))
    next _ => contradiction
  next _ => contradiction

/-- Closed dyadic cells with a single cell for an exact continuum value. -/
theorem closed_cells_cover {x lower middle upper : ℝ} (bounds : x ∈ Icc lower upper) :
    x ∈ Icc lower middle ∨ x ∈ Icc middle upper := by
  rcases le_total x middle with left | right
  · exact Or.inl ⟨bounds.1,left⟩
  · exact Or.inr ⟨right,bounds.2⟩

private def containedReading (h : History) (trace : List TraceStep) (g : Group)
    (age : ℕ) (reading : Reading) : Option Bool := do
  let row ← h.observe trace (g.timeAt reading age)
  let bound := reading.bounds row
  return decide (reading.value - reading.error ≤ bound.lower ∧ bound.upper ≤ reading.value + reading.error)

private theorem contained_reading_sound {h : History} {trace : List TraceStep} {g : Group} {age : ℕ}
    {reading : Reading} {solution : ℝ → RealPoint}
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (checked : containedReading h trace g age reading = some true) : FitsReading g reading h solution age := by
  unfold containedReading at checked
  obtain ⟨row, observed, accepted⟩ := Option.bind_eq_some_iff.mp checked
  have enclosing := reading_enclosed covers observed
  have bounds := of_decide_eq_true (Option.some.inj accepted)
  have lower : ((reading.value - reading.error : ℚ) : ℝ) ≤ ((reading.bounds row).lower : ℝ) := by
    exact_mod_cast bounds.1
  have upper : ((reading.bounds row).upper : ℝ) ≤ ((reading.value + reading.error : ℚ) : ℝ) := by
    exact_mod_cast bounds.2
  exact ⟨lower.trans enclosing.1, enclosing.2.trans upper⟩

private theorem all_compatible {query : Reading → Option Bool} {rows : List Reading}
    (checked : compatible query rows = some true) :
    ∀ reading ∈ rows, query reading = some true := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    unfold compatible at checked
    obtain ⟨first, queried, remaining⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rest, scanned, both⟩ := Option.bind_eq_some_iff.mp remaining
    have accepted : (first && rest) = true := Option.some.inj both
    have each := Bool.and_eq_true_iff.mp accepted
    intro reading present
    rcases List.mem_cons.mp present with rfl | later
    · simpa only [each.1] using queried
    · exact ih (by simpa only [each.2] using scanned) reading later

private def checkStageWitness (h : History) (trace : List TraceStep) (g : Group) : Option ℕ → Option Unit
  | none => some ()
  | some age => do
    if age ∈ g.ages then
      let passed ← compatible (containedReading h trace g age) g.readings
      if passed then some () else none
    else none

private theorem checkStageWitness_sound {h : History} {trace : List TraceStep} {g : Group}
    {choice : Option ℕ} {solution : ℝ → RealPoint}
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (checked : checkStageWitness h trace g choice = some ()) : GroupWitness h solution g choice := by
  cases choice with
  | none => trivial
  | some age =>
    by_cases member : age ∈ g.ages
    · simp only [checkStageWitness, if_pos member] at checked
      obtain ⟨passed, scanned, accepted⟩ := Option.bind_eq_some_iff.mp checked
      cases passed
      · simp at accepted
      · exact ⟨member, fun reading included =>
          contained_reading_sound covers (all_compatible scanned reading included)⟩
    · simp [checkStageWitness, member] at checked

private def checkWitness (h : History) (trace : List TraceStep) (fitted : Group → ℕ → Bool)
    (g : Group) (choice : Option ℕ) : Option Unit :=
  match checkStageWitness h trace g choice, choice with
  | some (), _ => some ()
  | none, some age => if fitted g age then some () else none
  | none, none => none

private theorem checkWitness_sound {h : History} {trace : List TraceStep} {g : Group}
    {choice : Option ℕ} {solution : ℝ → RealPoint} {fitted : Group → ℕ → Bool}
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (supplement : ∀ g age, fitted g age = true → GroupWitness h solution g (some age))
    (checked : checkWitness h trace fitted g choice = some ()) : GroupWitness h solution g choice := by
  cases choice with
  | none => trivial
  | some age =>
    cases old : checkStageWitness h trace g (some age) with
    | some result =>
      cases result
      exact checkStageWitness_sound covers old
    | none =>
      have passed : fitted g age = true := by simpa [checkWitness, old] using checked
      exact supplement g age passed

private def checkWitnesses (h : History) (trace : List TraceStep) (fitted : Group → ℕ → Bool) :
    List Group → List (Option ℕ) → Option Unit
  | [], [] => some ()
  | g :: groups, a :: ages => (checkWitness h trace fitted g a).bind fun _ => checkWitnesses h trace fitted groups ages
  | _, _ => none

private theorem checkWitnesses_sound {h candidate : History} {trace : List TraceStep}
    {groups : List Group} {choices : List (Option ℕ)} {solution : ℝ → RealPoint} {fitted : Group → ℕ → Bool}
    (maps : h.maps = candidate.maps)
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (supplement : ∀ g age, fitted g age = true → GroupWitness h solution g (some age))
    (checked : checkWitnesses h trace fitted groups choices = some ()) :
    List.Forall₂ (GroupWitness candidate solution) groups choices := by
  induction groups generalizing choices with
  | nil =>
    cases choices with
    | nil => exact .nil
    | cons _ _ => contradiction
  | cons group groups ih =>
    cases choices with
    | nil => contradiction
    | cons choice choices =>
      obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp checked
      refine .cons ?_ (ih rest)
      have sound := checkWitness_sound covers supplement first
      cases choice with
      | none => trivial
      | some age =>
        exact ⟨sound.1, fun reading member => by
          simpa only [FitsReading, Reading.actual, maps] using sound.2 reading member⟩

def replayCellWitness (bits resultBits : Nat) (baseDoc candidateDoc cellDoc : Value)
    (reg : Registration) (p : Packet) (lo hi : ℚ) (groups : Option (List Group))
    (choices : List (Option ℕ)) : Option Unit := do
  let base ← decodeOriginalHistory bits resultBits baseDoc
  let candidate ← decodeOriginalHistory bits resultBits candidateDoc
  let cell ← decodeOriginalHistory bits resultBits cellDoc
  let result ← cell.replay
  let law := candidateRegistration reg base.history candidate.history
  if CellIsRecentered law candidate.history cell.history lo hi ∧
      TransferConditions law p cell.history lo hi then
    let trace ← cell.history.chain
    let roster ← groups
    checkWitnesses cell.history trace (checkFittedTaylor cell.history law lo hi) roster choices
  else none

def OriginalCellWitness (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (lo hi : ℚ) (groups : Option (List Group)) (choices : List (Option ℕ)) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∀ q ∈ Icc (lo : ℝ) (hi : ℝ), ∃ solution : ℝ → RealPoint,
      let h := candidate.history
      let law := candidateRegistration reg base.history h
      dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) ∧
      (∀ entry ∈ h.stages, FollowsConstant h.model law.slowForcing entry.1 solution (law.transferReal q)) ∧
      List.Forall₂ (GroupWitness h solution) roster choices

theorem replayCellWitness_sound {bits resultBits : Nat} {baseDoc candidateDoc cellDoc : Value}
    {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)} {choices : List (Option ℕ)}
    (replayed : replayCellWitness bits resultBits baseDoc candidateDoc cellDoc reg p lo hi groups choices = some ()) :
    OriginalCellWitness bits resultBits baseDoc candidateDoc reg lo hi groups choices := by
  unfold OriginalCellWitness
  unfold replayCellWitness at replayed
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨candidate, candidateRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨cell, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨result, bounded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  dsimp only at remaining
  split at remaining
  next verified =>
    obtain ⟨trace, traceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨roster, rosterRead, checked⟩ := Option.bind_eq_some_iff.mp remaining
    refine ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,?_⟩
    intro q enclosed
    have conditions := (History.check_view (OriginalHistory.replay_checked bounded)).1
    obtain ⟨zeroForcing,_,_,_,_,nonnegative,_⟩ := conditions
    have candidateNonnegative : 0 ≤ candidate.history.initial.numerical := by
      simpa only [verified.1.2.1] using nonnegative
    let law := candidateRegistration reg base.history candidate.history
    obtain ⟨solution,initial,laws⟩ :=
      AffineForcedFlow.exists_history_solution candidate.history law.slowForcing (law.transferReal q) candidateNonnegative
    have cellInitial :
        dist cell.history.initial.value.real (solution (cell.history.initial.time : ℝ)) ≤
          (cell.history.initial.numerical : ℝ) := by
      simpa only [verified.1.2.1] using initial
    have boundedLaws := constant_stage_laws enclosed verified.2 (recentered_laws verified.1 laws)
    have covers time row (lookup : cell.history.observe trace time = some row) :=
      cell.history.checked_observation_encloses traceRead zeroForcing cellInitial boundedLaws lookup
    exact ⟨solution,initial,laws,checkWitnesses_sound verified.1.2.2.1 covers
      (fun _ _ => checkFittedTaylor_sound enclosed (recentered_laws verified.1 laws) cellInitial) checked⟩
  next _ => contradiction

def fitChoicesComplete : List Group → List (Option ℕ) → Bool
  | [], [] => true
  | g :: groups, a :: ages => (g.partition == "confirmation" || a.isSome) && fitChoicesComplete groups ages
  | _, _ => false

private theorem complete_witnesses {h : History} {solution : ℝ → RealPoint}
    {groups : List Group} {choices : List (Option ℕ)}
    (witnessed : List.Forall₂ (GroupWitness h solution) groups choices)
    (complete : fitChoicesComplete groups choices = true) :
    List.Forall₂ (fun g age => GroupWitness h solution g age ∧
      (g.partition = "confirmation" ∨ age.isSome = true)) groups choices := by
  induction witnessed with
  | nil => exact .nil
  | cons first rest ih =>
    obtain ⟨present, remaining⟩ := Bool.and_eq_true_iff.mp complete
    have listed := Bool.or_eq_true_iff.mp present
    exact .cons ⟨first, listed.imp (fun h => by simpa using h) id⟩ (ih remaining)

def OriginalFitWitness (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∃ (solution : ℝ → RealPoint) (choices : List (Option ℕ)),
      let h := candidate.history
      let law := candidateRegistration reg base.history h
      dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) ∧
      (∀ entry ∈ h.stages, FollowsConstant h.model law.slowForcing entry.1 solution (law.transferReal q)) ∧
      List.Forall₂ (fun g age => GroupWitness h solution g age ∧
        (g.partition = "confirmation" ∨ age.isSome = true)) roster choices

theorem replayCellFit_sound {bits resultBits : Nat} {baseDoc candidateDoc cellDoc : Value}
    {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)} {choices : List (Option ℕ)}
    (replayed : replayCellWitness bits resultBits baseDoc candidateDoc cellDoc reg p lo hi groups choices = some ())
    (complete : (groups.map fun roster => fitChoicesComplete roster choices) = some true)
    (q : ℝ) (enclosed : q ∈ Icc (lo : ℝ) (hi : ℝ)) :
    OriginalFitWitness bits resultBits baseDoc candidateDoc reg groups q := by
  obtain ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,cell⟩ := replayCellWitness_sound replayed
  obtain ⟨solution,initial,laws,witnessed⟩ := cell q enclosed
  rw [rosterRead] at complete
  exact ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,
    solution,choices,initial,laws,complete_witnesses witnessed (Option.some.inj complete)⟩

def continuumFitWitnessMask (groups : Option (List Group)) (cells : List (List (Option ℕ))) :
    Option (List Bool) :=
  groups.map fun roster => cells.map (fitChoicesComplete roster)

def fitCellSupported : List Group → List (List ℕ) → Bool
  | [], [] => true
  | g :: groups, ages :: kept =>
    (g.partition == "confirmation" || !ages.isEmpty) && fitCellSupported groups kept
  | _, _ => false

/-- Bind the reported indices and names to the original ordered fit and calibration roster. -/
def fittedAgeDifferenceAxes (alignment : Value) (groups : Option (List Group)) :
    Option (List (Nat × String × String)) := do
  let .object fields := alignment | none
  let bindings ← array? binding? (← field? fields "groups")
  let roster ← groups
  guard (bindings.length = roster.length)
  return (bindings.zip roster).zipIdx.filterMap fun ((binding, group), index) =>
    if group.partition = "fit" ∨ group.partition = "calibration" then
      some (index, binding.2.1, group.partition) else none

/-- Decode every declared lag window against the original fitted acquisition roster. -/
def registeredAgeLagWindows (alignment : Value) (groups : Option (List Group)) :
    Option (List (Nat × Nat × Int × Int)) := do
  let .object fields := alignment | none
  let .object model ← field? fields "posterior_model" | none
  match field? model "lag_windows" with
  | none => return []
  | some raw =>
    let axes ← fittedAgeDifferenceAxes alignment groups
    array? (fun value => do
      let row ← object? ["first_group", "second_group", "lower_years", "upper_years"] value
      let first ← string? (← field? row "first_group")
      let second ← string? (← field? row "second_group")
      let a ← axes.find? (fun axis => axis.2.1 == first)
      let b ← axes.find? (fun axis => axis.2.1 == second)
      let .integer lower ← field? row "lower_years" | none
      let .integer upper ← field? row "upper_years" | none
      guard (a.1 ≠ b.1 ∧ lower ≤ upper)
      return (a.1, b.1, lower, upper)) raw

def InClosedCells (q : ℝ) (cells : List (ℚ × ℚ)) : Prop :=
  ∃ cell ∈ cells, q ∈ Icc (cell.1 : ℝ) (cell.2 : ℝ)

theorem InClosedCells.of_checked_members {q : ℝ} {cells cover : List (ℚ × ℚ)}
    (enclosed : InClosedCells q cells)
    (checked : cells.all (fun cell => decide (cell ∈ cover)) = true) :
    InClosedCells q cover := by
  obtain ⟨cell, member, band⟩ := enclosed
  exact ⟨cell, of_decide_eq_true (List.all_eq_true.mp checked cell member), band⟩

namespace InversePublication

structure Projection where
  status : String
  semantics : String
  retained : List String
  witnessed : List String
  masks : List (String × List ℕ)
  cells : List (ℚ × ℚ)
  confirmationUsed : Bool
  deriving DecidableEq

def supportStatus (cells : List (ℚ × ℚ)) (witnessed : List String) : String :=
  if cells.isEmpty then "EMPTY"
  else if witnessed.isEmpty then "OUTER_SUPPORT_REMAINS" else "NONEMPTY_WITNESSED"

private def fitFields : List String := ["status", "target", "semantics", "criterion", "retained_histories",
  "fit_attained_histories", "cell_indices_by_history", "outer_union_of_closed_cells", "confirmation_used_in_fit"]

def decode (bits : Nat) (histories : List String) (value : Value) : Option Projection := do
  let .object fields := value | none
  literal? "scicert-e2e-shared-age-inverse-uq/1" (← field? fields "format")
  let fit ← Fields.object? fitFields (← field? fields "fit_support")
  literal? "registered_continuum_fem_qoi" (← field? fit "target")
  literal? "FIT_AND_CALIBRATION_AFFINE_READOUT_BANDS" (← field? fit "criterion")
  let status ← field? fit "status" >>= string?
  let semantics ← field? fit "semantics" >>= string?
  let retained ← field? fit "retained_histories" >>= Fields.array? string?
  let witnessed ← field? fit "fit_attained_histories" >>= Fields.array? string?
  let table ← Fields.object? histories (← field? fit "cell_indices_by_history")
  let masks ← histories.mapM fun name => do
    let indices ← field? table name >>= Fields.array? (Fields.natural? 65536)
    return (name, indices)
  let cells ← Fields.array? (fun cell => do
    let fields ← Fields.object? ["lower", "upper"] cell
    let lo ← field? fields "lower" >>= Fields.rational? bits
    let hi ← field? fields "upper" >>= Fields.rational? bits
    guard (lo ≤ hi)
    return (lo,hi)) (← field? fit "outer_union_of_closed_cells")
  let .bool confirmationUsed ← field? fit "confirmation_used_in_fit" | none
  return ⟨status, semantics, retained, witnessed, masks, cells, confirmationUsed⟩

def agrees (bits : Nat) (histories : List String) (expected : Projection) (value : Value) : Option Bool :=
  (decode bits histories value).map (fun published => decide (published = expected))

def Projection.cellsFor (p : Projection) (partition : List (ℚ × ℚ)) (name : String) : Option (List (ℚ × ℚ)) := do
  let indices ← p.masks.lookup name
  indices.mapM fun i => partition[i]?

structure PosteriorProjection where
  status : String
  normalizer : ℚ × ℚ
  historyProbabilities : Option (List (String × (ℚ × ℚ)))
  deriving DecidableEq

structure PosteriorCustody where
  protocol : String
  alignment : String
  femPacket : String
  partitionDepth : ℕ
  identification : String
  posterior : String

private def posteriorBand? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← Fields.object? ["lower","upper"] value
  let lo ← field? fields "lower" >>= Fields.rational? bits
  let hi ← field? fields "upper" >>= Fields.rational? bits
  guard (0 ≤ lo ∧ lo ≤ hi)
  return (lo,hi)

/-- Decode the published posterior at the original fitted normalizer. Bounds
starting at zero carry no normalized probabilities. -/
def decodePosterior (bits : Nat) (histories : List String) (custody : PosteriorCustody)
    (value : Value) : Option PosteriorProjection := do
  let .object root := value | none
  literal? "scicert-e2e-shared-age-inverse-uq/1" (← field? root "format")
  literal? custody.protocol (← field? root "protocol_digest")
  literal? custody.alignment (← field? root "alignment_sha256")
  literal? custody.femPacket (← field? root "continuum_fem_packet_sha256")
  literal? custody.identification (← field? root "identification_sha256")
  let depth ← field? root "continuum_dyadic_depth" >>= Fields.natural? 65536
  guard (depth = custody.partitionDepth)
  let fields ← Fields.object? ["status","normalizer","history_probabilities","posterior_sha256"]
    (← field? root "fitted_posterior")
  literal? custody.posterior (← field? fields "posterior_sha256")
  let normalizer ← field? fields "normalizer" >>= posteriorBand? bits
  let probabilities ← field? fields "history_probabilities"
  if 0 < normalizer.1 then
    literal? "BOUNDED" (← field? fields "status")
    let rows ← Fields.object? histories probabilities
    let bands ← histories.mapM fun name => do
      let band ← field? rows name >>= posteriorBand? bits
      guard (band.2 ≤ 1)
      return (name,band)
    return ⟨"BOUNDED",normalizer,some bands⟩
  else
    let status := if normalizer.2 = 0 then "ZERO_EVIDENCE" else "POSITIVE_NORMALIZER_UNRESOLVED"
    literal? status (← field? fields "status")
    let .null := probabilities | none
    return ⟨status,normalizer,none⟩

def changeSection (value : Value) (sectionName key : String) (change : Value → Option Value) : Option Value := do
  let .object root := value | none
  let .object fields ← field? root sectionName | none
  let modified ← field? fields key >>= change
  let replacement : Value := .object (fields.map fun (name, entry) => if name = key then (name, modified) else (name, entry))
  return .object (root.map fun (name, entry) => if name = sectionName then (name, replacement) else (name, entry))

/-- Preserve the decoded document while changing one existing fit field. -/
def changeFit (value : Value) (key : String) (change : Value → Option Value) : Option Value :=
  changeSection value "fit_support" key change

/-- Preserve the fit and original lineage while changing one posterior field. -/
def changePosterior (value : Value) (key : String) (replacement : Value) : Option Value :=
  changeSection value "fitted_posterior" key (fun _ => some replacement)

def changedCells : Value → Option Value
  | .array [] => some (.array [.object [("lower", .string "0/1"), ("upper", .string "0/1")]])
  | .array (_ :: later) => some (.array later)
  | _ => none

end InversePublication

namespace AgeDifferencePublication

structure CellBound where
  history : String
  index : ℕ
  firstAge : ℕ × ℕ
  secondAge : ℕ × ℕ
  difference : Int × Int
  deriving DecidableEq

structure Witness where
  history : String
  index : ℕ
  ordering : String
  choices : List (Option ℕ)
  difference : Int
  deriving DecidableEq

structure Pair where
  first : String
  second : String
  intervals : List (Int × Int)
  possibleOrderings : List String
  cells : List CellBound
  witnesses : List Witness
  witnessedAtFEM : List String
  deriving DecidableEq

structure Projection where
  axes : List (ℕ × String × String)
  pairs : List Pair
  deriving DecidableEq

private def integer? : Value → Option Int
  | .integer value => some value
  | _ => none

private def band? {α : Type} (number : Value → Option α) (ordered : α → α → Bool)
    (value : Value) : Option (α × α) := do
  let fields ← object? ["lower", "upper"] value
  let lo ← field? fields "lower" >>= number
  let hi ← field? fields "upper" >>= number
  guard (ordered lo hi)
  return (lo, hi)

private def axis? (value : Value) : Option (ℕ × String × String) := do
  let fields ← object? ["group_index", "readout_group", "partition"] value
  return (← field? fields "group_index" >>= natural? 65536,
    ← field? fields "readout_group" >>= string?, ← field? fields "partition" >>= string?)

private def cell? (value : Value) : Option CellBound := do
  let fields ← object? ["history_id", "cell_index", "first_age_bounds_bp", "second_age_bounds_bp", "bounds"] value
  let ages := band? (natural? 10000000) (fun lo hi => decide (lo ≤ hi))
  let first ← field? fields "first_age_bounds_bp" >>= ages
  let second ← field? fields "second_age_bounds_bp" >>= ages
  let difference ← field? fields "bounds" >>= band? integer? (fun lo hi => decide (lo ≤ hi))
  guard (difference = ((first.1 : Int) - (second.2 : Int), (first.2 : Int) - (second.1 : Int)))
  return ⟨← field? fields "history_id" >>= string?, ← field? fields "cell_index" >>= natural? 65536,
    first, second, difference⟩

private def witness? (axes : List (ℕ × String × String)) (groupCount first second : ℕ)
    (value : Value) : Option Witness := do
  let fields ← object? ["history_id", "cell_index", "ordering", "ages_bp_by_group", "difference_years"] value
  let ages ← object? (axes.map fun axis => axis.2.1) (← field? fields "ages_bp_by_group")
  let choices ← (List.range groupCount).mapM fun index =>
    match axes.find? (fun axis => axis.1 == index) with
    | none => some none
    | some axis => (field? ages axis.2.1 >>= natural? 10000000).map some
  let firstAge ← (choices[first]?).bind id
  let secondAge ← (choices[second]?).bind id
  let difference ← field? fields "difference_years" >>= integer?
  guard (difference = (firstAge : Int) - (secondAge : Int))
  let ordering := if difference < 0 then "FIRST_YOUNGER"
    else if difference = 0 then "SAME_AGE" else "FIRST_OLDER"
  literal? ordering (← field? fields "ordering")
  return ⟨← field? fields "history_id" >>= string?, ← field? fields "cell_index" >>= natural? 65536,
    ordering, choices, difference⟩

private def insertInterval : List (Int × Int) → (Int × Int) → List (Int × Int)
  | [], added => [added]
  | current :: rest, added =>
    if added.2 + 1 < current.1 then added :: current :: rest
    else if current.2 + 1 < added.1 then current :: insertInterval rest added
    else insertInterval rest (min added.1 current.1, max added.2 current.2)

private def orderings := ["FIRST_YOUNGER", "SAME_AGE", "FIRST_OLDER"]

private def possibleOrderings (intervals : List (Int × Int)) : List String :=
  (if intervals.any (fun band => decide (band.1 < 0)) then ["FIRST_YOUNGER"] else []) ++
  (if intervals.any (fun band => decide (band.1 ≤ 0 ∧ 0 ≤ band.2)) then ["SAME_AGE"] else []) ++
  (if intervals.any (fun band => decide (0 < band.2)) then ["FIRST_OLDER"] else [])

private def pair? (axes : List (ℕ × String × String)) (groupCount cellCount : ℕ)
    (expectedCells : List (String × ℕ)) (value : Value) : Option Pair := do
  let fields ← object? ["first_group", "second_group", "outer_union_of_closed_integer_intervals",
    "orderings_in_outer_enclosure", "cell_bounds", "ordering_witnesses", "orderings_witnessed_at_original_fem_output"] value
  let first ← field? fields "first_group" >>= string?
  let second ← field? fields "second_group" >>= string?
  let a ← axes.find? (fun axis => axis.2.1 == first)
  let b ← axes.find? (fun axis => axis.2.1 == second)
  let cells ← field? fields "cell_bounds" >>= array? cell?
  guard (cells.map (fun cell => (cell.history, cell.index)) = expectedCells)
  let intervals ← field? fields "outer_union_of_closed_integer_intervals" >>= array? (band? integer? (fun lo hi => decide (lo ≤ hi)))
  guard (intervals = cells.foldl (fun union cell => insertInterval union cell.difference) [])
  let possible ← field? fields "orderings_in_outer_enclosure" >>= array? string?
  guard (possible = possibleOrderings intervals)
  let witnesses ← field? fields "ordering_witnesses" >>= array? (witness? axes groupCount a.1 b.1)
  guard (witnesses.all (fun row => expectedCells.contains (row.history, row.index)))
  let witnessed ← field? fields "orderings_witnessed_at_original_fem_output" >>= array? string?
  guard (witnessed = orderings.filter (fun order =>
    (List.range cellCount).all (fun index => witnesses.any (fun row => row.index == index && row.ordering == order))))
  return ⟨first, second, intervals, possible, cells, witnesses, witnessed⟩

def axisPairs : List (ℕ × String × String) → List (String × String)
  | [] => []
  | first :: rest => rest.map (fun second => (first.2.1, second.2.1)) ++ axisPairs rest

/-- The original inverse report uses the same axes, continuum masks, signed intervals, and full age assignments. -/
def decode (groupCount cellCount : ℕ) (axes : List (ℕ × String × String))
    (masks : List (String × List ℕ)) (value : Value) : Option Projection := do
  let .object root := value | none
  literal? "scicert-e2e-shared-age-inverse-uq/1" (← field? root "format")
  let fields ← object? ["format", "orientation", "unit", "semantics", "confirmation_used_in_fit",
    "ordering_witness_scope", "axes", "pairs"] (← field? root "fitted_age_differences")
  literal? "scicert-e2e-fitted-age-differences/1" (← field? fields "format")
  literal? "first-minus-second-years-before-present/v1" (← field? fields "orientation")
  literal? "year" (← field? fields "unit")
  literal? "OUTER_ENCLOSURE" (← field? fields "semantics")
  literal? "fixed-physical-value-in-registered-continuum-cell/v1" (← field? fields "ordering_witness_scope")
  let .bool false ← field? fields "confirmation_used_in_fit" | none
  let decodedAxes ← field? fields "axes" >>= array? axis?
  guard (decodedAxes = axes ∧ 0 < cellCount)
  let expectedCells := masks.flatMap (fun (name, indices) => indices.map (fun index => (name, index)))
  let pairs ← field? fields "pairs" >>= array? (pair? axes groupCount cellCount expectedCells)
  guard (pairs.map (fun pair => (pair.first, pair.second)) = axisPairs axes)
  return ⟨decodedAxes, pairs⟩

def changeHeader (value : Value) (key : String) (replacement : Value) : Option Value :=
  InversePublication.changeSection value "fitted_age_differences" key (fun _ => some replacement)

private def changeFirstPairField (value : Value) (key : String) (whenEmpty : Value) : Option Value :=
  InversePublication.changeSection value "fitted_age_differences" "pairs" fun
    | .array (.object first :: rest) => do
      let .array rows ← field? first key | none
      let changed := match rows with
        | [] => [whenEmpty]
        | _ :: later => later
      return .array (.object (first.map fun (name, original) =>
        if name = key then (name, .array changed) else (name, original)) :: rest)
    | .array [] => some (.array [.null])
    | _ => none

def changeFirstUnion (value : Value) : Option Value :=
  changeFirstPairField value "outer_union_of_closed_integer_intervals" (.object [("lower", .integer 0), ("upper", .integer 0)])

def changeFirstWitnesses (value : Value) : Option Value :=
  changeFirstPairField value "ordering_witnesses" .null

end AgeDifferencePublication

namespace AgeOrderingPublication

abbrev Band := ℚ × ℚ

structure Cell where
  qoi : Band
  byHistory : List (String × Band)
  probability : Option Band
  deriving DecidableEq

structure Event where
  cells : List Cell
  probability : Option Band
  deriving DecidableEq

structure Pair where
  first : String
  second : String
  groupIndices : ℕ × ℕ
  orderings : List (String × Event)
  deriving DecidableEq

structure Conditioned where
  cells : List (Band × Option (List (String × Band)))
  historyProbabilities : Option (List (String × Band))
  deriving DecidableEq

structure Window where
  first : String
  second : String
  registration : ℕ × ℕ × Int × Int
  event : Event
  historyGiven : Conditioned
  deriving DecidableEq

structure Projection where
  pairs : List Pair
  windows : List Window
  deriving DecidableEq

private def band? (value : Value) : Option Band := do
  let fields ← object? ["lower", "upper"] value
  let lo ← field? fields "lower" >>= rational? 8192
  let hi ← field? fields "upper" >>= rational? 8192
  guard (lo ≤ hi)
  return (lo, hi)

private def probability? (value : Value) : Option Band := do
  let band ← band? value
  guard (0 ≤ band.1 ∧ band.2 ≤ 1)
  return band

private def nullable? {α : Type} (read : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (read value).map some

private def table? (names : List String) (value : Value) : Option (List (String × Band)) := do
  let fields ← object? names value
  names.mapM fun name => do
    return (name, ← field? fields name >>= probability?)

private def cell? (names : List String) (value : Value) : Option Cell := do
  let fields ← object? ["continuum_qoi_enclosure", "conditional_probability_by_history", "probability"] value
  return ⟨← field? fields "continuum_qoi_enclosure" >>= band?,
    ← field? fields "conditional_probability_by_history" >>= table? names,
    ← field? fields "probability" >>= nullable? probability?⟩

private def envelope? : List Band → Option Band
  | [] => none
  | first :: rest => some (SciCert.Statistics.FiniteFittedLikelihood.envelope first rest)

private def event? (names : List String) (partition normalizers : List Band) (bounded : Bool)
    (fields : List (String × Value)) : Option Event := do
  let cells ← field? fields "cells" >>= array? (cell? names)
  guard (cells.map Cell.qoi = partition ∧
    cells.map (fun row => row.probability.isSome) = normalizers.map (fun band => decide (0 < band.1)))
  let probability ← field? fields "probability" >>= nullable? probability?
  if bounded then
    let bands ← cells.mapM Cell.probability
    guard (probability.isSome ∧ probability = envelope? bands)
  else
    guard (probability = none)
  return ⟨cells, probability⟩

private def groups? (axes : List (ℕ × String × String)) (fields : List (String × Value)) :
    Option (String × String × ℕ × ℕ) := do
  let first ← field? fields "first_group" >>= string?
  let second ← field? fields "second_group" >>= string?
  let a ← axes.find? (fun axis => axis.2.1 == first)
  let b ← axes.find? (fun axis => axis.2.1 == second)
  let [i, j] ← field? fields "group_indices" >>= array? (natural? 65536) | none
  guard (i = a.1 ∧ j = b.1 ∧ i ≠ j)
  return (first, second, i, j)

private def pair? (names : List String) (axes : List (ℕ × String × String))
    (partition normalizers : List Band) (bounded : Bool) (value : Value) : Option Pair := do
  let fields ← object? ["first_group", "second_group", "group_indices", "orderings"] value
  let (first, second, i, j) ← groups? axes fields
  let orderings ← field? fields "orderings" >>= array? (fun entry => do
    let row ← object? ["ordering", "cells", "probability"] entry
    let ordering ← field? row "ordering" >>= string?
    return (ordering, ← event? names partition normalizers bounded row))
  guard (orderings.map Prod.fst = ["FIRST_YOUNGER", "SAME_AGE", "FIRST_OLDER"])
  return ⟨first, second, (i,j), orderings⟩

private def conditionalStatus : Option Band → String
  | none => "FITTED_NORMALIZER_UNRESOLVED"
  | some b => if 0 < b.1 then "BOUNDED"
    else if b.2 = 0 then "ZERO_LAG_EVIDENCE" else "POSITIVE_LAG_NORMALIZER_UNRESOLVED"

private def conditioned? (names : List String) (fitStatus : String) (event : Event)
    (value : Value) : Option Conditioned := do
  let fields ← object? ["status", "cells", "history_probabilities"] value
  let cells ← field? fields "cells" >>= array? (object? ["continuum_qoi_enclosure", "status", "history_probabilities"])
  guard (cells.length = event.cells.length)
  let decoded ← (cells.zip event.cells).mapM fun (row, eventCell) => do
    let qoi ← field? row "continuum_qoi_enclosure" >>= band?
    let status := conditionalStatus eventCell.probability
    literal? status (← field? row "status")
    let updated ← field? row "history_probabilities" >>= nullable? (table? names)
    guard (qoi = eventCell.qoi ∧ updated.isSome = (status == "BOUNDED"))
    return (qoi, updated)
  let status := if fitStatus = "BOUNDED" then conditionalStatus event.probability else fitStatus
  literal? status (← field? fields "status")
  let result ← field? fields "history_probabilities" >>= nullable? (table? names)
  guard (result.isSome = (status == "BOUNDED"))
  return ⟨decoded, result⟩

private def window? (names : List String) (axes : List (ℕ × String × String))
    (partition normalizers : List Band) (status : String) (value : Value) : Option Window := do
  let fields ← object? ["first_group", "second_group", "lower_years", "upper_years", "group_indices",
    "cells", "probability", "history_given_window"] value
  let (first, second, i, j) ← groups? axes fields
  let .integer lo ← field? fields "lower_years" | none
  let .integer hi ← field? fields "upper_years" | none
  guard (lo ≤ hi)
  let event ← event? names partition normalizers (status == "BOUNDED") fields
  let conditioned ← field? fields "history_given_window" >>= conditioned? names status event
  return ⟨first, second, (i,j,lo,hi), event, conditioned⟩

/-- Decode the published ordering law using the original axes, fit normalizers, and lag registration. -/
def decode (names : List String) (axes : List (ℕ × String × String)) (partition normalizers : List Band)
    (registered : Option (List (ℕ × ℕ × Int × Int))) (custody : InversePublication.PosteriorCustody)
    (fitted : InversePublication.PosteriorProjection) (value : Value) : Option Projection := do
  let .object root := value | none
  literal? "scicert-e2e-shared-age-inverse-uq/1" (← field? root "format")
  let posterior ← field? root "fitted_age_ordering_posterior"
  let registered ← registered
  guard (!partition.isEmpty)
  let keys := ["format", "orientation", "posterior_sha256", "alignment_sha256", "continuum_fem_packet_sha256",
    "history_order", "scope", "confirmation_used_in_fit", "status", "pairs"]
  let fields ← object? (if registered.isEmpty then keys else keys ++ ["lag_windows"]) posterior
  literal? "scicert-e2e-fitted-age-ordering-posterior/1" (← field? fields "format")
  literal? "first-minus-second-years-before-present/v1" (← field? fields "orientation")
  literal? "fitted-registered-readouts-and-original-counts/v1" (← field? fields "scope")
  literal? custody.posterior (← field? fields "posterior_sha256")
  literal? custody.alignment (← field? fields "alignment_sha256")
  literal? custody.femPacket (← field? fields "continuum_fem_packet_sha256")
  literal? fitted.status (← field? fields "status")
  let .bool false ← field? fields "confirmation_used_in_fit" | none
  let listed ← field? fields "history_order" >>= array? string?
  guard (listed = names ∧ partition.length = normalizers.length)
  let pairs ← field? fields "pairs" >>= array? (pair? names axes partition normalizers (fitted.status == "BOUNDED"))
  guard (pairs.map (fun pair => (pair.first, pair.second)) = AgeDifferencePublication.axisPairs axes)
  let windows ← match field? fields "lag_windows" with
    | none => some []
    | some rows => array? (window? names axes partition normalizers fitted.status) rows
  guard (windows.map Window.registration = registered)
  return ⟨pairs, windows⟩

def change (value : Value) (key : String) (replacement : Value → Option Value) : Option Value :=
  InversePublication.changeSection value "fitted_age_ordering_posterior" key replacement

def changeFirstOrderProbability (value : Value) : Option Value :=
  change value "pairs" fun
    | .array (.object first :: rest) => do
      let .array (.object order :: otherOrders) ← field? first "orderings" | none
      let old ← field? order "probability"
      let replacement : Value := match old with
        | .null => .object [("lower", .string "0/1"), ("upper", .string "0/1")]
        | _ => .null
      let updated := order.map fun (key, row) => (key, if key = "probability" then replacement else row)
      return .array (.object (first.map fun (key, row) =>
        (key, if key = "orderings" then .array (.object updated :: otherOrders) else row)) :: rest)
    | .array [] => some (.array [.null])
    | _ => none

def changeFirstLagWindow (value : Value) : Option Value := do
  let .object root := value | none
  let key := "fitted_age_ordering_posterior"
  let .object fields ← field? root key | none
  let updated ← match field? fields "lag_windows" with
    | none => some (("lag_windows", .array [.null]) :: fields)
    | some (.array (.object first :: rest)) => do
      let .integer hi ← field? first "upper_years" | none
      let changed : Value := .array (.object (first.map fun (name, row) =>
        (name, if name = "upper_years" then Value.integer (hi + 1) else row)) :: rest)
      pure (fields.map fun (name, row) => (name, if name = "lag_windows" then changed else row))
    | _ => none
  return .object (root.map fun (name, entry) => (name, if name = key then .object updated else entry))

end AgeOrderingPublication

namespace IdentificationPublication

structure CandidateAges where
  name : String
  coarse : List (List ℕ)
  cells : List (List (List ℕ))

structure Projection where
  assessed : String
  roster : List String
  retained : List String
  excluded : List String
  witnessed : List String
  unique : Option String
  outcome : String
  heldOut : List (String × String)
  masks : List (String × List ℕ)
  cells : List (String × List (ℚ × ℚ))
  deriving DecidableEq

def holdoutStatus (groups : List Group) (row : CandidateAges) (fitMask : List ℕ) : String :=
  if fitMask.isEmpty then "FIT_EXCLUDED"
  else if (groups.zip row.coarse).all (fun (group, ages) => group.partition != "confirmation" || !ages.isEmpty) &&
      row.cells.any (fun groups => groups.all (fun ages => !ages.isEmpty)) then "OUTER_SUPPORT_REMAINS"
  else "EXCLUDED"

/-- Compute the identified outcome from fit-only support and witnesses. A
held-out diagnostic cannot change the fit mask, and exact zero fitted
evidence suppresses the unique readout claim in the published decision. -/
def fromOriginal (assessed : String) (roster witnessed : List String) (groups : List Group)
    (partition : List (ℚ × ℚ)) (ages : List CandidateAges) (fitStatus : String) : Projection :=
  let masks := ages.map fun row =>
    let indices := if fitCellSupported groups row.coarse then
      row.cells.zipIdx.filterMap fun (cell, index) =>
        if fitCellSupported groups cell then some index else none
      else []
    (row.name, indices)
  let retained := (masks.filter (fun row => !row.2.isEmpty)).map Prod.fst
  let excluded := roster.filter (fun name => !retained.contains name)
  let unique := match retained with
    | [name] => if fitStatus != "ZERO_EVIDENCE" && witnessed.contains name then some name else none
    | _ => none
  let outcome := if fitStatus = "ZERO_EVIDENCE" then "ZERO_EVIDENCE"
    else if unique.isSome then "REGISTERED_SHARED_AGE_HISTORY_IDENTIFIED"
    else if excluded.isEmpty then "SHARED_AGE_OUTER_HISTORY_SUPPORT"
    else "CONDITIONAL_SHARED_AGE_HISTORY_EXCLUSION"
  let heldOut := ages.map fun row =>
    (row.name, holdoutStatus groups row ((masks.lookup row.name).getD []))
  let cells := masks.map fun (name, indices) => (name, indices.filterMap fun i => partition[i]?)
  ⟨assessed, roster, retained, excluded, witnessed, unique, outcome, heldOut, masks, cells⟩

private def table? {α : Type} (names : List String) (read : Value → Option α)
    (value : Value) : Option (List (String × α)) := do
  let fields ← object? names value
  names.mapM fun name => do
    return (name, ← field? fields name >>= read)

private def interval? (value : Value) : Option (ℚ × ℚ) := do
  let bounds ← object? ["lower", "upper"] value
  let lo ← field? bounds "lower" >>= rational? 8192
  let hi ← field? bounds "upper" >>= rational? 8192
  guard (lo ≤ hi)
  return (lo, hi)

/-- Read the scientific decision from the original dyadic identification file.
The discrete result remains separate from its optional continuous fitted law. -/
def decode (document : Value) (custody : InversePublication.PosteriorCustody) : Option Projection := do
  let .object fields := document | none
  let format ← field? fields "format" >>= string?
  if (field? fields "continuous_fitted_history").isSome then
    guard (format = "scicert-e2e-shared-age-identification/9")
  else
    guard (format = "scicert-e2e-shared-age-identification/8")
  literal? custody.protocol (← field? fields "protocol_digest")
  literal? "OPEN" (← field? fields "status")
  let .bool false ← field? fields "held_out_used_to_filter_histories" | none
  let .bool false ← field? fields "native_profile_replay_established" | none
  let .bool false ← field? fields "attainment_established" | none
  let .array [] ← field? fields "unassessed_histories" | none
  let assessed ← field? fields "assessed_history_id" >>= string?
  let roster ← field? fields "assessed_history_ids" >>= array? string?
  let retained ← field? fields "retained_histories" >>= array? string?
  let excluded ← field? fields "fit_excluded_history_ids" >>= array? string?
  let witnessed ← field? fields "fit_attained_history_ids" >>= array? string?
  let picked ← field? fields "unique_history_id"
  let unique ← match picked with
    | .null => some none
    | .string name => some (some name)
    | _ => none
  let outcome ← field? fields "outcome" >>= string?
  let heldOut ← field? fields "held_out_status_by_history" >>= table? roster string?
  let primary ← heldOut.lookup assessed
  literal? primary (← field? fields "held_out_status")
  let .bool empty ← field? fields "fit_support_empty" | none
  guard (empty = retained.isEmpty)
  let masks ← field? fields "fit_compatible_continuum_cell_indices_by_history" >>=
    table? roster (array? (natural? 65536))
  let cells ← field? fields "fit_continuum_qoi_enclosures_by_history" >>= table? roster (array? interval?)
  return ⟨assessed, roster, retained, excluded, witnessed, unique, outcome, heldOut, masks, cells⟩

def change (value : Value) (key : String) (replacement : Value) : Option Value := do
  let .object fields := value | none
  let _ ← field? fields key
  return .object (fields.map fun (name, row) => (name, if name = key then replacement else row))

end IdentificationPublication

def continuumFitMasks (groups : Option (List Group)) (cells : List (List (List ℕ))) :
    Option (List Bool × List Bool) := do
  let roster ← groups
  guard (cells.all (fun ages => ages.length == roster.length))
  let fit := cells.map (fitCellSupported roster)
  let fitAndConfirmation := cells.map fun ages => ages.all fun kept => !kept.isEmpty
  return (fit,fitAndConfirmation)

/- The finite likelihood is conditioned on the original clock and the actual
physical solution. The posterior registration supplies the product law. -/
namespace FittedReadouts

open SciCert.Statistics.FiniteFittedLikelihood
open SciCert.UQ.AffinePolygonMoments (Band)
open SciCert.UQ.CalibratedPosteriorBounds (Contains MassBound)

private def independentAgeLaw (model : List (String × Value)) : Option Unit := do
  literal? "independent-original-uniform-integer-bp-groups/v1" (← field? model "age_law")

structure ProductAgeAxis where
  date : DateGroup
  readout : String
  group : Group

/-- The same source decoder supplies the fitted groups and their original date
axes. The explicit registration supplies independence across distinct axes. -/
def registeredProductAgeGroups (bits : Nat) (identities : OriginalIdentities) (dates : Roster)
    (readouts : List AffineReading) (alignment : Value) : Option (List ProductAgeAxis) := do
  let .object fields := alignment | none
  let .object model ← field? fields "posterior_model" | none
  independentAgeLaw model
  decodeGroupRows (fun date name group _ => ⟨date, name, group⟩) bits identities dates readouts alignment

def changeRegisteredAgeLaw (alignment replacement : Value) : Option Value := do
  let .object fields := alignment | none
  let model ← field? fields "posterior_model"
  let changed ← IdentificationPublication.change model "age_law" replacement
  IdentificationPublication.change alignment "posterior_model" changed

def confirmationCountLaw (alignment : Value) : Option Unit := do
  let .object clock := alignment | none
  literal? "scicert-e2e-shared-bp-acquisition-alignment/8" (← field? clock "format")
  checkCandidateLaw clock
  let .object model ← field? clock "posterior_model" | none
  literal? "uniform-latent-taxa-and-confirmation-marginals-independent-of-fit-and-continuum-given-history/v1"
    (← field? model "confirmation_count_law")

def likelihoodPrior (bits : Nat) (protocol alignment : Value) :
    Option (List (String × ℚ)) := do
  let .object clock := alignment | none
  checkCandidateLaw clock
  let raw ← field? clock "posterior_model"
  let keys := ["age_law","readout_event","count_law","history_prior"]
  let model ← (object? keys raw).or ((object? ("confirmation_count_law" :: keys) raw).or
    ((object? ("lag_windows" :: keys) raw).or (object? ("lag_windows" :: "confirmation_count_law" :: keys) raw)))
  if (field? model "confirmation_count_law").isSome then
    confirmationCountLaw alignment
  if (field? model "lag_windows").isSome then
    literal? "scicert-e2e-shared-bp-acquisition-alignment/8" (← field? clock "format")
  independentAgeLaw model
  literal? "all-fitted-affine-readouts-in-registered-bands/v1" (← field? model "readout_event")
  literal? "fitted-counts-independent-of-ages-and-continuum-given-history/v1" (← field? model "count_law")
  let names ← registeredCandidateNames protocol
  let prior ← object? names (← field? model "history_prior")
  let parsed ← names.mapM (fun name => do
    let weight ← rational? bits (← field? prior name)
    guard (0 ≤ weight)
    return (name,weight))
  guard ((parsed.map Prod.snd).sum = 1)
  return parsed

def confirmationGroups (groups : List Group) : List Group :=
  groups.filter fun g => g.partition == "confirmation"

def eventGroups (confirmation : Bool) (groups : List Group) : List Group :=
  if confirmation then confirmationGroups groups else fitGroups groups

private noncomputable def accepted (g : Group) (h : History) (solution : ℝ → RealPoint) : Finset ℕ := by
  classical
  exact g.ages.toFinset.filter fun age => ∀ reading ∈ g.readings, FitsReading g reading h solution age

noncomputable def likelihood (groups : List Group) (h : History) (solution : ℝ → RealPoint) : ℝ :=
  (groups.map fun g => ageMass g.ages.toFinset (accepted g h solution)).prod

/-- The event axis accepts a single age only when every reading in the group
fits the same history and physical solution at that age. -/
noncomputable def ageEventAxes (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    List (Finset ℕ × Finset ℕ) :=
  groups.map fun g => (g.ages.toFinset, accepted g h solution)

theorem agePopulation_nonempty (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    (ageRectangle ((ageEventAxes groups h solution).map Prod.fst)).Nonempty := by
  apply ageRectangle_nonempty
  intro axis member
  simp only [ageEventAxes, List.map_map, Function.comp_def] at member
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp member
  refine ⟨g.lowerAge, List.mem_toFinset.mpr ?_⟩
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.add_zero _⟩

theorem ageEventRectangle_subset (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    ageRectangle ((ageEventAxes groups h solution).map Prod.snd) ⊆
      ageRectangle ((ageEventAxes groups h solution).map Prod.fst) := by
  classical
  apply ageRectangle_mono
  induction groups with
  | nil => exact .nil
  | cons g tail ih =>
    refine .cons ?_ ih
    intro age member
    unfold accepted at member
    exact (Finset.mem_filter.mp member).1

theorem likelihood_is_uniform_rectangle (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    likelihood groups h solution = uniformRectangleMass (ageEventAxes groups h solution) := by
  rw [uniformRectangleMass_eq_product]
  simp only [likelihood, ageEventAxes, List.map_map, Function.comp_def]

theorem likelihood_nonneg (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    0 ≤ likelihood groups h solution := by
  induction groups with
  | nil => simp [likelihood]
  | cons g tail ih =>
    exact mul_nonneg (ageMass_nonneg g.ages.toFinset (accepted g h solution)) ih

private theorem groupMass_pos_iff (g : Group) (h : History) (solution : ℝ → RealPoint) :
    0 < ageMass g.ages.toFinset (accepted g h solution) ↔
      ∃ age ∈ g.ages, ∀ r ∈ g.readings, FitsReading g r h solution age := by
  classical
  have subset : accepted g h solution ⊆ g.ages.toFinset := by
    intro age member
    unfold accepted at member
    exact (Finset.mem_filter.mp member).1
  rw [ageMass_pos_iff subset]
  simp only [Finset.Nonempty, accepted, Finset.mem_filter, List.mem_toFinset]

private theorem likelihood_pos_iff_groups (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    0 < likelihood groups h solution ↔
      ∀ g ∈ groups, ∃ age ∈ g.ages, ∀ r ∈ g.readings, FitsReading g r h solution age := by
  induction groups with
  | nil => simp [likelihood]
  | cons g tail ih =>
    let head := ageMass g.ages.toFinset (accepted g h solution)
    have headNonnegative : 0 ≤ head := ageMass_nonneg _ _
    have tailNonnegative := likelihood_nonneg tail h solution
    change 0 < head * likelihood tail h solution ↔ _
    constructor
    · intro positive group present
      rcases List.mem_cons.mp present with rfl | later
      · apply (groupMass_pos_iff _ h solution).mp
        by_contra! nonpositive
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg nonpositive tailNonnegative)) positive
      · have tailPositive : 0 < likelihood tail h solution := by
          by_contra! nonpositive
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos headNonnegative nonpositive)) positive
        exact ih.mp tailPositive group later
    · intro fits
      exact mul_pos ((groupMass_pos_iff g h solution).mpr (fits g (by simp)))
        (ih.mpr fun group present => fits group (List.mem_cons_of_mem _ present))

/-- One assignment supplies a single age to every reading of its acquisition group. -/
def CoherentAgeAssignment (groups : List Group) (h : History) (solution : ℝ → RealPoint) : Prop :=
  ∃ ages : Group → ℕ, ∀ g ∈ groups, ages g ∈ g.ages ∧
    ∀ r ∈ g.readings, FitsReading g r h solution (ages g)

theorem likelihood_pos_iff_coherent (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    0 < likelihood groups h solution ↔ CoherentAgeAssignment groups h solution := by
  classical
  rw [likelihood_pos_iff_groups]
  constructor
  · intro compatible
    let ages := fun g => if member : g ∈ groups then Classical.choose (compatible g member) else g.lowerAge
    refine ⟨ages, ?_⟩
    intro g member
    simpa only [ages, dif_pos member] using Classical.choose_spec (compatible g member)
  · rintro ⟨ages, compatible⟩ g member
    exact ⟨ages g, compatible g member⟩

#print axioms likelihood_pos_iff_coherent

def FitsCalendarReading (g : Group) (reading : Reading) (h : History)
    (solution : ℝ → RealPoint) (age : ℕ) : Prop :=
  let time := reading.nominalTime + g.modelTimePerYear *
    (calendarYear age - calendarYear g.referenceAge)
  let value := reading.actual h (solution (time : ℝ))
  ((reading.value - reading.error : ℚ) : ℝ) ≤ value ∧ value ≤ ((reading.value + reading.error : ℚ) : ℝ)

theorem fitsCalendarReading_iff (g : Group) (reading : Reading) (h : History)
    (solution : ℝ → RealPoint) (age : ℕ) :
    FitsCalendarReading g reading h solution age ↔ FitsReading g reading h solution age := by
  unfold FitsCalendarReading FitsReading
  rw [Group.timeAt_calendar]

private noncomputable def calendarAccepted (g : Group) (h : History) (solution : ℝ → RealPoint) :
    Finset ℕ := by
  classical
  exact g.ages.toFinset.filter fun age => ∀ reading ∈ g.readings, FitsCalendarReading g reading h solution age

private theorem calendarAccepted_eq (g : Group) (h : History) (solution : ℝ → RealPoint) :
    calendarAccepted g h solution = accepted g h solution := by
  classical
  ext age
  simp only [calendarAccepted, accepted, Finset.mem_filter, fitsCalendarReading_iff]

/-- Calendar-coordinate evaluation preserves the registered integer-age draw
and uses one age for all readings in each group. -/
noncomputable def calendarLikelihood (groups : List Group) (h : History) (solution : ℝ → RealPoint) : ℝ :=
  (groups.map fun g => ageMass g.ages.toFinset (calendarAccepted g h solution)).prod

theorem calendarLikelihood_eq (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    calendarLikelihood groups h solution = likelihood groups h solution := by
  simp only [calendarLikelihood, likelihood, calendarAccepted_eq]

theorem calendarLikelihood_is_uniform_rectangle (groups : List Group) (h : History) (solution : ℝ → RealPoint) :
    calendarLikelihood groups h solution = uniformRectangleMass (ageEventAxes groups h solution) := by
  rw [calendarLikelihood_eq, likelihood_is_uniform_rectangle]

#print axioms ageEventRectangle_subset
#print axioms calendarLikelihood_is_uniform_rectangle

/-- The same integer age assignment passes every reading in both time frames. -/
def CoherentCalendarWitness (groups : List Group) (h : History) (solution : ℝ → RealPoint) : Prop :=
  ∃ ages : Group → ℕ, ∀ g ∈ groups, ages g ∈ g.ages ∧ ∀ r ∈ g.readings,
    FitsReading g r h solution (ages g) ∧ FitsCalendarReading g r h solution (ages g)

theorem CoherentAgeAssignment.onBothClocks {groups : List Group} {h : History} {solution : ℝ → RealPoint}
    (coherent : CoherentAgeAssignment groups h solution) : CoherentCalendarWitness groups h solution := by
  obtain ⟨ages,assigned⟩ := coherent
  refine ⟨ages, ?_⟩
  intro g present
  refine ⟨(assigned g present).1, ?_⟩
  intro r member
  have valid := (assigned g present).2 r member
  exact ⟨valid, (fitsCalendarReading_iff g r h solution (ages g)).mpr valid⟩

theorem calendarLikelihood_eq_zero_of_no_coherent {groups : List Group} {h : History} {solution : ℝ → RealPoint}
    (incompatible : ¬ CoherentAgeAssignment groups h solution) : calendarLikelihood groups h solution = 0 := by
  rw [calendarLikelihood_eq]
  exact le_antisymm (le_of_not_gt (fun positive =>
    incompatible ((likelihood_pos_iff_coherent groups h solution).mp positive))) (likelihood_nonneg groups h solution)

#print axioms CoherentAgeAssignment.onBothClocks
#print axioms calendarLikelihood_eq_zero_of_no_coherent

private def checkInner (h : History) (trace : List TraceStep) (fitted : Group → ℕ → Bool)
    (g : Group) (ages : List ℕ) : Bool :=
  ages.all fun a => (checkWitness h trace fitted g (some a)).isSome

private theorem innerAge_subset {h candidate : History} {trace : List TraceStep} {g : Group}
    {certain : List ℕ} {solution : ℝ → RealPoint} {fitted : Group → ℕ → Bool} (maps : h.maps = candidate.maps)
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (supplement : ∀ g age, fitted g age = true → GroupWitness h solution g (some age))
    (contains : checkInner h trace fitted g certain = true) : certain.toFinset ⊆ accepted g candidate solution := by
  classical
  intro age included
  have someWitness := List.all_eq_true.mp contains age (List.mem_toFinset.mp included)
  have witness : checkWitness h trace fitted g (some age) = some () := by
    cases ready : checkWitness h trace fitted g (some age) with
    | none => simp [ready] at someWitness
    | some proof => cases proof <;> rfl
  have exactReading := checkWitness_sound covers supplement witness
  unfold accepted
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr exactReading.1, fun reading present => by
    simpa only [FitsReading, Reading.actual, maps] using exactReading.2 reading present⟩

private theorem outerAge_subset {reg : Registration} {h : History} {q : ℝ} {g : Group}
    {possible : List ℕ} {solution : ℝ → RealPoint} (support : AgeSupportAt reg h q g possible)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (laws : ∀ entry ∈ h.stages, FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q)) :
    accepted g h solution ⊆ possible.toFinset := by
  classical
  intro age included
  unfold accepted at included
  obtain ⟨registered, fits⟩ := Finset.mem_filter.mp included
  exact List.mem_toFinset.mpr (support solution initial laws age (List.mem_toFinset.mp registered) fits)

private def checkBand (h : History) (trace : List TraceStep) (fitted : Group → ℕ → Bool) :
    List Group → List (List ℕ) → Option Band
  | [], [] => some (1,1)
  | g :: groups, certain :: rest => do
    let possible ← check h trace g
    if checkInner h trace fitted g certain then
      let tail ← checkBand h trace fitted groups rest
      return mulBand (ageBand g.ages.toFinset certain.toFinset possible.toFinset) tail
    else none
  | _, _ => none

private theorem checkBand_sound {h candidate : History} {trace : List TraceStep} {reg : Registration}
    {lo hi : ℚ} {q : ℝ} {groups : List Group} {inner : List (List ℕ)} {band : Band}
    {solution : ℝ → RealPoint} {fitted : Group → ℕ → Bool} (same : CellIsRecentered reg candidate h lo hi)
    (covers : ∀ time row, h.observe trace time = some row → h.PublishedRowEnclosed solution (observationBounds row))
    (outer : ∀ g possible, check h trace g = some possible → AgeSupportAt reg candidate q g possible)
    (initial : dist candidate.initial.value.real (solution (candidate.initial.time : ℝ)) ≤
      (candidate.initial.numerical : ℝ))
    (laws : ∀ entry ∈ candidate.stages,
      FollowsConstant candidate.model reg.slowForcing entry.1 solution (reg.transferReal q))
    (supplement : ∀ g age, fitted g age = true → GroupWitness h solution g (some age))
    (checked : checkBand h trace fitted groups inner = some band) :
    MassBound band (likelihood groups candidate solution) := by
  classical
  induction groups generalizing inner band with
  | nil =>
    cases inner with
    | nil =>
      have point : (1,1) = band := Option.some.inj checked
      subst band
      constructor <;> simp [likelihood]
    | cons _ _ => contradiction
  | cons g gs ih =>
    cases inner with
    | nil => contradiction
    | cons certain rest =>
      unfold checkBand at checked
      obtain ⟨possible, computed, remaining⟩ := Option.bind_eq_some_iff.mp checked
      split at remaining
      next contains =>
        obtain ⟨tail, tailRead, result⟩ := Option.bind_eq_some_iff.mp remaining
        have lower := innerAge_subset same.2.2.1 covers supplement contains
        have upper := outerAge_subset (outer g possible computed) initial laws
        have bounded := mul_enclosed (ageMass_enclosed (population := g.ages.toFinset) lower upper) (ih tailRead)
        rw [← Option.some.inj result]
        exact bounded
      next _ => contradiction

def replay (bits resultBits : Nat) (baseDoc candidateDoc cellDoc : Value)
    (reg : Registration) (p : Packet) (lo hi : ℚ) (groups : Option (List Group))
    (inner : List (List ℕ)) (confirmation : Bool := false) : Option Band := do
  let base ← decodeOriginalHistory bits resultBits baseDoc
  let candidate ← decodeOriginalHistory bits resultBits candidateDoc
  let cell ← decodeOriginalHistory bits resultBits cellDoc
  let result ← cell.replay
  let law := candidateRegistration reg base.history candidate.history
  if CellIsRecentered law candidate.history cell.history lo hi ∧
      TransferConditions law p cell.history lo hi then
    let trace ← cell.history.chain
    let roster ← groups
    checkBand cell.history trace (checkFittedTaylor cell.history law lo hi) (eventGroups confirmation roster) inner
  else none

def OriginalLikelihood (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (lo hi : ℚ) (groups : Option (List Group)) (band : Band)
    (confirmation : Bool := false) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∀ q ∈ Icc (lo : ℝ) (hi : ℝ), ∀ solution : ℝ → RealPoint,
      let h := candidate.history
      let law := candidateRegistration reg base.history h
      dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) →
      (∀ entry ∈ h.stages, FollowsConstant h.model law.slowForcing entry.1 solution (law.transferReal q)) →
      MassBound band (likelihood (eventGroups confirmation roster) h solution)

/-- A trajectory for one decoded history at the same fixed continuum output. -/
def TrajectoryAt (reg : Registration) (base candidate : OriginalHistory) (q : ℝ)
    (solution : ℝ → RealPoint) : Prop :=
  let h := candidate.history
  let law := candidateRegistration reg base.history h
  dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ) ∧
  ∀ entry ∈ h.stages, FollowsConstant h.model law.slowForcing entry.1 solution (law.transferReal q)

private def orderBounds (h : History) (trace : List TraceStep) (fitted : Group → ℕ → Bool) (roster : List Group)
    (first second : Nat) (leftInner rightInner : List ℕ) (keep : Nat × Nat → Bool) : Option Band := do
  let left ← roster[first]?
  let right ← roster[second]?
  guard (first ≠ second ∧ left ∈ fitGroups roster ∧ right ∈ fitGroups roster)
  let leftOuter ← check h trace left
  let rightOuter ← check h trace right
  if checkInner h trace fitted left leftInner && checkInner h trace fitted right rightInner then
    some (agePairBand keep leftInner.toFinset leftOuter.toFinset rightInner.toFinset rightOuter.toFinset)
  else none

noncomputable def orderingProbability (roster : List Group) (h : History) (solution : ℝ → RealPoint)
    (first second : Nat) (keep : Nat × Nat → Bool) : ℝ :=
  match roster[first]?, roster[second]? with
  | some left, some right => agePairProbability keep (accepted left h solution) (accepted right h solution)
  | _, _ => 0

def replayAgeOrder (bits resultBits : Nat) (baseDoc candidateDoc cellDoc : Value)
    (reg : Registration) (p : Packet) (lo hi : ℚ) (groups : Option (List Group))
    (first second : Nat) (leftInner rightInner : List ℕ) (keep : Nat × Nat → Bool) : Option Band := do
  let base ← decodeOriginalHistory bits resultBits baseDoc
  let candidate ← decodeOriginalHistory bits resultBits candidateDoc
  let cell ← decodeOriginalHistory bits resultBits cellDoc
  let result ← cell.replay
  let law := candidateRegistration reg base.history candidate.history
  if CellIsRecentered law candidate.history cell.history lo hi ∧
      TransferConditions law p cell.history lo hi then
    let trace ← cell.history.chain
    let roster ← groups
    orderBounds cell.history trace (checkFittedTaylor cell.history law lo hi) roster first second leftInner rightInner keep
  else none

def OriginalAgeOrderBand (bits resultBits : Nat) (baseDoc candidateDoc : Value) (reg : Registration)
    (lo hi : ℚ) (groups : Option (List Group)) (first second : Nat) (keep : Nat × Nat → Bool) (band : Band) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∀ q ∈ Icc (lo : ℝ) (hi : ℝ), ∀ solution, TrajectoryAt reg base candidate q solution →
      Contains band (orderingProbability roster candidate.history solution first second keep)

theorem replayAgeOrder_sound {bits resultBits : Nat} {baseDoc candidateDoc cellDoc : Value}
    {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)}
    {first second : Nat} {leftInner rightInner : List ℕ} {keep : Nat × Nat → Bool} {band : Band}
    (replayed : replayAgeOrder bits resultBits baseDoc candidateDoc cellDoc reg p lo hi groups
      first second leftInner rightInner keep = some band) :
    OriginalAgeOrderBand bits resultBits baseDoc candidateDoc reg lo hi groups first second keep band := by
  unfold replayAgeOrder at replayed
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨candidate, candidateRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨cell, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨result, bounded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  dsimp only at remaining
  split at remaining
  next verified =>
    obtain ⟨trace, traceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨roster, rosterRead, checked⟩ := Option.bind_eq_some_iff.mp remaining
    unfold orderBounds at checked
    obtain ⟨left, leftAt, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨right, rightAt, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨leftOuter, leftChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨rightOuter, rightChecked, checked⟩ := Option.bind_eq_some_iff.mp checked
    split at checked
    next acceptedInner =>
      have inner := Bool.and_eq_true_iff.mp acceptedInner
      refine ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,?_⟩
      intro q enclosed solution model
      have zeroForcing := (History.check_view (OriginalHistory.replay_checked bounded)).1.1
      have cellInitial : dist cell.history.initial.value.real (solution (cell.history.initial.time : ℝ)) ≤
          (cell.history.initial.numerical : ℝ) := by
        simpa only [verified.1.2.1] using model.1
      have boundedLaws := constant_stage_laws enclosed verified.2 (recentered_laws verified.1 model.2)
      have covers time row (found : cell.history.observe trace time = some row) :=
        cell.history.checked_observation_encloses traceRead zeroForcing cellInitial boundedLaws found
      have outer g possible (replayed : check cell.history trace g = some possible) :=
        outerAge_subset (recentered_support verified.1
          (bounded_age_sound enclosed verified.2 traceRead zeroForcing replayed)) model.1 model.2
      have supplement (g : Group) (age : ℕ) :=
        checkFittedTaylor_sound (g := g) (age := age) enclosed (recentered_laws verified.1 model.2) cellInitial
      rw [← Option.some.inj checked, orderingProbability, leftAt, rightAt]
      exact agePairBand_enclosed (innerAge_subset verified.1.2.2.1 covers supplement inner.1)
        (outer left leftOuter leftChecked) (innerAge_subset verified.1.2.2.1 covers supplement inner.2)
        (outer right rightOuter rightChecked)
    next _ => contradiction
  next _ => contradiction

/-- Bound the signed BP age difference for two groups on a single physical trajectory. -/
def AgeDifferenceAt (reg : Registration) (base candidate : OriginalHistory) (q : ℝ)
    (roster : List Group) (firstIndex secondIndex : Nat) (lower upper : Int)
    (outer : List (Int × Int)) : Prop :=
  ∀ firstGroup secondGroup, roster[firstIndex]? = some firstGroup → roster[secondIndex]? = some secondGroup →
    ∀ solution, TrajectoryAt reg base candidate q solution →
      ∀ firstAge ∈ firstGroup.ages, ∀ secondAge ∈ secondGroup.ages,
        (∀ r ∈ firstGroup.readings, FitsReading firstGroup r candidate.history solution firstAge) →
        (∀ r ∈ secondGroup.readings, FitsReading secondGroup r candidate.history solution secondAge) →
        let difference := (firstAge : Int) - (secondAge : Int)
        difference ∈ Icc lower upper ∧ ∃ interval ∈ outer, difference ∈ Icc interval.1 interval.2

private theorem supportAtIndex {α β : Type*} {rel : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} {index : Nat} (matched : List.Forall₂ rel xs ys)
    (left : xs[index]? = some x) (right : ys[index]? = some y) : rel x y := by
  induction matched generalizing index with
  | nil => simp at left
  | cons head _ ih =>
    cases index with
    | zero =>
      simp at left right
      subst x
      subst y
      exact head
    | succ index =>
      exact ih (by simpa only [List.getElem?_cons_succ] using left)
        (by simpa only [List.getElem?_cons_succ] using right)

theorem ageDifference_at_of_support {reg : Registration} {base candidate : OriginalHistory} {q : ℝ}
    {roster : List Group} {kept : List (List ℕ)} {first second : List ℕ}
    {firstIndex secondIndex aLo aHi bLo bHi : Nat} {lower upper : Int} {outer : List (Int × Int)}
    (supported : List.Forall₂
      (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q) roster kept)
    (firstAt : kept[firstIndex]? = some first) (secondAt : kept[secondIndex]? = some second)
    (firstBounds : first.all (fun n => decide (aLo ≤ n ∧ n ≤ aHi)) = true)
    (secondBounds : second.all (fun n => decide (bLo ≤ n ∧ n ≤ bHi)) = true)
    (published : lower = (aLo : Int) - (bHi : Int) ∧ upper = (aHi : Int) - (bLo : Int))
    (covered : outer.any (fun interval => decide (interval.1 ≤ lower ∧ upper ≤ interval.2)) = true) :
    AgeDifferenceAt reg base candidate q roster firstIndex secondIndex lower upper outer := by
  intro firstGroup secondGroup firstGroupAt secondGroupAt solution trajectory a aRegistered b bRegistered aFits bFits
  have aKept := supportAtIndex supported firstGroupAt firstAt solution trajectory.1 trajectory.2 a aRegistered aFits
  have bKept := supportAtIndex supported secondGroupAt secondAt solution trajectory.1 trajectory.2 b bRegistered bFits
  obtain ⟨aLower, aUpper⟩ := of_decide_eq_true (List.all_eq_true.mp firstBounds a aKept)
  obtain ⟨bLower, bUpper⟩ := of_decide_eq_true (List.all_eq_true.mp secondBounds b bKept)
  have bound : (a : Int) - (b : Int) ∈ Icc lower upper := by
    rw [published.1, published.2]
    exact ⟨sub_le_sub (by exact_mod_cast aLower) (by exact_mod_cast bUpper),
      sub_le_sub (by exact_mod_cast aUpper) (by exact_mod_cast bLower)⟩
  obtain ⟨interval, present, contains⟩ := List.any_eq_true.mp covered
  obtain ⟨lo, hi⟩ := of_decide_eq_true contains
  exact ⟨bound, interval, present, lo.trans bound.1, bound.2.trans hi⟩

def chosenAgeDifference (choices : List (Option Nat)) (firstIndex secondIndex : Nat) : Option Int := do
  let firstAge ← (choices[firstIndex]?).bind id
  let secondAge ← (choices[secondIndex]?).bind id
  return (firstAge : Int) - (secondAge : Int)

/-- The reported full age assignment is realized by one admissible original trajectory. -/
def OriginalAgeDifferenceWitness (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) (choices : List (Option Nat))
    (firstIndex secondIndex : Nat) (difference : Int) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∃ solution : ℝ → RealPoint, TrajectoryAt reg base candidate q solution ∧
      List.Forall₂ (fun group age => GroupWitness candidate.history solution group age ∧
        (group.partition = "confirmation" ∨ age.isSome = true)) roster choices ∧
      chosenAgeDifference choices firstIndex secondIndex = some difference

theorem ageDifferenceWitness_at {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {choices : List (Option Nat)}
    {q : ℝ} {firstIndex secondIndex : Nat} {difference : Int}
    (witness : OriginalCellWitness bits resultBits baseDoc candidateDoc reg lo hi groups choices)
    (complete : (groups.map fun roster => fitChoicesComplete roster choices) = some true)
    (chosen : chosenAgeDifference choices firstIndex secondIndex = some difference)
    (cell : q ∈ Icc (lo : ℝ) (hi : ℝ)) :
    OriginalAgeDifferenceWitness bits resultBits baseDoc candidateDoc reg groups q choices firstIndex secondIndex difference := by
  obtain ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,supported⟩ := witness
  obtain ⟨solution,initial,laws,ages⟩ := supported q cell
  rw [rosterRead] at complete
  exact ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,solution,⟨initial,laws⟩,
    complete_witnesses ages (Option.some.inj complete),chosen⟩

/-- A compatible trajectory uses one age for all readings in each fitted acquisition group. -/
def OriginalFitAt (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∃ solution : ℝ → RealPoint, TrajectoryAt reg base candidate q solution ∧
      ∀ g ∈ roster, g.partition ≠ "confirmation" →
        ∃ age ∈ g.ages, ∀ r ∈ g.readings, FitsReading g r candidate.history solution age

theorem originalFit_of_coherent {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {base candidate : OriginalHistory}
    {roster : List Group} {solution : ℝ → RealPoint}
    (baseRead : decodeOriginalHistory bits resultBits baseDoc = some base)
    (candidateRead : decodeOriginalHistory bits resultBits candidateDoc = some candidate)
    (rosterRead : groups = some roster)
    (partitions : (groups.map fun rows => rows.all (fun g => decide
      (g.partition = "fit" ∨ g.partition = "calibration" ∨ g.partition = "confirmation"))) = some true)
    (trajectory : TrajectoryAt reg base candidate q solution)
    (coherent : CoherentAgeAssignment (fitGroups roster) candidate.history solution) :
    OriginalFitAt bits resultBits baseDoc candidateDoc reg groups q := by
  obtain ⟨ages, assigned⟩ := coherent
  refine ⟨base, candidate, roster, baseRead, candidateRead, rosterRead, solution, trajectory, ?_⟩
  intro g member notHeldOut
  have checked := partitions
  rw [rosterRead] at checked
  have role := of_decide_eq_true (List.all_eq_true.mp (Option.some.inj checked) g member)
  have kept : g ∈ fitGroups roster := by
    unfold fitGroups
    refine List.mem_filter.mpr ⟨member, ?_⟩
    rcases role with fitted | calibrated | heldOut
    · simp [fitted]
    · simp [calibrated]
    · exact (notHeldOut heldOut).elim
  exact ⟨ages g, assigned g kept⟩

#print axioms originalFit_of_coherent

private theorem fit_groups_of_witnesses {h : History} {solution : ℝ → RealPoint}
    {groups : List Group} {choices : List (Option ℕ)}
    (witnessed : List.Forall₂ (fun g age => GroupWitness h solution g age ∧
      (g.partition = "confirmation" ∨ age.isSome = true)) groups choices) :
    ∀ g ∈ groups, g.partition ≠ "confirmation" →
      ∃ age ∈ g.ages, ∀ r ∈ g.readings, FitsReading g r h solution age := by
  induction witnessed with
  | nil => simp
  | @cons group choice groups choices head tail ih =>
    intro g member fitted
    rcases List.mem_cons.mp member with rfl | later
    · cases choice with
      | none =>
        have present := head.2.resolve_left fitted
        simp at present
      | some age => exact ⟨age, head.1.1, head.1.2⟩
    · exact ih g later fitted

theorem fit_at_of_witness {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ}
    (witness : OriginalFitWitness bits resultBits baseDoc candidateDoc reg groups q) :
    OriginalFitAt bits resultBits baseDoc candidateDoc reg groups q := by
  obtain ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,
    solution,choices,initial,laws,witnessed⟩ := witness
  exact ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,solution,
    ⟨initial,laws⟩,fit_groups_of_witnesses witnessed⟩

private theorem fitCellSupported_necessary {reg : Registration} {base candidate : OriginalHistory}
    {q : ℝ} {solution : ℝ → RealPoint} {groups : List Group} {kept : List (List ℕ)}
    (trajectory : TrajectoryAt reg base candidate q solution)
    (supported : List.Forall₂
      (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q) groups kept)
    (observations : ∀ g ∈ groups, g.partition ≠ "confirmation" →
      ∃ age ∈ g.ages, ∀ reading ∈ g.readings, FitsReading g reading candidate.history solution age) :
    fitCellSupported groups kept = true := by
  induction groups generalizing kept with
  | nil =>
    cases supported
    rfl
  | cons group groups ih =>
    cases kept with
    | nil => cases supported
    | cons ages rest =>
      cases supported with
      | cons head tail =>
        have keptHead : (group.partition == "confirmation" || !ages.isEmpty) = true := by
          by_cases heldOut : group.partition = "confirmation"
          · simp [heldOut]
          · obtain ⟨age, registered, compatible⟩ := observations group (by simp) heldOut
            have member := head solution trajectory.1 trajectory.2 age registered compatible
            cases ages with
            | nil => simp at member
            | cons _ _ => simp
        have keptTail := ih tail (fun g member => observations g (List.mem_cons_of_mem _ member))
        simp [fitCellSupported, keptHead, keptTail]

theorem originalFit_requires_mask {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {kept : List (List ℕ)}
    (support : ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
      decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
      List.Forall₂ (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q)
        roster kept)
    (fit : OriginalFitAt bits resultBits baseDoc candidateDoc reg groups q) :
    (groups.map fun roster => fitCellSupported roster kept) = some true := by
  obtain ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,checked⟩ := support
  obtain ⟨base',candidate',roster',baseRead',candidateRead',rosterRead',solution,trajectory,observations⟩ := fit
  have sameBase : base' = base := Option.some.inj (baseRead'.symm.trans baseRead)
  have sameCandidate : candidate' = candidate := Option.some.inj (candidateRead'.symm.trans candidateRead)
  have sameRoster : roster' = roster := Option.some.inj (rosterRead'.symm.trans rosterRead)
  subst base'
  subst candidate'
  subst roster'
  rw [rosterRead]
  exact congrArg some (fitCellSupported_necessary trajectory checked observations)

/-- Held-out agreement needs one admissible trajectory for all original readouts. -/
def OriginalAllReadoutsAt (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) : Prop :=
  ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
    ∃ solution : ℝ → RealPoint, TrajectoryAt reg base candidate q solution ∧
      ∀ group ∈ roster, ∃ age ∈ group.ages,
        ∀ reading ∈ group.readings, FitsReading group reading candidate.history solution age

private theorem allReadoutListsNonempty {reg : Registration} {base candidate : OriginalHistory}
    {q : ℝ} {solution : ℝ → RealPoint} {groups : List Group} {kept : List (List ℕ)}
    (trajectory : TrajectoryAt reg base candidate q solution)
    (checked : List.Forall₂
      (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q) groups kept)
    (observations : ∀ group ∈ groups, ∃ age ∈ group.ages,
      ∀ reading ∈ group.readings, FitsReading group reading candidate.history solution age) :
    kept.all (fun ages => !ages.isEmpty) = true := by
  induction checked with
  | nil => rfl
  | @cons group ages groups kept support _ ih =>
    obtain ⟨age, registered, fits⟩ := observations group (by simp)
    have present := support solution trajectory.1 trajectory.2 age registered fits
    have tail := ih (fun g member => observations g (List.mem_cons_of_mem _ member))
    cases ages with
    | nil => simp at present
    | cons _ _ => simp [tail]

theorem originalAllReadouts_requires_mask {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {kept : List (List ℕ)}
    (support : ∃ base candidate roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
      decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧ groups = some roster ∧
      List.Forall₂ (AgeSupportAt (candidateRegistration reg base.history candidate.history) candidate.history q)
        roster kept)
    (fit : OriginalAllReadoutsAt bits resultBits baseDoc candidateDoc reg groups q) :
    kept.all (fun ages => !ages.isEmpty) = true := by
  obtain ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,checked⟩ := support
  obtain ⟨base',candidate',roster',baseRead',candidateRead',rosterRead',solution,trajectory,observations⟩ := fit
  have sameBase : base' = base := Option.some.inj (baseRead'.symm.trans baseRead)
  have sameCandidate : candidate' = candidate := Option.some.inj (candidateRead'.symm.trans candidateRead)
  have sameRoster : roster' = roster := Option.some.inj (rosterRead'.symm.trans rosterRead)
  subst base'
  subst candidate'
  subst roster'
  exact allReadoutListsNonempty trajectory checked observations

#print axioms originalAllReadouts_requires_mask

/-- A decoded candidate has an admissible physical trajectory at the original forcing value. -/
def OriginalTrajectoryExists (bits resultBits : Nat) (baseDoc candidateDoc : Value)
    (reg : Registration) (q : ℝ) : Prop :=
  ∃ base candidate, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits candidateDoc = some candidate ∧
    ∃ solution : ℝ → RealPoint, TrajectoryAt reg base candidate q solution

theorem trajectory_exists_at {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {choices : List (Option ℕ)}
    (witnessed : OriginalCellWitness bits resultBits baseDoc candidateDoc reg lo hi groups choices)
    {q : ℝ} (cell : q ∈ Icc (lo : ℝ) (hi : ℝ)) :
    OriginalTrajectoryExists bits resultBits baseDoc candidateDoc reg q := by
  obtain ⟨base,candidate,_,baseRead,candidateRead,_,witness⟩ := witnessed
  obtain ⟨solution,initial,laws,_⟩ := witness q cell
  exact ⟨base,candidate,baseRead,candidateRead,solution,⟨initial,laws⟩⟩

theorem OriginalTrajectoryExists.for_decoded {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {q : ℝ} {base candidate : OriginalHistory}
    (found : OriginalTrajectoryExists bits resultBits baseDoc candidateDoc reg q)
    (baseRead : decodeOriginalHistory bits resultBits baseDoc = some base)
    (candidateRead : decodeOriginalHistory bits resultBits candidateDoc = some candidate) :
    ∃ solution : ℝ → RealPoint, TrajectoryAt reg base candidate q solution := by
  obtain ⟨base',candidate',decodedBase,decodedCandidate,solution,model⟩ := found
  have sameBase : base' = base := Option.some.inj (decodedBase.symm.trans baseRead)
  have sameCandidate : candidate' = candidate := Option.some.inj (decodedCandidate.symm.trans candidateRead)
  subst base'
  subst candidate'
  exact ⟨solution,model⟩

noncomputable def pairedLikelihood (firstName secondName : String) (groups : List Group)
    (first second : OriginalHistory) (firstTrace secondTrace : ℝ → RealPoint) (name : String) : ℝ :=
  if name = firstName then likelihood (fitGroups groups) first.history firstTrace
  else if name = secondName then likelihood (fitGroups groups) second.history secondTrace
  else 0

noncomputable def calendarPairedLikelihood (firstName secondName : String) (groups : List Group)
    (first second : OriginalHistory) (firstTrace secondTrace : ℝ → RealPoint) (name : String) : ℝ :=
  if name = firstName then calendarLikelihood (fitGroups groups) first.history firstTrace
  else if name = secondName then calendarLikelihood (fitGroups groups) second.history secondTrace
  else 0

theorem calendarPairedLikelihood_eq (firstName secondName : String) (groups : List Group)
    (first second : OriginalHistory) (left right : ℝ → RealPoint) :
    calendarPairedLikelihood firstName secondName groups first second left right =
      pairedLikelihood firstName secondName groups first second left right := by
  funext name
  simp only [calendarPairedLikelihood, pairedLikelihood, calendarLikelihood_eq]

/-- Both original histories have admissible solutions at the same continuum output. The
claim applies to every pair of such trajectories on the decoded acquisition roster. -/
def OriginalPairTrajectories (bits resultBits : Nat) (baseDoc firstDoc secondDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ)
    (claim : List Group → OriginalHistory → OriginalHistory →
      (ℝ → RealPoint) → (ℝ → RealPoint) → Prop) : Prop :=
  ∃ base first second roster, decodeOriginalHistory bits resultBits baseDoc = some base ∧
    decodeOriginalHistory bits resultBits firstDoc = some first ∧
    decodeOriginalHistory bits resultBits secondDoc = some second ∧ groups = some roster ∧
    (∃ firstTrace secondTrace : ℝ → RealPoint,
      TrajectoryAt reg base first q firstTrace ∧ TrajectoryAt reg base second q secondTrace) ∧
    ∀ firstTrace secondTrace : ℝ → RealPoint,
      TrajectoryAt reg base first q firstTrace → TrajectoryAt reg base second q secondTrace →
      claim roster first second firstTrace secondTrace

/-- Select the trajectory whose original document is the base trajectory. -/
def PrimaryTrajectoryBounds (useFirst : Bool) (result : Result)
    (_ : List Group) (first second : OriginalHistory) (left right : ℝ → RealPoint) : Prop :=
  if useFirst then PublishedTrajectory first.history result left
  else PublishedTrajectory second.history result right

/-- Apply the published FEM-driven enclosure directly to the selected solution
in the fitted pair. The selected candidate must decode from the base document. -/
theorem OriginalPairTrajectories.withPublishedPrimary {bits resultBits : Nat}
    {baseDoc firstDoc secondDoc : Value} {p : Packet} {reg : Registration}
    {groups : Option (List Group)} {expected : Enclosure} {useFirst : Bool}
    {claim : List Group → OriginalHistory → OriginalHistory → (ℝ → RealPoint) → (ℝ → RealPoint) → Prop}
    (paired : OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups
      (physicalOutput p) claim)
    (selected : (if useFirst then firstDoc else secondDoc) = baseDoc)
    (published : ∃ base result, decodeOriginalHistory bits resultBits baseDoc = some base ∧
      result.enclosure = expected ∧ CoupledEnclosure reg p base.history result) :
    ∃ result, result.enclosure = expected ∧
      OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups (physicalOutput p)
        (fun roster first second left right =>
          claim roster first second left right ∧ PrimaryTrajectoryBounds useFirst result roster first second left right) := by
  obtain ⟨driver,result,driverRead,bounds,enclosed⟩ := published
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,witness,checked⟩ := paired
  have sameDriver : driver = base := Option.some.inj (driverRead.symm.trans baseRead)
  subst driver
  refine ⟨result,bounds,base,first,second,roster,baseRead,firstRead,secondRead,groupRead,witness,?_⟩
  intro left right leftModel rightModel
  refine ⟨checked left right leftModel rightModel,?_⟩
  cases useFirst with
  | false =>
    have sameDocument : secondDoc = baseDoc := by simpa using selected
    rw [sameDocument] at secondRead
    have sameSecond : second = base := Option.some.inj (secondRead.symm.trans baseRead)
    subst second
    have boundsRight := FEMReservoirSampling.publishedTrajectory_at enclosed rightModel.1
      (by simpa only [candidateRegistration_self] using rightModel.2)
    simpa [PrimaryTrajectoryBounds] using boundsRight
  | true =>
    have sameDocument : firstDoc = baseDoc := by simpa using selected
    rw [sameDocument] at firstRead
    have sameFirst : first = base := Option.some.inj (firstRead.symm.trans baseRead)
    subst first
    have boundsLeft := FEMReservoirSampling.publishedTrajectory_at enclosed leftModel.1
      (by simpa only [candidateRegistration_self] using leftModel.2)
    simpa [PrimaryTrajectoryBounds] using boundsLeft

#print axioms OriginalPairTrajectories.withPublishedPrimary

def OriginalPair (bits resultBits : Nat) (baseDoc firstDoc secondDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) (firstName secondName : String)
    (claim : (String → ℝ) → Prop) : Prop :=
  OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
    (fun roster first second left right =>
      claim (pairedLikelihood firstName secondName roster first second left right))

def OriginalCalendarPair (bits resultBits : Nat) (baseDoc firstDoc secondDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) (firstName secondName : String)
    (claim : (String → ℝ) → Prop) : Prop :=
  OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
    (fun roster first second left right =>
      claim (calendarPairedLikelihood firstName secondName roster first second left right))

theorem OriginalPair.calendarize {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {firstName secondName : String}
    {claim : (String → ℝ) → Prop}
    (original : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName claim) :
    OriginalCalendarPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName claim := by
  simpa only [OriginalCalendarPair, OriginalPair, calendarPairedLikelihood_eq] using original

#print axioms OriginalPair.calendarize

theorem OriginalPair.imp {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {firstName secondName : String}
    {P Q : (String → ℝ) → Prop}
    (original : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName P)
    (weaken : ∀ readout, P readout → Q readout) :
    OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName Q := by
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,existsPair,checked⟩ := original
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,existsPair,?_⟩
  intro left right leftModel rightModel
  exact weaken _ (checked left right leftModel rightModel)

#print axioms OriginalPair.imp

/-- Change the asserted conclusion while preserving the original solutions
and acquisition roster. -/
theorem OriginalPairTrajectories.imp {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ}
    {P Q : List Group → OriginalHistory → OriginalHistory → (ℝ → RealPoint) → (ℝ → RealPoint) → Prop}
    (original : OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q P)
    (weaken : ∀ roster first second u v, P roster first second u v → Q roster first second u v) :
    OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q Q := by
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,existsPair,checked⟩ := original
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,existsPair,?_⟩
  intro left right leftModel rightModel
  exact weaken _ _ _ _ _ (checked left right leftModel rightModel)

#print axioms OriginalPairTrajectories.imp

/-- Both claims apply to the same decoded histories, acquisition roster, and trajectory pair. -/
theorem OriginalPairTrajectories.and {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ}
    {P Q : List Group → OriginalHistory → OriginalHistory → (ℝ → RealPoint) → (ℝ → RealPoint) → Prop}
    (left : OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q P)
    (right : OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q Q) :
    OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
      (fun roster first second u v => P roster first second u v ∧ Q roster first second u v) := by
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,witness,checkedP⟩ := left
  obtain ⟨otherBase,otherFirst,otherSecond,otherRoster,baseReadQ,firstReadQ,secondReadQ,groupReadQ,_,checkedQ⟩ := right
  have sameBase : otherBase = base := Option.some.inj (baseReadQ.symm.trans baseRead)
  have sameFirst : otherFirst = first := Option.some.inj (firstReadQ.symm.trans firstRead)
  have sameSecond : otherSecond = second := Option.some.inj (secondReadQ.symm.trans secondRead)
  have sameRoster : otherRoster = roster := Option.some.inj (groupReadQ.symm.trans groupRead)
  subst otherBase
  subst otherFirst
  subst otherSecond
  subst otherRoster
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,witness,?_⟩
  intro leftTrace rightTrace leftModel rightModel
  exact ⟨checkedP leftTrace rightTrace leftModel rightModel, checkedQ leftTrace rightTrace leftModel rightModel⟩

#print axioms OriginalPairTrajectories.and

theorem OriginalPair.and {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {firstName secondName : String}
    {P Q : (String → ℝ) → Prop}
    (left : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName P)
    (right : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName Q) :
    OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName
      (fun readout => P readout ∧ Q readout) := by
  unfold OriginalPair at left right ⊢
  exact OriginalPairTrajectories.and left right

#print axioms OriginalPair.and

def OriginalPrediction (bits resultBits : Nat) (baseDoc firstDoc secondDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) (firstName secondName : String)
    (claim : (String → ℝ) → ℝ → ℝ → Prop) : Prop :=
  OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
    (fun roster first second left right =>
      claim (pairedLikelihood firstName secondName roster first second left right)
        (likelihood (confirmationGroups roster) first.history left)
        (likelihood (confirmationGroups roster) second.history right))

/-- Both fitted and held-out readouts keep their registered values on the calendar clock. -/
theorem OriginalPrediction.calendarize {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {groups : Option (List Group)} {q : ℝ} {firstName secondName : String}
    {claim : (String → ℝ) → ℝ → ℝ → Prop}
    (source : OriginalPrediction bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName claim) :
    OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
      (fun roster first second left right =>
        claim (calendarPairedLikelihood firstName secondName roster first second left right)
          (calendarLikelihood (confirmationGroups roster) first.history left)
          (calendarLikelihood (confirmationGroups roster) second.history right)) := by
  simpa only [OriginalPrediction, calendarPairedLikelihood_eq, calendarLikelihood_eq] using source

#print axioms OriginalPrediction.calendarize

theorem originalPair_at {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {firstBand secondBand : Band}
    {q : ℝ} {firstName secondName : String} {claim : (String → ℝ) → Prop}
    (firstProof : OriginalLikelihood bits resultBits baseDoc firstDoc reg lo hi groups firstBand)
    (secondProof : OriginalLikelihood bits resultBits baseDoc secondDoc reg lo hi groups secondBand)
    (firstExists : OriginalTrajectoryExists bits resultBits baseDoc firstDoc reg q)
    (secondExists : OriginalTrajectoryExists bits resultBits baseDoc secondDoc reg q)
    (cell : q ∈ Icc (lo : ℝ) (hi : ℝ)) (distinct : firstName ≠ secondName)
    (bounded : ∀ readout : String → ℝ, MassBound firstBand (readout firstName) →
      MassBound secondBand (readout secondName) → claim readout) :
    OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName claim := by
  obtain ⟨base,first,roster,baseRead,firstRead,groupRead,firstSound⟩ := firstProof
  obtain ⟨base',second,roster',baseRead',secondRead,groupRead',secondSound⟩ := secondProof
  have sameBase : base' = base := Option.some.inj (baseRead'.symm.trans baseRead)
  have sameRoster : roster' = roster := Option.some.inj (groupRead'.symm.trans groupRead)
  subst base'
  subst roster'
  obtain ⟨u,uModel⟩ := OriginalTrajectoryExists.for_decoded firstExists baseRead firstRead
  obtain ⟨v,vModel⟩ := OriginalTrajectoryExists.for_decoded secondExists baseRead secondRead
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupRead,⟨u,v,uModel,vModel⟩,?_⟩
  intro firstTrace secondTrace firstModel secondModel
  apply bounded
  · simpa [pairedLikelihood] using
      firstSound q cell firstTrace firstModel.1 firstModel.2
  · simpa [pairedLikelihood, Ne.symm distinct] using
      secondSound q cell secondTrace secondModel.1 secondModel.2

private theorem confirmationLikelihood_for_decoded {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {band : Band}
    {base candidate : OriginalHistory} {roster : List Group} {q : ℝ} {trace : ℝ → RealPoint}
    (bound : OriginalLikelihood bits resultBits baseDoc candidateDoc reg lo hi groups band true)
    (baseRead : decodeOriginalHistory bits resultBits baseDoc = some base)
    (candidateRead : decodeOriginalHistory bits resultBits candidateDoc = some candidate)
    (groupsRead : groups = some roster) (cell : q ∈ Icc (lo : ℝ) (hi : ℝ))
    (model : TrajectoryAt reg base candidate q trace) :
    MassBound band (likelihood (confirmationGroups roster) candidate.history trace) := by
  obtain ⟨base',candidate',roster',firstRead,secondRead,rosterRead,sound⟩ := bound
  have sameBase : base' = base := Option.some.inj (firstRead.symm.trans baseRead)
  have sameCandidate : candidate' = candidate := Option.some.inj (secondRead.symm.trans candidateRead)
  have sameRoster : roster' = roster := Option.some.inj (rosterRead.symm.trans groupsRead)
  subst base'
  subst candidate'
  subst roster'
  exact sound q cell trace model.1 model.2

/-- Compose the fitted and held-out readouts on the same two physical trajectories. -/
theorem originalPair_with_confirmation {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {firstBand secondBand : Band}
    {q : ℝ} {firstName secondName : String} {fitClaim : (String → ℝ) → Prop}
    {claim : (String → ℝ) → ℝ → ℝ → Prop}
    (fit : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName fitClaim)
    (firstHeld : OriginalLikelihood bits resultBits baseDoc firstDoc reg lo hi groups firstBand true)
    (secondHeld : OriginalLikelihood bits resultBits baseDoc secondDoc reg lo hi groups secondBand true)
    (cell : q ∈ Icc (lo : ℝ) (hi : ℝ))
    (combine : ∀ readout a b, fitClaim readout → MassBound firstBand a → MassBound secondBand b → claim readout a b) :
    OriginalPrediction bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName claim := by
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupsRead,existsPair,fitted⟩ := fit
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupsRead,existsPair,?_⟩
  intro left right firstModel secondModel
  exact combine _ _ _ (fitted left right firstModel secondModel)
    (confirmationLikelihood_for_decoded firstHeld baseRead firstRead groupsRead cell firstModel)
    (confirmationLikelihood_for_decoded secondHeld baseRead secondRead groupsRead cell secondModel)

def OriginalOrdering (bits resultBits : Nat) (baseDoc firstDoc secondDoc : Value)
    (reg : Registration) (groups : Option (List Group)) (q : ℝ) (firstName secondName : String)
    (leftIndex rightIndex : Nat) (keep : Nat × Nat → Bool) (claim : (String → ℝ) → ℝ → ℝ → Prop) : Prop :=
  OriginalPairTrajectories bits resultBits baseDoc firstDoc secondDoc reg groups q
    (fun roster first second left right =>
      claim (pairedLikelihood firstName secondName roster first second left right)
        (orderingProbability roster first.history left leftIndex rightIndex keep)
        (orderingProbability roster second.history right leftIndex rightIndex keep))

private theorem ageOrder_for_decoded {bits resultBits : Nat} {baseDoc candidateDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {band : Band}
    {leftIndex rightIndex : Nat} {keep : Nat × Nat → Bool}
    {base candidate : OriginalHistory} {roster : List Group} {q : ℝ} {trace : ℝ → RealPoint}
    (bound : OriginalAgeOrderBand bits resultBits baseDoc candidateDoc reg lo hi groups leftIndex rightIndex keep band)
    (baseRead : decodeOriginalHistory bits resultBits baseDoc = some base)
    (candidateRead : decodeOriginalHistory bits resultBits candidateDoc = some candidate)
    (groupsRead : groups = some roster) (cell : q ∈ Icc (lo : ℝ) (hi : ℝ))
    (model : TrajectoryAt reg base candidate q trace) :
    Contains band (orderingProbability roster candidate.history trace leftIndex rightIndex keep) := by
  obtain ⟨base',candidate',roster',firstRead,secondRead,rosterRead,sound⟩ := bound
  have sameBase : base' = base := Option.some.inj (firstRead.symm.trans baseRead)
  have sameCandidate : candidate' = candidate := Option.some.inj (secondRead.symm.trans candidateRead)
  have sameRoster : roster' = roster := Option.some.inj (rosterRead.symm.trans groupsRead)
  subst base'
  subst candidate'
  subst roster'
  exact sound q cell trace model

theorem originalPair_with_ordering {bits resultBits : Nat} {baseDoc firstDoc secondDoc : Value}
    {reg : Registration} {lo hi : ℚ} {groups : Option (List Group)} {firstBand secondBand : Band}
    {q : ℝ} {firstName secondName : String} {fitClaim : (String → ℝ) → Prop}
    {leftIndex rightIndex : Nat} {keep : Nat × Nat → Bool} {claim : (String → ℝ) → ℝ → ℝ → Prop}
    (fit : OriginalPair bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName fitClaim)
    (firstOrder : OriginalAgeOrderBand bits resultBits baseDoc firstDoc reg lo hi groups leftIndex rightIndex keep firstBand)
    (secondOrder : OriginalAgeOrderBand bits resultBits baseDoc secondDoc reg lo hi groups leftIndex rightIndex keep secondBand)
    (cell : q ∈ Icc (lo : ℝ) (hi : ℝ))
    (combine : ∀ readout a b, fitClaim readout → Contains firstBand a → Contains secondBand b → claim readout a b) :
    OriginalOrdering bits resultBits baseDoc firstDoc secondDoc reg groups q firstName secondName leftIndex rightIndex keep claim := by
  obtain ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupsRead,existsPair,fitted⟩ := fit
  refine ⟨base,first,second,roster,baseRead,firstRead,secondRead,groupsRead,existsPair,?_⟩
  intro left right firstModel secondModel
  exact combine _ _ _ (fitted left right firstModel secondModel)
    (ageOrder_for_decoded firstOrder baseRead firstRead groupsRead cell firstModel)
    (ageOrder_for_decoded secondOrder baseRead secondRead groupsRead cell secondModel)

theorem replay_sound {bits resultBits : Nat} {baseDoc candidateDoc cellDoc : Value}
    {reg : Registration} {p : Packet} {lo hi : ℚ} {groups : Option (List Group)}
    {inner : List (List ℕ)} {band : Band} {confirmation : Bool}
    (replayed : replay bits resultBits baseDoc candidateDoc cellDoc reg p lo hi groups inner confirmation = some band) :
    OriginalLikelihood bits resultBits baseDoc candidateDoc reg lo hi groups band confirmation := by
  unfold OriginalLikelihood
  unfold replay at replayed
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨candidate, candidateRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨cell, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨result, bounded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  dsimp only at remaining
  split at remaining
  next verified =>
    obtain ⟨trace, traceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨roster, rosterRead, checked⟩ := Option.bind_eq_some_iff.mp remaining
    refine ⟨base,candidate,roster,baseRead,candidateRead,rosterRead,?_⟩
    intro q enclosed solution
    dsimp only
    intro initial laws
    have zeroForcing := (History.check_view (OriginalHistory.replay_checked bounded)).1.1
    have cellInitial :
        dist cell.history.initial.value.real (solution (cell.history.initial.time : ℝ)) ≤
          (cell.history.initial.numerical : ℝ) := by
      simpa only [verified.1.2.1] using initial
    have boundedLaws := constant_stage_laws enclosed verified.2 (recentered_laws verified.1 laws)
    have covers time row (found : cell.history.observe trace time = some row) :=
      cell.history.checked_observation_encloses traceRead zeroForcing cellInitial boundedLaws found
    exact checkBand_sound verified.1 covers
      (fun _ _ run => recentered_support verified.1 (bounded_age_sound enclosed verified.2 traceRead zeroForcing run))
      initial laws (fun _ _ => checkFittedTaylor_sound enclosed (recentered_laws verified.1 laws) cellInitial) checked
  next _ => contradiction

#print axioms originalFit_requires_mask
#print axioms agePopulation_nonempty
#print axioms fit_at_of_witness
#print axioms ageDifference_at_of_support
#print axioms ageDifferenceWitness_at
#print axioms replayAgeOrder_sound
#print axioms originalPair_with_ordering
#print axioms trajectory_exists_at
#print axioms originalPair_at
#print axioms originalPair_with_confirmation
#print axioms replay_sound

end FittedReadouts

#print axioms coupled_sound
#print axioms coupled_groups_sound
#print axioms replayCandidateAges_sound
#print axioms replayCellAges_sound
#print axioms replayCellWitness_sound
#print axioms replayCellFit_sound
#print axioms InClosedCells.of_checked_members
#print axioms closed_cells_cover

end SciCert.Dynamics.ForcedSharedAgeSupport
