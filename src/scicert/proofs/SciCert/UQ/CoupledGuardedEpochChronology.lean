import SciCert.UQ.CoupledGuardedEpoch
import SciCert.UQ.CoupledHistoryAttainment

/-! Project the observed post-reset rate equation back onto the original
uncertain clock. Terminal and instrument components can rule out interior
dates even when their pooled hulls cannot. -/
namespace SciCert.UQ.CoupledGuardedEpochChronology

open SciCert.Statistics
open AffineProjection (Interval covers normalize)
open ProxyCalibration (inside)
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)
open CoupledGuardedResponse (Law)
open CoupledGuardedObservations (Sensor View AllReadings joint aligned rosterRegions publishedHull publishedRegions)
open CoupledFirstHit (OriginalPaths)
open CoupledGuardedEpoch (AtEpoch)
open CoupledHistoryConflict (assignment)

private def dateSensor {n} (w : World n) : CalibratedProjection.Sensor :=
  ⟨w.targetProbe.age.base, w.targetProbe.age.coefficients, []⟩

private def datePrior {n} (w : World n) (band : Interval) : List AffineFeasibility.Row :=
  w.prior ++ CalibratedProjection.bandRows (dateSensor w) band

private def projectRegion {n} (w : World n) (band : Interval) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n (datePrior w band) w.targetProbe.age.base w.targetProbe.age.coefficients 0
    w.sensors tree

private def projectedRegions {n} (w : World n) : List Interval → List CalibratedProjection.Tree → Option (List Interval)
  | [], [] => some []
  | band :: bands, tree :: trees => do
    let first ← projectRegion w band tree
    let remaining ← projectedRegions w bands trees
    return first ++ remaining
  | _, _ => none

/-- Each candidate region is projected under the original prior and all of the earlier outer sensor bands. -/
def checkDateProjection {n} (w : World n) (bands : List Interval) (trees : List CalibratedProjection.Tree) :=
  (projectedRegions w bands trees).map normalize

private theorem projectRegion_sound {n} (w : World n) (band : Interval) (tree : CalibratedProjection.Tree)
    {regions : List Interval} (ok : projectRegion w band tree = some regions)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (path : CoupledFirstHit.Paths w true z Y) (age : inside band (w.targetProbe.age.value z)) :
    covers (w.targetProbe.age.value z) regions := by
  have prior : AffineFeasibility.Fits n (datePrior w band) z :=
    (CalibratedProjection.fits_band w.prior (dateSensor w) band z).mpr ⟨path.1, age⟩
  unfold projectRegion at ok
  apply (CalibratedProjection.check_iff ok (by norm_num) _).mpr
  refine ⟨z, ⟨prior, ?_⟩, ?_⟩
  · intro s present
    obtain ⟨c, member, rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map CoupledHistoryOriginals.Channel.sensor from present)
    exact c.enclosed z Y (w.in_box z path.1) path.2.1
      ((c.compatible_iff_original z Y).mpr (path.2.2 rfl c member))
  · rw [Rat.cast_zero]
    change |w.targetProbe.age.value z - w.targetProbe.age.value z| ≤ (0 : ℝ)
    simp

private theorem projectedRegions_sound {n} (w : World n) (bands : List Interval)
    (trees : List CalibratedProjection.Tree) {regions : List Interval}
    (ok : projectedRegions w bands trees = some regions) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (path : CoupledFirstHit.Paths w true z Y) (age : covers (w.targetProbe.age.value z) bands) :
    covers (w.targetProbe.age.value z) regions := by
  induction bands generalizing trees regions with
  | nil => exact False.elim age
  | cons band rest ih =>
    cases trees with
    | nil => simp [projectedRegions] at ok
    | cons tree tail =>
      change ((projectRegion w band tree).bind fun first =>
        (projectedRegions w rest tail).bind fun remaining => some (first ++ remaining)) = some regions at ok
      obtain ⟨first, head, restCheck⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨remaining, tailCheck, combined⟩ := Option.bind_eq_some_iff.mp restCheck
      rw [← Option.some.inj combined, ProxyPrediction.covers_iff]
      rcases age with here | later
      · obtain ⟨b, member, insideBand⟩ := (ProxyPrediction.covers_iff _ _).mp (projectRegion_sound w band tree head z Y path here)
        exact ⟨b, List.mem_append.mpr (Or.inl member), insideBand⟩
      · obtain ⟨b, member, insideBand⟩ := (ProxyPrediction.covers_iff _ _).mp (ih tail tailCheck later)
        exact ⟨b, List.mem_append.mpr (Or.inr member), insideBand⟩

theorem checked_date_projection {n} (w : World n) (bands : List Interval) (trees : List CalibratedProjection.Tree)
    {regions : List Interval} (ok : checkDateProjection w bands trees = some regions)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (path : CoupledFirstHit.Paths w true z Y) (age : covers (w.targetProbe.age.value z) bands) :
    covers (w.targetProbe.age.value z) regions := by
  obtain ⟨raw, result, combined⟩ := Option.map_eq_some_iff.mp ok
  rw [← combined, AffineProjection.covers_normalize]
  exact projectedRegions_sound w bands trees result z Y path age

theorem fitted_point_path {n} (w : World n) (win : Window) (p : List ℚ) (indices : List Nat)
    (window : CoupledSubwindowMean.admitted w win = true)
    (fit : CoupledHistoryAttainment.branchPointOK w indices p = true) :
    OriginalPaths w true (assignment n p) (w.law.trajectory (assignment n p)) := by
  have compatible := CoupledHistoryAttainment.branch_compatible w indices (assignment n p)
    (CoupledHistoryAttainment.branch_point_sound w indices p fit)
  exact (CoupledFirstHit.paths_iff_original w win window true _ _).mp
    ⟨compatible.1,compatible.2.1,fun _ c member =>
      (c.compatible_iff_original _ _).mp (compatible.2.2 c member)⟩

theorem witness_date {n} (w : World n) (p : List ℚ) (date : ℚ)
    (age : WindowEvent.atPoint n w.targetProbe.age.base w.targetProbe.age.coefficients p = date) :
    w.targetProbe.age.value (assignment n p) = (date : ℝ) := by
  rw [← age]
  exact WindowEvent.atPoint_real n _ _ p

/-- At a specified endpoint its original solver radius must fit inside the
signed nominal margin at the same rational nuisance point. -/
def endpointPointOK {n} (w : World n) (above : Bool) (threshold : ℚ) (rows : List CoupledFirstHit.Row)
    (index : Nat) (right : Bool) (date : ℚ) (p : List ℚ) : Bool :=
  match rows[index]? with
  | none => false
  | some r =>
    let t := CoupledFirstHit.rowEndpoint r right
    let form := CoupledFirstHit.endpoint w r t
    let y := WindowEvent.atPoint n form.base form.coefficients p
    decide (t = date ∧ r.solverError ≤ (if above then y - threshold else threshold - y))

theorem fitted_endpoint_hit {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (rows : List CoupledFirstHit.Row) (index : Nat) (right : Bool) (date : ℚ)
    (p : List ℚ) (Y : ℝ → Fin w.states.length → ℝ) (adopted : CoupledSubwindowMean.admitted w win = true)
    (mesh : CoupledFirstHit.rowsOK w win above threshold rows = true)
    (path : CoupledFirstHit.Paths w true (assignment n p) Y)
    (ok : endpointPointOK w above threshold rows index right date p = true) :
    ∃ u, CoupledFirstHit.FirstHit w win above threshold Y u ∧ u ≤ (date : ℝ) := by
  cases selected : rows[index]? with
  | none => simp [endpointPointOK,selected] at ok
  | some r =>
    let t := CoupledFirstHit.rowEndpoint r right
    let form := CoupledFirstHit.endpoint w r t
    let y := WindowEvent.atPoint n form.base form.coefficients p
    have checked : t = date ∧ r.solverError ≤ (if above then y - threshold else threshold - y) := by
      simpa only [endpointPointOK,selected,decide_eq_true_eq,t,form,y] using ok
    have nominal : form.value (assignment n p) = (y : ℝ) := WindowEvent.atPoint_real n _ _ p
    have certain : (r.solverError : ℝ) ≤ CoupledFirstHit.margin above threshold (form.value (assignment n p)) := by
      rw [nominal]
      cases above
      · have rational : r.solverError ≤ threshold - y := checked.2
        have bound : (r.solverError : ℝ) ≤ (threshold : ℝ) - (y : ℝ) := by exact_mod_cast rational
        simpa [CoupledFirstHit.margin] using bound
      · have rational : r.solverError ≤ y - threshold := checked.2
        have bound : (r.solverError : ℝ) ≤ (y : ℝ) - (threshold : ℝ) := by exact_mod_cast rational
        simpa [CoupledFirstHit.margin] using bound
    have hit := CoupledFirstHit.endpoint_hit w win above threshold true rows mesh r
      (List.mem_of_getElem? selected) right (assignment n p) Y path certain
    rw [← checked.1]
    exact CoupledFirstHit.least_of_hit w win above threshold true adopted (assignment n p) Y path t hit

private def clipDates : Interval → List Interval → Interval
  | prior, [] => prior
  | prior, d :: ds => clipDates (max prior.1 d.1, min prior.2 d.2) ds

private theorem clipDates_inside (prior : Interval) (dates : List Interval) (t : ℝ) :
    inside (clipDates prior dates) t ↔ inside prior t ∧ ∀ d ∈ dates, inside d t := by
  induction dates generalizing prior with
  | nil => simp [clipDates]
  | cons date rest ih =>
    have common : inside (max prior.1 date.1, min prior.2 date.2) t ↔ inside prior t ∧ inside date t := by
      simp only [inside, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
      tauto
    rw [clipDates, ih, common]
    constructor
    · rintro ⟨⟨original, head⟩, tail⟩
      exact ⟨original, fun d mem => (List.mem_cons.mp mem).elim (fun eq => by simpa only [eq] using head) (tail d)⟩
    · rintro ⟨original, all⟩
      exact ⟨⟨original, all date (by simp)⟩, fun d mem => all d (List.mem_cons_of_mem _ mem)⟩

/-- Intersect original date bands with the one prior age range. Reversed
endpoints represent the empty intersection, including disjoint readings. -/
def dateWindow (prior : Interval) (dates : List Interval) : Option Interval :=
  let common := clipDates prior dates
  if common.1 ≤ common.2 then some common else none

theorem dateWindow_iff (prior : Interval) (dates : List Interval) (t : ℝ) :
    (∃ b, dateWindow prior dates = some b ∧ inside b t) ↔
      inside prior t ∧ ∀ d ∈ dates, inside d t := by
  rw [← clipDates_inside]
  by_cases ordered : (clipDates prior dates).1 ≤ (clipDates prior dates).2
  · simp [dateWindow, ordered]
  · constructor
    · rintro ⟨b, hb, _⟩
      simp [dateWindow, ordered] at hb
    · intro h
      exact (ordered (by exact_mod_cast h.1.trans h.2)).elim

theorem activeDate_inside {prior : Interval} {dates : List Interval} {active : Interval} {t : ℝ}
    (h : dateWindow prior dates = some active) (inPrior : inside prior t)
    (inReadings : ∀ d ∈ dates, inside d t) : inside active t := by
  obtain ⟨b, date, insideBand⟩ := (dateWindow_iff prior dates t).mpr ⟨inPrior, inReadings⟩
  have same : b = active := Option.some.inj (date.symm.trans h)
  exact same ▸ insideBand

theorem emptyDate_excludes {prior : Interval} {dates : List Interval} {t : ℝ}
    (h : dateWindow prior dates = none) (inPrior : inside prior t) (inReadings : ∀ d ∈ dates, inside d t) : False := by
  obtain ⟨b, date, _⟩ := (dateWindow_iff prior dates t).mpr ⟨inPrior, inReadings⟩
  simpa [h] using date

/-- A law can contribute only after its earliest possible hit. A missing
upper-envelope root excludes acquisition under that law. -/
def guardDateWindow (calendar : Option Interval) (earliest : Option ℚ) : Option Interval := do
  let dates ← calendar
  let hit ← earliest
  dateWindow dates [(hit, dates.2)]

theorem guardDateWindow_iff (calendar : Interval) (earliest : ℚ) (t : ℝ) :
    (∃ b, guardDateWindow (some calendar) (some earliest) = some b ∧ inside b t) ↔
      inside calendar t ∧ (earliest : ℝ) ≤ t := by
  change (∃ b, dateWindow calendar [(earliest, calendar.2)] = some b ∧ inside b t) ↔ _
  rw [dateWindow_iff]
  constructor
  · rintro ⟨insideCalendar, lower⟩
    exact ⟨insideCalendar, (lower (earliest, calendar.2) (by simp)).1⟩
  · rintro ⟨insideCalendar, lower⟩
    refine ⟨insideCalendar, ?_⟩
    intro d mem
    have same : d = (earliest, calendar.2) := by simpa using mem
    subst d
    exact ⟨lower, insideCalendar.2⟩

private def dates (H r : ℚ) (terminal reading : Interval) : Interval :=
  let a := H - (terminal.1-reading.2)/r
  let b := H - (terminal.2-reading.1)/r
  (min a b,max a b)

def regions (H r : ℚ) (ages : Interval) (terminals observations : List Interval) : List Interval :=
  if r = 0 then
    if CalibratedSensitivity.meet terminals observations = [] then [] else [ages]
  else
    CalibratedSensitivity.meet [ages] (terminals.flatMap (fun b => observations.map (dates H r b)))

private theorem dates_sound (H r : ℚ) (hr : r ≠ 0) (b j : Interval) (t y x : ℝ)
    (hy : inside b y) (hx : inside j x) (rate : y-x = (r:ℝ)*((H:ℝ)-t)) :
    inside (dates H r b j) t := by
  have realr : (r:ℝ) ≠ 0 := by exact_mod_cast hr
  have invert : (y-x)/(r:ℝ) = (H:ℝ)-t := (div_eq_iff realr).mpr (by simpa [mul_comm] using rate)
  have solved : t = (H:ℝ)-(y-x)/(r:ℝ) := by rw [invert]; ring
  obtain ⟨ylo,yhi⟩ := hy
  obtain ⟨xlo,xhi⟩ := hx
  have low : (b.1:ℝ)-j.2 ≤ y-x := sub_le_sub ylo xhi
  have high : y-x ≤ (b.2:ℝ)-j.1 := sub_le_sub yhi xlo
  rw [solved]
  unfold dates inside
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_sub,Rat.cast_div]
  by_cases pos : 0 < (r:ℝ)
  · exact ⟨(min_le_right _ _).trans (sub_le_sub_left (div_le_div_of_nonneg_right high pos.le) _),
      (sub_le_sub_left (div_le_div_of_nonneg_right low pos.le) _).trans (le_max_left _ _)⟩
  · have ineg : (r:ℝ)⁻¹ ≤ 0 := inv_nonpos.mpr (le_of_not_gt pos)
    simp only [div_eq_mul_inv]
    exact ⟨(min_le_left _ _).trans (sub_le_sub_left (mul_le_mul_of_nonpos_right low ineg) _),
      (sub_le_sub_left (mul_le_mul_of_nonpos_right high ineg) _).trans (le_max_right _ _)⟩

theorem regions_sound (H r : ℚ) (ages : Interval) (terminals observations : List Interval)
    (t y x : ℝ) (time : inside ages t) (terminal : covers y terminals) (reading : covers x observations)
    (rate : y-x = (r:ℝ)*((H:ℝ)-t)) : covers t (regions H r ages terminals observations) := by
  have available : covers t [ages] := Or.inl time
  by_cases hr : r = 0
  · subst r
    have same : y = x := by simpa using (sub_eq_zero.mp (show y-x = 0 by simpa using rate))
    have overlap := (CalibratedSensitivity.covers_meet y terminals observations).mpr
      ⟨terminal,same.symm ▸ reading⟩
    have nonempty : CalibratedSensitivity.meet terminals observations ≠ [] := by
      intro h
      simpa only [h,covers] using overlap
    simpa [regions,nonempty] using available
  · rw [regions,if_neg hr,CalibratedSensitivity.covers_meet]
    refine ⟨available,(ProxyPrediction.covers_iff t _).mpr ?_⟩
    obtain ⟨b,hm,hb⟩ := (ProxyPrediction.covers_iff y terminals).mp terminal
    obtain ⟨j,hj,hx⟩ := (ProxyPrediction.covers_iff x observations).mp reading
    exact ⟨dates H r b j,List.mem_flatMap.mpr ⟨b,hm,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,
      dates_sound H r hr b j t y x hb hx rate⟩

def terminalBands (H r : ℚ) (dates observations : List Interval) : List Interval :=
  normalize (dates.flatMap fun b => CoupledGuardedEpoch.possible (CoupledGuardedEpoch.shift H r b) observations)

theorem terminal_cover (H r : ℚ) (dates observations : List Interval) (t y x : ℝ)
    (date : covers t dates) (reading : covers x observations)
    (rate : y-x = (r:ℝ)*((H:ℝ)-t)) : covers y (terminalBands H r dates observations) := by
  obtain ⟨b, member, age⟩ := (ProxyPrediction.covers_iff t dates).mp date
  have shift : inside (CoupledGuardedEpoch.shift H r b) (y-x) := by
    rw [rate]
    exact CoupledGuardedEpoch.shift_sound H r b t age
  have kept := CoupledGuardedEpoch.possible_sound (CoupledGuardedEpoch.shift H r b) observations reading shift
  obtain ⟨terminal, inBand, h⟩ := (ProxyPrediction.covers_iff y _).mp kept
  rw [terminalBands, AffineProjection.covers_normalize, ProxyPrediction.covers_iff]
  exact ⟨terminal, List.mem_flatMap.mpr ⟨b, member, inBand⟩, h⟩

private def readoutBand (shift terminal : Interval) : Interval :=
  (terminal.1 - shift.2, terminal.2 - shift.1)

/-- Bound the original sampled value with the dates and terminal regions of one
dynamics law and all of its simultaneous calibrated observations. -/
def readoutRegions (H r : ℚ) (dates terminals observations : List Interval) : List Interval :=
  CalibratedSensitivity.meet observations
    (dates.flatMap fun d => terminals.map (readoutBand (CoupledGuardedEpoch.shift H r d)))

theorem readout_sound (H r : ℚ) (dates terminals observations : List Interval) (a y x : ℝ)
    (date : covers a dates) (terminal : covers y terminals) (reading : covers x observations)
    (rate : y - x = (r : ℝ) * ((H : ℝ) - a)) : covers x (readoutRegions H r dates terminals observations) := by
  obtain ⟨d, hd, ad⟩ := (ProxyPrediction.covers_iff a dates).mp date
  obtain ⟨b, hb, yb⟩ := (ProxyPrediction.covers_iff y terminals).mp terminal
  have shifted : inside (CoupledGuardedEpoch.shift H r d) (y - x) := by
    rw [rate]
    exact CoupledGuardedEpoch.shift_sound H r d a ad
  have eq : x = y - (y - x) := by ring
  rw [readoutRegions, CalibratedSensitivity.covers_meet]
  refine ⟨reading,(ProxyPrediction.covers_iff x _).mpr
    ⟨_,List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,?_⟩⟩
  rw [eq]
  simpa only [readoutBand, inside, Rat.cast_sub] using
    And.intro (sub_le_sub yb.1 shifted.2) (sub_le_sub yb.2 shifted.1)

/-- A single proposed age and terminal value determine the acquired state.
The two marginal enclosures cannot establish this joint constraint. -/
def JointSupport (H r : ℚ) (ages : Interval) (terminals observations : List Interval) (t y : ℝ) : Prop :=
  inside ages t ∧ covers y terminals ∧ covers (y - (r : ℝ) * ((H : ℝ) - t)) observations

theorem joint_support_at {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (ages : Interval) (ss : List Sensor) (terminalBands : List Interval)
    (alignment : aligned ss = true) (nonempty : ss ≠ []) (hs : 0 < scale)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (time : inside ages (w.targetProbe.age.value z))
    (y x : ℝ) (paired : AtEpoch w win above level scale offset law z Y y x)
    (obs : AllReadings scale offset ss x) (hy : covers y terminalBands) :
    JointSupport win.upper law.rate ages terminalBands (joint scale offset ss) (w.targetProbe.age.value z) y := by
  refine ⟨time, hy, ?_⟩
  have same : y - (law.rate : ℝ) * ((win.upper : ℝ) - w.targetProbe.age.value z) = x := by
    have step := CoupledGuardedEpoch.epoch_difference w win above level scale offset law z Y y x paired
    rw [← step]
    ring
  rw [same]
  exact (CoupledGuardedObservations.joint_iff scale offset hs ss alignment nonempty x).mpr obs

theorem original_joint_support {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (ages : Interval) (ss : List Sensor) (terminalBands : List Interval)
    (ageBound : ∀ z, AffineFeasibility.Fits n w.prior z → inside ages (w.targetProbe.age.value z))
    (alignment : aligned ss = true) (nonempty : ss ≠ []) (hs : 0 < scale)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : OriginalPaths w true z Y)
    (y x : ℝ) (paired : AtEpoch w win above level scale offset law z Y y x)
    (obs : AllReadings scale offset ss x) (hy : covers y terminalBands) :
    JointSupport win.upper law.rate ages terminalBands (joint scale offset ss) (w.targetProbe.age.value z) y :=
  joint_support_at w win above level scale offset law ages ss terminalBands alignment nonempty hs z Y
    (ageBound z path.1) y x paired obs hy

/-- The value enclosed here is the fitted physical world's own affine age
evaluated at the same nuisance point that fitted the original trajectory.
All instruments observe that trajectory's shared acquired value. -/
theorem original_age {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (ages : Interval) (ss : List Sensor) (terminalBands : List Interval)
    (ageBound : ∀ z, AffineFeasibility.Fits n w.prior z → inside ages (w.targetProbe.age.value z))
    (alignment : aligned ss = true) (nonempty : ss ≠ []) (hs : 0 < scale)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : OriginalPaths w true z Y)
    (y x : ℝ) (paired : AtEpoch w win above level scale offset law z Y y x)
    (obs : AllReadings scale offset ss x) (hy : covers y terminalBands) :
    covers (w.targetProbe.age.value z) (regions win.upper law.rate ages terminalBands (joint scale offset ss)) := by
  obtain ⟨time, terminal, measured⟩ := original_joint_support w win above level scale offset law ages ss
    terminalBands ageBound alignment nonempty hs z Y path y x paired obs hy
  exact regions_sound win.upper law.rate ages _ _ _ y _ time terminal measured (by ring)

theorem roster_enclosed (views : List View) (vi : View) (mem : vi ∈ views) (a : ℝ)
    (bound : covers a vi.regions) : covers a (rosterRegions views) := by
  obtain ⟨b,hb,hit⟩ := (ProxyPrediction.covers_iff a _).mp bound
  rw [rosterRegions,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
  exact ⟨b,List.mem_flatMap.mpr ⟨vi,mem,hb⟩,hit⟩

/-- Physical occupancy and a singleton enclosure establish the sampled value. -/
theorem singleton_attained (actual : ℝ → Prop) (q : ℚ) (inhabited : ∃ x, actual x)
    (enclosed : ∀ x, actual x → covers x [(q,q)]) : actual (q : ℝ) := by
  obtain ⟨x, witness⟩ := inhabited
  have bounds : inside (q,q) x := by
    simpa only [covers, or_false, ProxyCalibration.inside, AffineProjection.inside] using enclosed x witness
  exact (le_antisymm bounds.2 bounds.1 : x = (q : ℝ)) ▸ witness

/-- A finite reported set is exact when every listed value has a physical
witness and the original class is contained in those same point intervals. -/
theorem exact_points (actual : ℝ → Prop) (points : List ℚ) (outer : List Interval)
    (checked : outer = points.map (fun q => (q,q))) (enclosed : ∀ x, actual x → covers x outer)
    (attained : ∀ q ∈ points, actual (q : ℝ)) (x : ℝ) :
    actual x ↔ covers x (points.map (fun q => (q,q))) := by
  constructor
  · intro witness
    simpa only [← checked] using enclosed x witness
  · intro cover
    obtain ⟨band, member, bounds⟩ := (ProxyPrediction.covers_iff x _).mp cover
    obtain ⟨q, point, rfl⟩ := List.mem_map.mp member
    have same : x = (q : ℝ) := le_antisymm bounds.2 bounds.1
    rw [same]
    exact attained q point

theorem published (fit : String) (rs : List Interval) (a : ℝ) (bound : covers a rs) :
    (∀ bands, publishedRegions fit rs = some bands → covers a bands) ∧
    (∀ b, publishedHull fit rs = some b → inside b a) := by
  by_cases occupied : fit = "inhabited"
  · obtain ⟨b,hb,hit⟩ := DissipativeWindowProjection.display_encloses 1 0 (by norm_num) rs a bound
    constructor
    · intro other report
      have eq : rs = other := by simpa [publishedRegions,occupied] using report
      exact eq ▸ bound
    · intro other report
      have eq : b = other := by simpa [publishedHull,occupied,hb] using report
      subst other
      simpa [inside,AffineProjection.inside] using hit
  · simp [publishedRegions,publishedHull,occupied]

#print axioms regions_sound
#print axioms fitted_point_path
#print axioms witness_date
#print axioms fitted_endpoint_hit
#print axioms checked_date_projection
#print axioms terminal_cover
#print axioms readout_sound
#print axioms original_joint_support
#print axioms dateWindow_iff
#print axioms activeDate_inside
#print axioms emptyDate_excludes
#print axioms guardDateWindow_iff
#print axioms joint_support_at
#print axioms original_age
#print axioms roster_enclosed
#print axioms singleton_attained
#print axioms exact_points
#print axioms published
end SciCert.UQ.CoupledGuardedEpochChronology
