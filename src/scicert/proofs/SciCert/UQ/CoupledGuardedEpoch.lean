import SciCert.UQ.CoupledGuardedObservations

/-! One uncertain acquisition time for all readings of a guarded history.
The clock, first hit, reset value, acquired state and terminal state belong
to the same fitted nuisance assignment and original trajectory. -/
namespace SciCert.UQ.CoupledGuardedEpoch

open SciCert.Statistics
open AffineProjection (Interval covers normalize)
open CoupledHistoryOriginals (World)
open DissipativeWindowOriginals (Window)
open CoupledFirstHit (OriginalPaths FirstHit value)
open CoupledGuardedResponse (Law Terminal post display)
open CoupledGuardedObservations (Sensor View AllReadings groupInverse joint domainOK rosterFit rosterRegions)
open ProxyCalibration (inside)

def shift (stop rate : ℚ) (age : Interval) : Interval :=
  let a := rate * (stop-age.2)
  let b := rate * (stop-age.1)
  (min a b,max a b)

theorem shift_sound (stop rate : ℚ) (age : Interval) (a : ℝ) (ha : inside age a) :
    inside (shift stop rate age) ((rate:ℝ)*((stop:ℝ)-a)) := by
  obtain ⟨l,h⟩ := ha
  unfold shift inside
  simp only [Rat.cast_min,Rat.cast_max,Rat.cast_mul,Rat.cast_sub]
  by_cases pos : 0 ≤ (rate:ℝ)
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) pos),
      (mul_le_mul_of_nonneg_left (sub_le_sub_left l _) pos).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left (sub_le_sub_left l _) (le_of_not_ge pos)),
      (mul_le_mul_of_nonpos_left (sub_le_sub_left h _) (le_of_not_ge pos)).trans (le_max_left _ _)⟩

/-- Pair the original terminal value and the value actually read. The
affine clock is evaluated at the same nuisance point as the fitted readings. -/
def AtEpoch {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ) (law : Law)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (y x : ℝ) : Prop :=
  ∃ t, FirstHit w win above (scale*level+offset) Y t ∧ t ≤ w.targetProbe.age.value z ∧
    w.targetProbe.age.value z ≤ win.upper ∧
    y = post law t (display scale offset (value w Y t)) win.upper ∧
    x = post law t (display scale offset (value w Y t)) (w.targetProbe.age.value z)

private theorem terminal_at_hit {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (Y : ℝ → Fin w.states.length → ℝ) (t : ℝ)
    (hit : FirstHit w win above (scale*level+offset) Y t) :
    Terminal w win above level scale offset law Y (post law t (display scale offset (value w Y t)) win.upper) := by
  by_cases now : t = (win.lower:ℝ)
  · subst t
    exact ⟨.immediate,hit,rfl⟩
  · exact ⟨.delayed,t,hit,lt_of_le_of_ne hit.1.1.1 (Ne.symm now),rfl⟩

theorem epoch_terminal {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (y x : ℝ)
    (pair : AtEpoch w win above level scale offset law z Y y x) :
    Terminal w win above level scale offset law Y y := by
  obtain ⟨t,h,_,_,eq,_⟩ := pair
  rw [eq]
  exact terminal_at_hit w win above level scale offset law Y t h

def triggeredRegions (branches : CoupledGuardedResponse.Branches) : List Interval :=
  normalize (branches.immediate.toList ++ branches.delayed.toList)

theorem triggered_enclosed {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (branches : CoupledGuardedResponse.Branches)
    (sound : CoupledGuardedResponse.Sound w win above level scale offset law branches)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : CoupledFirstHit.Paths w true z Y)
    (y x : ℝ) (pair : AtEpoch w win above level scale offset law z Y y x) :
    covers y (triggeredRegions branches) := by
  obtain ⟨t,hit,_,_,terminal,_⟩ := pair
  rw [triggeredRegions,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
  by_cases initial : t = (win.lower : ℝ)
  · subst t
    obtain ⟨band,reported,value⟩ := sound.byBranch z Y path y .immediate ⟨hit,terminal⟩
    change branches.immediate = some band at reported
    exact ⟨band,by simp [reported],value⟩
  · have later := lt_of_le_of_ne hit.1.1.1 (Ne.symm initial)
    obtain ⟨band,reported,value⟩ := sound.byBranch z Y path y .delayed ⟨t,hit,later,terminal⟩
    change branches.delayed = some band at reported
    exact ⟨band,by simp [reported],value⟩

theorem age_bounds {n} (w : World n) (age : Interval) (hzAge : w.targetProbe.age.range n w.box = age)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : OriginalPaths w true z Y) :
    inside age (w.targetProbe.age.value z) := by
  rw [← hzAge]
  exact ContinuousForwardOriginals.affine_age_bounds w.targetProbe.age w.box z (w.in_box z path.1)

theorem hit_epoch_at {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (y : ℝ)
    (terminal : Terminal w win above level scale offset law Y y)
    (hit : ∃ t, FirstHit w win above (scale*level+offset) Y t ∧ t ≤ w.targetProbe.age.value z)
    (beforeEnd : w.targetProbe.age.value z ≤ win.upper) :
    ∃ x, AtEpoch w win above level scale offset law z Y y x := by
  obtain ⟨t,first,early⟩ := hit
  have eq := CoupledGuardedResponse.terminal_unique w win above level scale offset law Y terminal
    (terminal_at_hit w win above level scale offset law Y t first)
  exact ⟨_,t,first,early,beforeEnd,eq,rfl⟩

theorem hit_epoch {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (age : Interval)
    (ageBound : ∀ z, AffineFeasibility.Fits n w.prior z → inside age (w.targetProbe.age.value z))
    (hEnd : age.2 ≤ win.upper)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : OriginalPaths w true z Y)
    (y : ℝ) (terminal : Terminal w win above level scale offset law Y y)
    (hit : ∃ t, FirstHit w win above (scale*level+offset) Y t ∧ t ≤ (age.1:ℝ)) :
    ∃ x, AtEpoch w win above level scale offset law z Y y x := by
  obtain ⟨t,first,early⟩ := hit
  have a := ageBound z path.1
  exact hit_epoch_at w win above level scale offset law z Y y terminal
    ⟨t,first,early.trans a.1⟩ (a.2.trans (by exact_mod_cast hEnd))

theorem epoch_difference {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (y x : ℝ)
    (pair : AtEpoch w win above level scale offset law z Y y x) :
    y-x = (law.rate:ℝ) * ((win.upper:ℝ)-w.targetProbe.age.value z) := by
  obtain ⟨t,_,_,_,hy,hx⟩ := pair
  rw [hy,hx]
  unfold post
  ring

theorem epoch_shift {n} (w : World n) (win : Window) (above : Bool) (level scale offset : ℚ)
    (law : Law) (age : Interval)
    (ageBound : ∀ z, AffineFeasibility.Fits n w.prior z → inside age (w.targetProbe.age.value z))
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : OriginalPaths w true z Y)
    (y x : ℝ) (pair : AtEpoch w win above level scale offset law z Y y x) :
    inside (shift win.upper law.rate age) (y-x) := by
  rw [epoch_difference w win above level scale offset law z Y y x pair]
  exact shift_sound win.upper law.rate age _ (ageBound z path.1)

def possible (d : Interval) (bands : List Interval) : List Interval :=
  normalize (bands.map fun b => (b.1+d.1,b.2+d.2))

def observationCover (d : Interval) (bands : List Interval) : List Interval :=
  normalize (bands.map fun b => (b.1-d.2,b.2-d.1))

private def erode (d b : Interval) : Option Interval :=
  if b.1+d.2 ≤ b.2+d.1 then some (b.1+d.2,b.2+d.1) else none

def guaranteed (d : Interval) (bands : List Interval) : List Interval :=
  normalize (bands.filterMap (erode d))

theorem possible_sound (d : Interval) (bands : List Interval) {y x : ℝ}
    (located : covers x bands) (delta : inside d (y-x)) : covers y (possible d bands) := by
  obtain ⟨b,m,l,h⟩ := (ProxyPrediction.covers_iff x bands).mp located
  obtain ⟨dl,dh⟩ := delta
  rw [possible,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
  refine ⟨_,List.mem_map.mpr ⟨b,m,rfl⟩,?_⟩
  simp only [inside,Rat.cast_add]
  constructor <;> linarith

theorem observation_enclosed (d : Interval) (bands : List Interval) {y x : ℝ}
    (located : covers y bands) (delta : inside d (y-x)) : covers x (observationCover d bands) := by
  obtain ⟨b,m,l,h⟩ := (ProxyPrediction.covers_iff y bands).mp located
  obtain ⟨dl,dh⟩ := delta
  rw [observationCover,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
  refine ⟨_,List.mem_map.mpr ⟨b,m,rfl⟩,?_⟩
  simp only [inside,Rat.cast_sub]
  constructor <;> linarith

/-- Membership in one eroded component guarantees membership in that
same original inverse component for every shift in the adopted band. -/
theorem guaranteed_sound (d : Interval) (bands : List Interval) {y x : ℝ}
    (safe : covers y (guaranteed d bands)) (delta : inside d (y-x)) : covers x bands := by
  rw [guaranteed,AffineProjection.covers_normalize,ProxyPrediction.covers_iff] at safe
  obtain ⟨q,m,hit⟩ := safe
  obtain ⟨b,hb,eq⟩ := List.mem_filterMap.mp m
  unfold erode at eq
  split at eq
  · cases eq
    obtain ⟨l,h⟩ := hit
    obtain ⟨dl,dh⟩ := delta
    apply (ProxyPrediction.covers_iff x bands).mpr
    refine ⟨b,hb,?_⟩
    simp only [Rat.cast_add] at l h
    exact ⟨by linarith,by linarith⟩
  · contradiction

def worldFit (prefit : String) (before after sure : List Interval) : String :=
  if after = [] then "excluded"
  else if prefit = "inhabited" ∧ CalibratedSensitivity.meet before sure = before then "inhabited"
  else "unresolved"

structure PairSound (P : ℝ → Prop) (pair : ℝ → ℝ → Prop) (d : Interval) : Prop where
  complete : ∀ y, P y → ∃ x, pair y x
  associated : ∀ y x, pair y x → P y ∧ inside d (y-x)

def Post (pair : ℝ → ℝ → Prop) (scale offset : ℚ) (ss : List Sensor) (y : ℝ) : Prop :=
  ∃ x, pair y x ∧ AllReadings scale offset ss x

structure Sound (pair : ℝ → ℝ → Prop) (scale offset : ℚ) (ss : List Sensor)
    (fit : String) (regions : List Interval) : Prop where
  domains : ∀ y x, pair y x → ∀ s ∈ ss, ∃ v, s.transfer.originalGraph ((scale:ℝ)*x+offset) v
  enclosed : ∀ y, Post pair scale offset ss y → covers y regions
  inhabited : fit = "inhabited" → ∃ y, Post pair scale offset ss y
  empty : fit = "excluded" → ∀ y, ¬ Post pair scale offset ss y

theorem restricted_world_sound (P : ℝ → Prop) (pair : ℝ → ℝ → Prop) (d : Interval) (scale offset : ℚ)
    (ss : List Sensor) (prefit : String) (before : List Interval) (hs : 0 < scale) (nonempty : ss ≠ [])
    (domain : domainOK scale offset ss (observationCover d before) = true)
    (associated : ∀ y x, pair y x → P y ∧ inside d (y-x)) (bound : ∀ y, P y → covers y before)
    (occupied : prefit = "inhabited" → ∃ y x, pair y x) :
    Sound pair scale offset ss
      (worldFit prefit before (CalibratedSensitivity.meet before (possible d (joint scale offset ss)))
        (guaranteed d (joint scale offset ss))) (CalibratedSensitivity.meet before (possible d (joint scale offset ss))) := by
  let J := joint scale offset ss
  let after := CalibratedSensitivity.meet before (possible d J)
  have calibrated (x : ℝ) : covers x J ↔ AllReadings scale offset ss x :=
    CoupledGuardedObservations.joint_iff scale offset hs ss (Bool.and_eq_true_iff.mp domain).1 nonempty x
  have encl (y : ℝ) (hy : Post pair scale offset ss y) : covers y after := by
    obtain ⟨x,hp,sensors⟩ := hy
    obtain ⟨physical,delta⟩ := associated y x hp
    exact (CalibratedSensitivity.covers_meet y _ _).mpr
      ⟨bound y physical,possible_sound d J ((calibrated x).mpr sensors) delta⟩
  refine ⟨?_,encl,?_,?_⟩
  · intro y x hp
    obtain ⟨physical,delta⟩ := associated y x hp
    exact CoupledGuardedObservations.domain_sound scale offset ss _ hs domain
      (observation_enclosed d before (bound y physical) delta)
  · intro fitted
    change worldFit prefit before after (guaranteed d J) = "inhabited" at fitted
    by_cases nil : after = []
    · simp [worldFit,nil] at fitted
    by_cases sure : prefit = "inhabited" ∧ CalibratedSensitivity.meet before (guaranteed d J) = before
    · obtain ⟨y,x,pairing⟩ := occupied sure.1
      have path := associated y x pairing
      have hit : covers y (CalibratedSensitivity.meet before (guaranteed d J)) := sure.2.symm ▸ bound y path.1
      have safe := ((CalibratedSensitivity.covers_meet y _ _).mp hit).2
      exact ⟨y,x,pairing,(calibrated x).mp (guaranteed_sound d J safe path.2)⟩
    · simp [worldFit,nil,sure] at fitted
  · intro missing y path
    change worldFit prefit before after (guaranteed d J) = "excluded" at missing
    by_cases nil : after = []
    · have hy := encl y path
      simpa only [nil,covers] using hy
    · unfold worldFit at missing
      rw [if_neg nil] at missing
      split at missing <;> contradiction

theorem world_sound (P : ℝ → Prop) (pair : ℝ → ℝ → Prop) (d : Interval) (scale offset : ℚ)
    (ss : List Sensor) (prefit : String) (before : List Interval) (hs : 0 < scale) (nonempty : ss ≠ [])
    (domain : domainOK scale offset ss (observationCover d before) = true)
    (coherent : PairSound P pair d) (bound : ∀ y, P y → covers y before)
    (occupied : prefit = "inhabited" → ∃ y, P y) :
    Sound pair scale offset ss
      (worldFit prefit before (CalibratedSensitivity.meet before (possible d (joint scale offset ss)))
        (guaranteed d (joint scale offset ss))) (CalibratedSensitivity.meet before (possible d (joint scale offset ss))) :=
  restricted_world_sound P pair d scale offset ss prefit before hs nonempty domain coherent.associated bound
    (fun h => by obtain ⟨y,hy⟩ := occupied h; exact ⟨y,coherent.complete y hy⟩)

theorem empty_world_sound (pair : ℝ → ℝ → Prop) (scale offset : ℚ) (ss : List Sensor)
    (empty : ∀ y x, ¬ pair y x) : Sound pair scale offset ss "excluded" [] := by
  refine ⟨fun y x h => (empty y x h).elim, ?_, by simp, ?_⟩
  · rintro y ⟨x,h,_⟩
    exact (empty y x h).elim
  · rintro _ y ⟨x,h,_⟩
    exact empty y x h

theorem Sound.with_occupied {pair : ℝ → ℝ → Prop} {scale offset : ℚ} {ss : List Sensor} {fit rs}
    (sound : Sound pair scale offset ss fit rs) (occupied : ∃ y, Post pair scale offset ss y) :
    Sound pair scale offset ss "inhabited" rs :=
  ⟨sound.domains,sound.enclosed,fun _ => occupied,by simp⟩

theorem Sound.with_empty {pair : ℝ → ℝ → Prop} {scale offset : ℚ} {ss : List Sensor} {fit rs}
    (sound : Sound pair scale offset ss fit rs) (empty : ∀ y, ¬ Post pair scale offset ss y) :
    Sound pair scale offset ss "excluded" [] :=
  ⟨sound.domains,fun y hy => (empty y hy).elim,by simp,fun _ => empty⟩

theorem Sound.with_enclosure {pair : ℝ → ℝ → Prop} {scale offset : ℚ} {ss : List Sensor} {fit rs narrowed}
    (sound : Sound pair scale offset ss fit rs) (enclosed : ∀ y, Post pair scale offset ss y → covers y narrowed) :
    Sound pair scale offset ss fit narrowed :=
  ⟨sound.domains,enclosed,sound.inhabited,sound.empty⟩

theorem Sound.published {pair : ℝ → ℝ → Prop} {scale offset : ℚ} {ss : List Sensor} {fit rs}
    (h : Sound pair scale offset ss fit rs) {v : ℝ} (actual : Post pair scale offset ss v) :
    (∀ bands, CoupledGuardedObservations.publishedRegions fit rs = some bands → covers v bands) ∧
    (∀ b, CoupledGuardedObservations.publishedHull fit rs = some b → inside b v) := by
  have enclosed := h.enclosed v actual
  by_cases occupied : fit = "inhabited"
  · obtain ⟨b,found,hit⟩ := DissipativeWindowProjection.display_encloses 1 0 (by norm_num) rs v enclosed
    constructor
    · intro other report
      have eq : rs = other := by simpa [CoupledGuardedObservations.publishedRegions,occupied] using report
      exact eq ▸ enclosed
    · intro other report
      have eq : b = other := by simpa [CoupledGuardedObservations.publishedHull,occupied,found] using report
      subst other
      simpa [inside,AffineProjection.inside] using hit
  · simp [CoupledGuardedObservations.publishedRegions,CoupledGuardedObservations.publishedHull,occupied]

theorem roster_sound {ι : Type} (entries : List (ι × View)) (pair : ι → ℝ → ℝ → Prop)
    (scale offset : ℚ) (ss : List Sensor)
    (each : ∀ e ∈ entries, Sound (pair e.1) scale offset ss e.2.fit e.2.regions) :
    Sound (fun y x => ∃ e ∈ entries, pair e.1 y x) scale offset ss
      (rosterFit (entries.map Prod.snd)) (rosterRegions (entries.map Prod.snd)) := by
  let vs := entries.map Prod.snd
  constructor
  · rintro y x ⟨e,he,hp⟩
    exact (each e he).domains y x hp
  · rintro y ⟨x,⟨e,he,hp⟩,obs⟩
    have accepted := (each e he).enclosed y ⟨x,hp,obs⟩
    obtain ⟨b,mem,hit⟩ := (ProxyPrediction.covers_iff y e.2.regions).mp accepted
    rw [rosterRegions,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
    exact ⟨b,List.mem_flatMap.mpr ⟨e.2,List.mem_map.mpr ⟨e,he,rfl⟩,mem⟩,hit⟩
  · intro occupied
    change rosterFit vs = "inhabited" at occupied
    have someFit : vs.any (fun w => w.fit == "inhabited") = true := by
      unfold rosterFit at occupied
      split at occupied
      · assumption
      · split at occupied <;> contradiction
    obtain ⟨row,hm,hf⟩ := List.any_eq_true.mp someFit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    obtain ⟨y,x,hp,obs⟩ := (each e he).inhabited (beq_iff_eq.mp hf)
    exact ⟨y,x,⟨e,he,hp⟩,obs⟩
  · rintro excluded y ⟨x,⟨e,he,hp⟩,obs⟩
    change rosterFit vs = "excluded" at excluded
    have allEmpty : vs.all (fun w => w.fit == "excluded") = true := by
      unfold rosterFit at excluded
      split at excluded
      · contradiction
      · split at excluded
        · assumption
        · contradiction
    have empty := List.all_eq_true.mp allEmpty e.2 (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact (each e he).empty (beq_iff_eq.mp empty) y ⟨x,hp,obs⟩

#print axioms shift_sound
#print axioms age_bounds
#print axioms hit_epoch
#print axioms hit_epoch_at
#print axioms epoch_terminal
#print axioms triggered_enclosed
#print axioms epoch_shift
#print axioms epoch_difference
#print axioms possible_sound
#print axioms observation_enclosed
#print axioms guaranteed_sound
#print axioms world_sound
#print axioms restricted_world_sound
#print axioms empty_world_sound
#print axioms Sound.with_occupied
#print axioms Sound.with_empty
#print axioms Sound.with_enclosure
#print axioms Sound.published
#print axioms roster_sound
end SciCert.UQ.CoupledGuardedEpoch
