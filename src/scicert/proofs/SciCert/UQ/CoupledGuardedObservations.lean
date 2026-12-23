import SciCert.UQ.CoupledGuardedOriginals
import SciCert.UQ.CalibratedSensitivity
import SciCert.UQ.ProxyPrediction

/-! Original terminal observations constrain one display-coordinate terminal
value. A transfer's input and output use canonical units internally. Only
the display-coordinate inverse is intersected with the guarded branches. -/
namespace SciCert.UQ.CoupledGuardedObservations

open SciCert.Statistics
open AffineProjection (Interval covers normalize)
open ProxyCalibrationOriginals (Transfer segmentsOf)

structure Sensor where
  name : String
  readingPin : String
  calibrationPin : String
  transfer : Transfer
  readingBand : Interval
  ordered : readingBand.1 ≤ readingBand.2

private def displayBand (scale offset : ℚ) (b : Interval) : Interval :=
  ((b.1-offset)/scale,(b.2-offset)/scale)

private def displayBands (scale offset : ℚ) (bs : List Interval) : List Interval :=
  normalize (bs.map (displayBand scale offset))

private theorem display_iff (scale offset : ℚ) (hs : 0 < scale) (bs : List Interval) (v : ℝ) :
    covers v (displayBands scale offset bs) ↔
      ProxyCalibration.covers bs ((scale : ℝ)*v+offset) := by
  have pos : (0 : ℝ) < scale := by exact_mod_cast hs
  have chart (b : Interval) : ProxyCalibration.inside (displayBand scale offset b) v ↔
      ProxyCalibration.inside b ((scale : ℝ)*v+offset) := by
    simp only [displayBand, ProxyCalibration.inside, Rat.cast_div, Rat.cast_sub,
      div_le_iff₀ pos, le_div_iff₀ pos]
    constructor <;> rintro ⟨l,u⟩ <;> constructor <;> nlinarith only [l,u]
  rw [displayBands,AffineProjection.covers_normalize,ProxyPrediction.covers_iff]
  constructor
  · rintro ⟨a,ha,hit⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,hb,(chart b).mp hit⟩
  · rintro ⟨b,hb,hit⟩
    exact ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,(chart b).mpr hit⟩

/-- Original instrument meaning, including all intermediate signals of a
registered staged transfer and its one terminal output discrepancy. -/
def accepts (scale offset : ℚ) (s : Sensor) (v : ℝ) : Prop :=
  ∃ y : ℝ, s.transfer.originalGraph ((scale : ℝ)*v+offset) y ∧
    ∃ measured : ℝ, ProxyCalibration.inside s.readingBand measured ∧
      |y-measured| ≤ (s.transfer.discrepancy : ℝ)

private def inverseFor (scale offset : ℚ) (t : Transfer) (b : Interval) : List Interval :=
  displayBands scale offset (ProxyCalibration.inverseCurve (segmentsOf t.knots)
    (ProxyCalibration.widen b t.discrepancy))

def inverse (scale offset : ℚ) (s : Sensor) : List Interval :=
  inverseFor scale offset s.transfer s.readingBand

theorem inverse_iff (scale offset : ℚ) (s : Sensor) (hs : 0 < scale) (v : ℝ) :
    covers v (inverse scale offset s) ↔ accepts scale offset s v := by
  let x := (scale : ℝ)*v+offset
  rw [inverse,inverseFor,display_iff scale offset hs,ProxyCalibration.curve_inverse_iff s.transfer.validSegments]
  constructor
  · rintro ⟨seg,mem,hx,hy⟩
    exact ⟨seg.value x,(s.transfer.graph_iff_original x _).mp ⟨seg,mem,hx,rfl⟩,
      (ProxyPrediction.widen_iff _ _ s.ordered s.transfer.nonnegative _).mp hy⟩
  · rintro ⟨y,graph,measured,hit,err⟩
    obtain ⟨seg,mem,hx,eq⟩ := (s.transfer.graph_iff_original x y).mpr graph
    refine ⟨seg,mem,hx,(ProxyPrediction.widen_iff _ _ s.ordered s.transfer.nonnegative _).mpr ?_⟩
    exact ⟨measured,hit,eq.symm ▸ err⟩

private def inputSegments (s : Sensor) : List Interval :=
  (segmentsOf s.transfer.knots).map fun seg => (seg.x0,seg.x1)

/-- A single full support is reported only when the union of the actual
segment domains is that entire closed interval. -/
def domain (scale offset : ℚ) (s : Sensor) : Option Interval :=
  match displayBands scale offset (inputSegments s) with
  | [b] => some b
  | _ => none

theorem domain_graph (scale offset : ℚ) (s : Sensor) (hs : 0 < scale) {b : Interval}
    (computed : domain scale offset s = some b) (v : ℝ) :
    ProxyCalibration.inside b v ↔ ∃ y, s.transfer.originalGraph ((scale : ℝ)*v+offset) y := by
  have eq : displayBands scale offset (inputSegments s) = [b] := by
    cases h : displayBands scale offset (inputSegments s) with
    | nil => simp [domain,h] at computed
    | cons a rest =>
      cases rest with
      | nil => simpa [domain,h] using congrArg Option.toList computed
      | cons a' rest => simp [domain,h] at computed
  have lookup := display_iff scale offset hs (inputSegments s) v
  rw [eq] at lookup
  have full : ProxyCalibration.inside b v ↔ ProxyCalibration.covers (inputSegments s) ((scale : ℝ)*v+offset) := by
    simpa [covers,AffineProjection.inside,ProxyCalibration.inside] using lookup
  rw [full]
  constructor
  · rintro ⟨i,hi,inside⟩
    obtain ⟨seg,hm,rfl⟩ := List.mem_map.mp hi
    exact ⟨_,(s.transfer.graph_iff_original _ _).mp ⟨seg,hm,inside,rfl⟩⟩
  · rintro ⟨y,graph⟩
    obtain ⟨seg,hm,inside,_⟩ := (s.transfer.graph_iff_original _ y).mpr graph
    exact ⟨_,List.mem_map.mpr ⟨seg,hm,rfl⟩,inside⟩

def members (ss : List Sensor) (pin : String) : List Sensor :=
  ss.filter fun s => s.calibrationPin == pin

private def pins : List Sensor → List String
  | [] => []
  | s :: ss => let tail := pins ss
               if s.calibrationPin ∈ tail then tail else s.calibrationPin :: tail

def groups (ss : List Sensor) : List String := pins ss

private theorem pin_mem (ss : List Sensor) (pin : String) :
    pin ∈ groups ss ↔ ∃ s ∈ ss, s.calibrationPin = pin := by
  change pin ∈ pins ss ↔ _
  induction ss with
  | nil => simp [pins]
  | cons a ss ih =>
    simp only [pins]
    split
    · rename_i h
      constructor
      · intro m
        obtain ⟨s,hs,hp⟩ := ih.mp m
        exact ⟨s,List.mem_cons_of_mem _ hs,hp⟩
      · rintro ⟨s,hm,hp⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hp ▸ h
        · exact ih.mpr ⟨s,hm,hp⟩
    · simp only [List.mem_cons,ih]
      constructor
      · rintro (rfl | ⟨s,hs,hp⟩)
        · exact ⟨a,Or.inl rfl,rfl⟩
        · exact ⟨s,Or.inr hs,hp⟩
      · rintro ⟨s,(rfl | m),hp⟩
        · exact Or.inl hp.symm
        · exact Or.inr ⟨s,m,hp⟩

private theorem member_iff {ss : List Sensor} {pin : String} {s : Sensor} :
    s ∈ members ss pin ↔ s ∈ ss ∧ s.calibrationPin = pin := by simp [members]

def aligned (ss : List Sensor) : Bool :=
  ss.all fun a => ss.all fun b => decide (a.calibrationPin = b.calibrationPin →
    a.transfer.knots = b.transfer.knots ∧ a.transfer.discrepancy = b.transfer.discrepancy)

private theorem same_transfer {ss : List Sensor} (ok : aligned ss = true) {pin : String} {a b : Sensor}
    (ha : a ∈ members ss pin) (hb : b ∈ members ss pin) :
    (∀ x y, a.transfer.originalGraph x y ↔ b.transfer.originalGraph x y) ∧
      a.transfer.discrepancy = b.transfer.discrepancy := by
  obtain ⟨ma,pa⟩ := member_iff.mp ha
  obtain ⟨mb,pb⟩ := member_iff.mp hb
  have ⟨knots,err⟩ := (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp ok a ma) b mb)) (pa.trans pb.symm)
  refine ⟨?_,err⟩
  intro x y
  rw [← a.transfer.graph_iff_original,← b.transfer.graph_iff_original,knots]

private def tighten (initial : Interval) : List Sensor → Interval
  | [] => initial
  | s :: rest => tighten (max initial.1 s.readingBand.1,min initial.2 s.readingBand.2) rest

private theorem tighten_iff (b : Interval) (ss : List Sensor) (x : ℝ) :
    ProxyCalibration.inside (tighten b ss) x ↔
    ProxyCalibration.inside b x ∧ ∀ s ∈ ss, ProxyCalibration.inside s.readingBand x := by
  induction ss generalizing b with
  | nil => simp [tighten]
  | cons s ss ih =>
    rw [tighten,ih]
    simp only [ProxyCalibration.inside,Rat.cast_max,Rat.cast_min,max_le_iff,le_min_iff,List.forall_mem_cons]
    tauto

def readingBounds : List Sensor → Option Interval
  | [] => none
  | s :: ss => let b := tighten s.readingBand ss
               if b.1 ≤ b.2 then some b else none

theorem reading_bounds_iff (ss : List Sensor) (ne : ss ≠ []) (m : ℝ) :
    (∃ b, readingBounds ss = some b ∧ ProxyCalibration.inside b m) ↔
      ∀ s ∈ ss, ProxyCalibration.inside s.readingBand m := by
  cases ss with
  | nil => contradiction
  | cons s tail =>
    have eq := tighten_iff s.readingBand tail m
    simp only [List.forall_mem_cons]
    rw [← eq]
    dsimp only [readingBounds]
    split
    · simp
    · rename_i unordered
      constructor
      · rintro ⟨b,h,_⟩
        contradiction
      · intro h
        exact False.elim (unordered (by exact_mod_cast h.1.trans h.2))

private theorem reading_bounds_ordered {ss : List Sensor} {b : Interval}
    (found : readingBounds ss = some b) : b.1 ≤ b.2 := by
  cases ss with
  | nil => contradiction
  | cons s rest =>
    dsimp only [readingBounds] at found
    split at found
    · rename_i h
      cases found
      exact h
    · contradiction

/-- Replicates tied to the same original transfer at the same instant share
both the nominal transfer output and its discrepancy-adjusted true reading. -/
def GroupAccepts (scale offset : ℚ) (ss : List Sensor) (pin : String) (v : ℝ) : Prop :=
  ∃ y measured : ℝ, ∀ s ∈ members ss pin,
    s.transfer.originalGraph ((scale : ℝ)*v+offset) y ∧
    |y-measured| ≤ (s.transfer.discrepancy : ℝ) ∧ ProxyCalibration.inside s.readingBand measured

def groupInverse (scale offset : ℚ) (ss : List Sensor) (pin : String) : List Interval :=
  match members ss pin, readingBounds (members ss pin) with
  | s :: _, some b => inverseFor scale offset s.transfer b
  | _,_ => []

theorem group_iff (scale offset : ℚ) (hs : 0 < scale) (ss : List Sensor)
    (ok : aligned ss = true) (pin : String) (registered : pin ∈ groups ss) (v : ℝ) :
    covers v (groupInverse scale offset ss pin) ↔ GroupAccepts scale offset ss pin v := by
  obtain ⟨head,hm,hp⟩ := (pin_mem ss pin).mp registered
  have selected := member_iff.mpr (show head ∈ ss ∧ head.calibrationPin = pin from ⟨hm,hp⟩)
  have ne : members ss pin ≠ [] := fun h => by simpa [h] using selected
  cases roster : members ss pin with
  | nil => exact (ne roster).elim
  | cons s rest =>
    have rep : s ∈ members ss pin := by simp [roster]
    cases raw : readingBounds (members ss pin) with
    | none =>
      have miss : groupInverse scale offset ss pin = [] := by
        unfold groupInverse
        rw [raw,roster]
      rw [miss]
      constructor
      · exact False.elim
      · rintro ⟨y,m,all⟩
        obtain ⟨b,hb,_⟩ := (reading_bounds_iff _ ne m).mpr (fun j hj => (all j hj).2.2)
        simp [raw] at hb
    | some b =>
      let common : Sensor := ⟨s.name,s.readingPin,s.calibrationPin,s.transfer,b,reading_bounds_ordered raw⟩
      have same : groupInverse scale offset ss pin = inverse scale offset common := by
        unfold groupInverse
        rw [raw,roster] <;> rfl
      rw [same,inverse_iff _ _ _ hs]
      constructor
      · rintro ⟨y,graph,m,inside,err⟩
        refine ⟨y,m,?_⟩
        intro j hj
        have eq := same_transfer ok rep hj
        exact ⟨(eq.1 _ _).mp graph,by simpa only [← eq.2] using err,
          (reading_bounds_iff _ ne m).mp ⟨b,raw,inside⟩ j hj⟩
      · rintro ⟨y,m,all⟩
        obtain ⟨x,found,hit⟩ := (reading_bounds_iff _ ne m).mpr (fun j hj => (all j hj).2.2)
        have xb : x = b := Option.some.inj (found.symm.trans raw)
        subst x
        exact ⟨y,(all s rep).1,m,hit,(all s rep).2.1⟩

def AllReadings (scale offset : ℚ) (ss : List Sensor) (v : ℝ) : Prop :=
  ∀ pin ∈ groups ss, GroupAccepts scale offset ss pin v

def domainOK (scale offset : ℚ) (ss : List Sensor) (before : List Interval) : Bool :=
  aligned ss && ss.all fun s => match domain scale offset s with
    | none => false
    | some d => before.all fun b => decide (d.1 ≤ b.1 ∧ b.2 ≤ d.2)

theorem domain_sound (scale offset : ℚ) (ss : List Sensor) (before : List Interval)
    (hs : 0 < scale) (ok : domainOK scale offset ss before = true) {v : ℝ} (hit : covers v before)
    (s : Sensor) (selected : s ∈ ss) : ∃ y, s.transfer.originalGraph ((scale : ℝ)*v+offset) y := by
  obtain ⟨b,hb,lo,hi⟩ := (ProxyPrediction.covers_iff v before).mp hit
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 s selected
  cases hd : domain scale offset s with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h
    have bounds : d.1 ≤ b.1 ∧ b.2 ≤ d.2 := of_decide_eq_true (List.all_eq_true.mp h b hb)
    exact (domain_graph scale offset s hs hd v).mp
      ⟨(show (d.1:ℝ) ≤ b.1 by exact_mod_cast bounds.1).trans lo,
       hi.trans (show (b.2:ℝ) ≤ d.2 by exact_mod_cast bounds.2)⟩

private def intersectGroups (scale offset : ℚ) (ss : List Sensor) :
    List String → List Interval → List Interval
  | [], before => before
  | pin :: rest, before => intersectGroups scale offset ss rest
      (CalibratedSensitivity.meet before (groupInverse scale offset ss pin))

private theorem intersects_iff (scale offset : ℚ) (ss : List Sensor) (ps : List String)
    (before : List Interval) (v : ℝ) :
    covers v (intersectGroups scale offset ss ps before) ↔
      covers v before ∧ ∀ pin ∈ ps, covers v (groupInverse scale offset ss pin) := by
  induction ps generalizing before with
  | nil => simp [intersectGroups]
  | cons p rest ih =>
    rw [intersectGroups,ih,CalibratedSensitivity.covers_meet]
    simp only [List.forall_mem_cons]
    tauto

def filtered (scale offset : ℚ) (ss : List Sensor) (before : List Interval) : List Interval :=
  intersectGroups scale offset ss (groups ss) before

theorem filtered_iff (scale offset : ℚ) (hs : 0 < scale) (ss : List Sensor)
    (ok : aligned ss = true) (before : List Interval) (v : ℝ) :
    covers v (filtered scale offset ss before) ↔ covers v before ∧ AllReadings scale offset ss v := by
  rw [filtered,intersects_iff]
  apply and_congr_right
  intro _
  exact forall_congr' fun pin => forall_congr' fun mem => group_iff scale offset hs ss ok pin mem v

def joint (scale offset : ℚ) (ss : List Sensor) : List Interval :=
  match groups ss with
  | [] => []
  | p :: ps => intersectGroups scale offset ss ps (groupInverse scale offset ss p)

theorem joint_iff (scale offset : ℚ) (hs : 0 < scale) (ss : List Sensor)
    (ok : aligned ss = true) (nonempty : ss ≠ []) (v : ℝ) :
    covers v (joint scale offset ss) ↔ AllReadings scale offset ss v := by
  have all : (∀ pin ∈ groups ss, covers v (groupInverse scale offset ss pin)) ↔ AllReadings scale offset ss v :=
    forall_congr' fun pin => forall_congr' fun mem => group_iff scale offset hs ss ok pin mem v
  rw [← all]
  cases h : groups ss with
  | nil =>
    cases ss with
    | nil => contradiction
    | cons s rest =>
      have m := (pin_mem (s::rest) s.calibrationPin).mpr ⟨s,by simp,rfl⟩
      simp [h] at m
  | cons p ps => simp only [joint,h,intersects_iff,List.forall_mem_cons]

def worldFit (prefit : String) (before after : List Interval) : String :=
  if after = [] then "excluded" else if prefit = "inhabited" ∧ before = after then "inhabited" else "unresolved"

/-- P describes the original fitted path and its guarded terminal. Every
postfit instrument in the roster is applied to this same value. -/
def Post (P : ℝ → Prop) (scale offset : ℚ) (ss : List Sensor) (v : ℝ) : Prop :=
  P v ∧ AllReadings scale offset ss v

structure WorldSound (P : ℝ → Prop) (scale offset : ℚ) (ss : List Sensor) (fit : String)
    (rs : List Interval) : Prop where
  domains : ∀ v, P v → ∀ s ∈ ss, ∃ y, s.transfer.originalGraph ((scale : ℝ)*v+offset) y
  enclosed : ∀ v, Post P scale offset ss v → covers v rs
  inhabited : fit = "inhabited" → ∃ v, Post P scale offset ss v
  empty : fit = "excluded" → ∀ v, ¬ Post P scale offset ss v

theorem world_sound (P : ℝ → Prop) (scale offset : ℚ) (ss : List Sensor) (prefit : String)
    (before : List Interval) (hs : 0 < scale) (coverage : domainOK scale offset ss before = true)
    (bound : ∀ v, P v → covers v before) (inh : prefit = "inhabited" → ∃ v, P v) :
    WorldSound P scale offset ss
      (worldFit prefit before (filtered scale offset ss before)) (filtered scale offset ss before) := by
  let after := filtered scale offset ss before
  have encl (v : ℝ) (h : Post P scale offset ss v) : covers v after :=
    (filtered_iff scale offset hs ss (Bool.and_eq_true_iff.mp coverage).1 before v).mpr ⟨bound v h.1,h.2⟩
  refine ⟨fun v hv => domain_sound scale offset ss before hs coverage (bound v hv),encl,?_,?_⟩
  · intro occupied
    change worldFit prefit before after = "inhabited" at occupied
    by_cases nil : after = []
    · simp [worldFit,nil] at occupied
    by_cases preserved : prefit = "inhabited" ∧ before = after
    · obtain ⟨v,h⟩ := inh preserved.1
      have hy : covers v after := preserved.2 ▸ bound v h
      exact ⟨v,h,((filtered_iff scale offset hs ss (Bool.and_eq_true_iff.mp coverage).1 before v).mp hy).2⟩
    · simp [worldFit,nil,preserved] at occupied
  · intro excluded v h
    change worldFit prefit before after = "excluded" at excluded
    by_cases nil : after = []
    · have hy := encl v h
      rw [nil] at hy
      exact hy
    · unfold worldFit at excluded
      rw [if_neg nil] at excluded
      split at excluded <;> contradiction

structure View where
  fit : String
  regions : List Interval
  deriving DecidableEq

def rosterFit (vs : List View) : String :=
  if vs.any (fun w => w.fit == "inhabited") then "inhabited"
  else if vs.all (fun w => w.fit == "excluded") then "excluded" else "unresolved"

/-- Includes surviving regions from unresolved histories even when a
different history establishes nonempty support for the published union. -/
def rosterRegions (vs : List View) : List Interval := normalize (vs.flatMap View.regions)

def publishedRegions (fit : String) (rs : List Interval) : Option (List Interval) :=
  if fit = "inhabited" then some rs else none

def publishedHull (fit : String) (rs : List Interval) : Option Interval :=
  if fit = "inhabited" then DissipativeWindowProjection.displayHull 1 0 rs else none

theorem WorldSound.published {P : ℝ → Prop} {scale offset : ℚ} {ss : List Sensor} {fit rs}
    (h : WorldSound P scale offset ss fit rs) {v : ℝ} (possible : Post P scale offset ss v) :
    (∀ regions, publishedRegions fit rs = some regions → covers v regions) ∧
    (∀ hull, publishedHull fit rs = some hull → ProxyCalibration.inside hull v) := by
  have inside := h.enclosed v possible
  by_cases occ : fit = "inhabited"
  · obtain ⟨b,hb,mem⟩ := DissipativeWindowProjection.display_encloses 1 0 (by norm_num) rs v inside
    constructor
    · intro regions eq
      have found : rs = regions := by simpa [publishedRegions,occ] using eq
      exact found ▸ inside
    · intro hull eq
      have found : b = hull := by simpa [publishedHull,occ,hb] using eq
      subst hull
      simpa [AffineProjection.inside,ProxyCalibration.inside] using mem
  · simp [publishedRegions,publishedHull,occ]

private theorem pool_mem (vs : List View) (w : View) (mem : w ∈ vs) (v : ℝ)
    (inside : covers v w.regions) : covers v (rosterRegions vs) := by
  rw [rosterRegions,AffineProjection.covers_normalize]
  obtain ⟨b,hb,hit⟩ := (ProxyPrediction.covers_iff v _).mp inside
  exact (ProxyPrediction.covers_iff v _).mpr ⟨b,List.mem_flatMap.mpr ⟨w,mem,hb⟩,hit⟩

theorem roster_sound {ι : Type} (entries : List (ι × View)) (P : ι → ℝ → Prop)
    (scale offset : ℚ) (ss : List Sensor)
    (each : ∀ e ∈ entries, WorldSound (P e.1) scale offset ss e.2.fit e.2.regions) :
    WorldSound (fun v => ∃ e ∈ entries, P e.1 v) scale offset ss
      (rosterFit (entries.map Prod.snd)) (rosterRegions (entries.map Prod.snd)) := by
  let vs := entries.map Prod.snd
  constructor
  · rintro v ⟨e,he,hv⟩
    exact (each e he).domains v hv
  · rintro v ⟨⟨e,he,hv⟩,sensors⟩
    exact pool_mem vs e.2 (List.mem_map.mpr ⟨e,he,rfl⟩) v ((each e he).enclosed v ⟨hv,sensors⟩)
  · intro inhabited
    change rosterFit vs = "inhabited" at inhabited
    have existsFit : vs.any (fun w => w.fit == "inhabited") = true := by
      unfold rosterFit at inhabited
      split at inhabited
      · assumption
      · split at inhabited <;> contradiction
    obtain ⟨row,member,occupied⟩ := List.any_eq_true.mp existsFit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp member
    obtain ⟨v,hv,accepted⟩ := (each e he).inhabited (beq_iff_eq.mp occupied)
    exact ⟨v,⟨e,he,hv⟩,accepted⟩
  · intro excluded v
    rintro ⟨⟨e,he,hv⟩,accepted⟩
    change rosterFit vs = "excluded" at excluded
    have allEmpty : vs.all (fun w => w.fit == "excluded") = true := by
      unfold rosterFit at excluded
      split at excluded
      · contradiction
      · split at excluded
        · assumption
        · contradiction
    have empty := List.all_eq_true.mp allEmpty e.2 (List.mem_map.mpr ⟨e,he,rfl⟩)
    exact (each e he).empty (beq_iff_eq.mp empty) v ⟨hv,accepted⟩

#print axioms inverse_iff
#print axioms domain_graph
#print axioms domain_sound
#print axioms reading_bounds_iff
#print axioms group_iff
#print axioms filtered_iff
#print axioms joint_iff
#print axioms world_sound
#print axioms WorldSound.published
#print axioms roster_sound
end SciCert.UQ.CoupledGuardedObservations
