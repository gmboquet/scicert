import SciCert.UQ.FirstHitEnvelope
import SciCert.UQ.CoupledSubwindowMean

/-! Closed threshold attainment on a finite absolute-time window. Endpoint
projections enclose the Euler trajectory of the same fitted nuisance assignment.
The full-step error applies continuously between these endpoints. -/
namespace SciCert.UQ.CoupledFirstHit

open Set
open SciCert.Statistics.AffineFeasibility (Fits)
open CoupledHistoryOriginals (World)
open SciCert.Statistics.ContinuousForwardOriginals (Form)
open DissipativeWindowOriginals (Window)
open FirstHitEnvelope (blend fraction line root earliest)

abbrev Band := ℚ × ℚ

structure Row where
  step : Nat
  start : ℚ
  finish : ℚ
  solverError : ℚ
  nominalStart : Band
  nominalEnd : Band
  signedStart : Band
  signedEnd : Band
deriving DecidableEq

def origin {n} (w : World n) (r : Row) : ℚ := w.start+(r.step:ℚ)*w.h

def endpoint {n} (w : World n) (r : Row) (t : ℚ) : Form :=
  w.law.candidate w.h r.step (t-origin w r) w.targetProbe.state

def stepError {n} (w : World n) (r : Row) : ℚ :=
  w.law.scale w.targetProbe.state * w.law.errors w.box w.h (r.step+1)

def signedBand (above : Bool) (threshold radius : ℚ) (b : Band) : Band :=
  if above then (b.1-threshold-radius,b.2-threshold+radius)
  else (threshold-b.2-radius,threshold-b.1+radius)

def Paths {n} (w : World n) (conditioned : Bool) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) : Prop :=
  Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧
    (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y)

def OriginalPaths {n} (w : World n) (conditioned : Bool) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) : Prop :=
  Fits n w.prior z ∧ w.law.Equation ((w.finish-w.start : ℚ) : ℝ) z Y ∧
    (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y)

private theorem dates {n} {w : World n} {win : Window} (ok : CoupledSubwindowMean.admitted w win = true) :
    w.start ≤ win.lower ∧ win.lower < win.upper ∧ win.upper ≤ w.finish ∧
    (w.steps:ℚ)*w.h = w.finish-w.start := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1⟩

theorem window_ordered {n} (w : World n) (win : Window) (ok : CoupledSubwindowMean.admitted w win = true) :
    win.lower < win.upper := (dates ok).2.1

theorem paths_iff_original {n} (w : World n) (win : Window) (ok : CoupledSubwindowMean.admitted w win = true)
    (conditioned : Bool) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) :
    Paths w conditioned z Y ↔ OriginalPaths w conditioned z Y := by
  have time : (w.steps:ℝ)*(w.h:ℝ) = ((w.finish-w.start:ℚ):ℝ) := by exact_mod_cast (dates ok).2.2.2
  simp only [Paths,OriginalPaths,w.law.physical_iff_equation w.h w.steps z Y w.positiveStep,time]

theorem inhabited_iff {n} (w : World n) (conditioned : Bool) :
    (∃ z Y, Paths w conditioned z Y) ↔ ∃ y, w.realizable conditioned y := by
  constructor
  · rintro ⟨z,Y,prior,flow,reads⟩
    refine ⟨_,(w.realizable_iff_original conditioned _).mpr ⟨z,Y,prior,flow,reads,0,?_,rfl⟩⟩
    rw [abs_zero]
    exact_mod_cast w.targetStructuralNonnegative
  · rintro ⟨y,hy⟩
    obtain ⟨z,Y,prior,flow,reads,_⟩ := (w.realizable_iff_original conditioned y).mp hy
    exact ⟨z,Y,prior,flow,reads⟩

def NominalBounds {n} (w : World n) (conditioned : Bool) (rows : List Row) : Prop :=
  ∀ r ∈ rows, ∀ z Y, Paths w conditioned z Y →
    ProxyCalibration.inside r.nominalStart ((endpoint w r r.start).value z) ∧
    ProxyCalibration.inside r.nominalEnd ((endpoint w r r.finish).value z)

private def validRow {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ) (r : Row) : Prop :=
  r.step < w.steps ∧ r.start = max win.lower (origin w r) ∧ r.finish = min win.upper (origin w r+w.h) ∧
  r.start < r.finish ∧ r.solverError = stepError w r ∧
  r.signedStart = signedBand above threshold r.solverError r.nominalStart ∧
  r.signedEnd = signedBand above threshold r.solverError r.nominalEnd

private instance {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ) (r : Row) :
    Decidable (validRow w win above threshold r) := by unfold validRow; infer_instance

private def tiles (hi : ℚ) : ℚ → List Row → Bool
  | _, [] => false
  | lo, r::rs => decide (r.start = lo) && (if rs.isEmpty then decide (r.finish = hi) else tiles hi r.finish rs)

def rowsOK {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ) (rows : List Row) : Bool :=
  rows.all (fun r => decide (validRow w win above threshold r)) && tiles win.upper win.lower rows

private theorem covered (rows : List Row) (lo hi : ℚ) (ok : tiles hi lo rows = true)
    (t : ℝ) (ht : t ∈ Icc (lo:ℝ) (hi:ℝ)) : ∃ r ∈ rows, t ∈ Icc (r.start:ℝ) (r.finish:ℝ) := by
  induction rows generalizing lo with
  | nil => simp [tiles] at ok
  | cons r rs ih =>
    obtain ⟨begin',rest⟩ := Bool.and_eq_true_iff.mp ok
    have start : r.start = lo := of_decide_eq_true begin'
    by_cases h : t ≤ (r.finish:ℝ)
    · exact ⟨r,by simp,by rw [start]; exact ⟨ht.1,h⟩⟩
    · by_cases nil : rs.isEmpty = true
      · have finish : r.finish = hi := by simpa only [if_pos nil,decide_eq_true_eq] using rest
        exact False.elim (h (by simpa only [finish] using ht.2))
      · have next : tiles hi r.finish rs = true := by simpa only [if_neg nil] using rest
        obtain ⟨s,mem,inside⟩ := ih r.finish next ⟨le_of_not_ge h,ht.2⟩
        exact ⟨s,List.mem_cons_of_mem _ mem,inside⟩

def margin (above : Bool) (threshold : ℚ) (y : ℝ) : ℝ :=
  if above then y-(threshold:ℝ) else (threshold:ℝ)-y

/-- The signed physical threshold and the adopted inclusive display guard
select the same state values under the original positive-scale chart. -/
theorem margin_in_display (above : Bool) (scale offset threshold : ℚ)
    (positive : 0 < scale) (state : ℝ) :
    0 ≤ margin above (scale*threshold+offset) state ↔
      (if above then (threshold:ℝ) ≤ (state-(offset:ℝ))/(scale:ℝ)
       else (state-(offset:ℝ))/(scale:ℝ) ≤ (threshold:ℝ)) := by
  have hs : 0 < (scale:ℝ) := by exact_mod_cast positive
  cases above <;>
    simp only [margin,Bool.false_eq_true,if_false,if_true,Rat.cast_add,Rat.cast_mul,
      div_le_iff₀ hs,le_div_iff₀ hs] <;>
    constructor <;> intro h <;> linarith

def value {n} (w : World n) (Y : ℝ → Fin w.states.length → ℝ) (t : ℝ) : ℝ :=
  Y (t-w.start) w.targetProbe.state

/-- Artificial coordinates of a lift cannot be the reported physical state.
For either original nonautonomous or bilinear source, projection carries the
same registered state value at every time and solves its original equation. -/
def SourceTarget {n} (w : World n) : Prop :=
  let T := ((w.finish-w.start : ℚ) : ℝ)
  (w.states.get w.targetProbe.state).name ∈ w.originalStateNames ∧
  (∀ mode : w.originalFormat = CoupledHistoryOriginals.trendFormat, ∃ j : Fin w.physicalStates.length,
    (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name ∧
    ∀ z Y, w.law.Physical w.h w.steps z Y →
      w.trendSource.Equation T z ((w.trendLift mode).project Y) ∧
      ∀ t : ℝ, value w Y t = (w.trendLift mode).project Y (t-w.start) j) ∧
  (∀ mode : w.originalFormat = CoupledHistoryOriginals.bilinearFormat, ∃ j : Fin w.physicalStates.length,
    (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name ∧
    ∀ z Y, w.law.Physical w.h w.steps z Y →
      (w.productCertificate mode).source.Equation T z ((w.productCertificate mode).lift.project Y) ∧
      ∀ t : ℝ, value w Y t = (w.productCertificate mode).lift.project Y (t-w.start) j)

theorem source_target {n} (w : World n) (win : Window) (adopted : CoupledSubwindowMean.admitted w win = true) :
    SourceTarget w := by
  have original := CoupledSubwindowMean.source_means w win adopted
  have checks := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp adopted).2
  have duration : (w.steps:ℝ)*(w.h:ℝ) = ((w.finish-w.start:ℚ):ℝ) := by exact_mod_cast (dates adopted).2.2.2
  refine ⟨original.1,?_,?_⟩
  · intro mode
    have named : ∃ j : Fin w.physicalStates.length,
        (w.trendLift mode).indices (.inl j) = w.targetProbe.state ∧
        (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name := by
      simpa only [dif_pos mode,decide_eq_true_eq] using checks.1
    obtain ⟨j,idx,label⟩ := named
    refine ⟨j,label,?_⟩
    intro z Y flow
    rw [← duration]
    exact ⟨(((w.trendLift mode).physical_iff w.h w.steps z Y w.positiveStep).mp flow).1,
      fun t => by simp only [value,CoupledHistoryForcingTrend.Lift.project,idx]⟩
  · intro mode
    have named : ∃ j : Fin w.physicalStates.length,
        (w.productCertificate mode).lift.indices (.inl j) = w.targetProbe.state ∧
        (w.physicalStates.get j).name = (w.states.get w.targetProbe.state).name := by
      simpa only [dif_pos mode,decide_eq_true_eq] using checks.2
    obtain ⟨j,idx,label⟩ := named
    refine ⟨j,label,?_⟩
    intro z Y flow
    rw [← duration]
    exact ⟨(((w.productCertificate mode).lift.physical_iff w.h w.steps z Y w.positiveStep).mp flow).1,
      fun t => by simp only [value,CoupledHistoryBilinear.Lift.project,idx]⟩

def Hit {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (Y : ℝ → Fin w.states.length → ℝ) (t : ℝ) : Prop :=
  t ∈ Icc (win.lower:ℝ) (win.upper:ℝ) ∧ 0 ≤ margin above threshold (value w Y t)

def FirstHit {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (Y : ℝ → Fin w.states.length → ℝ) (t : ℝ) : Prop :=
  IsLeast {v | Hit w win above threshold Y v} t

def Row.root (r : Row) (upper : Bool) : Option ℚ :=
  if upper then FirstHitEnvelope.root r.start r.finish r.signedStart.2 r.signedEnd.2
  else FirstHitEnvelope.root r.start r.finish r.signedStart.1 r.signedEnd.1

def first (rows : List Row) (upper : Bool) : Option ℚ := earliest (rows.filterMap (Row.root · upper))

private theorem signed_between (above : Bool) (threshold radius : ℚ) (left right : Band)
    (s u v y : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hl : ProxyCalibration.inside left u)
    (hr : ProxyCalibration.inside right v) (near : |y-blend s u v| ≤ (radius:ℝ)) :
    blend s (signedBand above threshold radius left).1 (signedBand above threshold radius right).1 ≤ margin above threshold y ∧
    margin above threshold y ≤ blend s (signedBand above threshold radius left).2 (signedBand above threshold radius right).2 := by
  have lower := FirstHitEnvelope.blend_mono hs hl.1 hr.1
  have upper := FirstHitEnvelope.blend_mono hs hl.2 hr.2
  obtain ⟨neg,pos⟩ := abs_le.mp near
  cases above <;> simp only [signedBand,margin,Bool.false_eq_true,if_false,if_true,Rat.cast_sub,Rat.cast_add] <;>
    dsimp only [blend] at lower upper neg pos ⊢ <;> constructor <;> linarith

private theorem row_near {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (r : Row) (valid : validRow w win above threshold r)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y)
    (t : ℝ) (ht : t ∈ Icc (r.start:ℝ) (r.finish:ℝ)) :
    |value w Y t - ((w.law.nodes w.h r.step w.targetProbe.state).value z +
      (t - (origin w r : ℝ)) * (w.law.derivative w.h r.step w.targetProbe.state).value z)| ≤ (r.solverError : ℝ) := by
  obtain ⟨hk,begin',stop,_,error,_,_⟩ := valid
  let time : ℝ := (origin w r : ℝ)
  have l : time ≤ (r.start:ℝ) := by
    dsimp only [time]
    exact_mod_cast (show origin w r ≤ r.start by rw [begin']; exact le_max_right _ _)
  have h : (r.finish:ℝ) ≤ time+(w.h:ℝ) := by
    dsimp only [time]
    exact_mod_cast (show r.finish ≤ origin w r+w.h by rw [stop]; exact min_le_right _ _)
  have u : t-time ∈ Icc (0:ℝ) (w.h:ℝ) := ⟨sub_nonneg.mpr (l.trans ht.1),by linarith [ht.2]⟩
  have physical := w.law.partial_bound w.box w.h w.h w.steps r.step w.positiveStep.le le_rfl
    w.targetProbe.stable hk z (w.in_box z path.1) Y path.2.1 w.targetProbe.state (t-time) u
  have rel : (r.step:ℝ)*w.h+(t-time) = t-w.start := by dsimp [time,origin]; push_cast; ring
  rw [rel] at physical
  rw [error]
  simpa only [stepError,Rat.cast_mul] using physical

private theorem physical_band {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (r : Row) (valid : validRow w win above threshold r)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y)
    (bounds : ProxyCalibration.inside r.nominalStart ((endpoint w r r.start).value z) ∧
      ProxyCalibration.inside r.nominalEnd ((endpoint w r r.finish).value z))
    (t : ℝ) (ht : t ∈ Icc (r.start:ℝ) (r.finish:ℝ)) :
    line r.start r.finish r.signedStart.1 r.signedEnd.1 t ≤ margin above threshold (value w Y t) ∧
    margin above threshold (value w Y t) ≤ line r.start r.finish r.signedStart.2 r.signedEnd.2 t := by
  have near := row_near w win above threshold conditioned r valid z Y path t ht
  obtain ⟨_,_,_,ordered,_,ls,rs⟩ := valid
  let time : ℝ := (origin w r : ℝ)
  let N := (w.law.nodes w.h r.step w.targetProbe.state).value z
  let D := (w.law.derivative w.h r.step w.targetProbe.state).value z
  change |value w Y t - (N + (t - time) * D)| ≤ (r.solverError : ℝ) at near
  let s := fraction r.start r.finish t
  have interp : blend s ((endpoint w r r.start).value z) ((endpoint w r r.finish).value z) =
      N+(t-time)*D := by
    have d : (r.finish:ℝ)-(r.start:ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast ordered)).ne'
    simp only [endpoint,CoupledHistoryFlow.Law.candidate,CoupledHistoryFlow.addScaled_value,
      Rat.cast_sub,blend,s,fraction,N,D,time]
    field_simp [d] <;> ring
  rw [← interp] at near
  rw [ls,rs]
  exact signed_between above threshold r.solverError _ _ s _ _ _ (FirstHitEnvelope.fraction_mem ordered ht)
    bounds.1 bounds.2 near

def rowEndpoint (r : Row) (right : Bool) : ℚ := if right then r.finish else r.start

/-- One fitted point can meet the guard even when the lower envelope over
all fitted nuisance assignments never reaches it. -/
theorem endpoint_hit {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (rows : List Row) (checked : rowsOK w win above threshold rows = true)
    (r : Row) (member : r ∈ rows) (right : Bool)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y)
    (certain : (r.solverError : ℝ) ≤ margin above threshold ((endpoint w r (rowEndpoint r right)).value z)) :
    Hit w win above threshold Y (rowEndpoint r right) := by
  have valid : validRow w win above threshold r :=
    of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).1) r member)
  have ordered : (r.start:ℝ) ≤ r.finish := by exact_mod_cast valid.2.2.2.1.le
  have inside : (rowEndpoint r right : ℝ) ∈ Icc (r.start:ℝ) (r.finish:ℝ) := by
    cases right
    · exact ⟨le_rfl,ordered⟩
    · exact ⟨ordered,le_rfl⟩
  have start : win.lower ≤ r.start := by rw [valid.2.1]; exact le_max_left _ _
  have stop : r.finish ≤ win.upper := by rw [valid.2.2.1]; exact min_le_left _ _
  have near := row_near w win above threshold conditioned r valid z Y path (rowEndpoint r right) inside
  simp only [endpoint,CoupledHistoryFlow.Law.candidate,CoupledHistoryFlow.addScaled_value,Rat.cast_sub] at certain
  obtain ⟨lo,hi⟩ := abs_le.mp near
  refine ⟨⟨(show (win.lower:ℝ) ≤ r.start by exact_mod_cast start).trans inside.1,
    inside.2.trans (show (r.finish:ℝ) ≤ win.upper by exact_mod_cast stop)⟩,?_⟩
  cases above <;> simp only [margin,Bool.false_eq_true,if_false,if_true] at certain ⊢ <;> linarith

theorem margin_continuous {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ) (conditioned : Bool)
    (adopted : CoupledSubwindowMean.admitted w win = true)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y) :
    ContinuousOn (fun t => margin above threshold (value w Y t)) (Icc (win.lower:ℝ) (win.upper:ℝ)) := by
  let I := Icc (win.lower:ℝ) (win.upper:ℝ)
  have ds := dates adopted
  have lo : (w.start:ℝ) ≤ win.lower := by exact_mod_cast ds.1
  have hi : (win.upper:ℝ) ≤ w.finish := by exact_mod_cast ds.2.2.1
  have duration : (w.steps:ℝ)*(w.h:ℝ) = (w.finish:ℝ)-w.start := by exact_mod_cast ds.2.2.2
  have maps : MapsTo (fun u : ℝ => u-w.start) I (Icc 0 ((w.steps:ℝ)*w.h)) := by
    intro u hu
    rw [duration]
    exact ⟨sub_nonneg.mpr (lo.trans hu.1),sub_le_sub_right (hu.2.trans hi) _⟩
  have c : ContinuousOn (value w Y) I :=
    (path.2.1.continuous w.targetProbe.state).comp (continuous_id.sub continuous_const).continuousOn maps
  cases above
  · exact continuousOn_const.sub c
  · exact c.sub continuousOn_const

/-- Compactness is used only for the true trajectory: a closed threshold hit
has a least time, including tangencies and a hit at the start of the window. -/
theorem least_of_hit {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ) (conditioned : Bool)
    (adopted : CoupledSubwindowMean.admitted w win = true)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y)
    (t : ℝ) (hit : Hit w win above threshold Y t) :
    ∃ u, FirstHit w win above threshold Y u ∧ u ≤ t := by
  let I := Icc (win.lower:ℝ) (win.upper:ℝ)
  have cm := margin_continuous w win above threshold conditioned adopted z Y path
  let positive : Set I := {v | 0 ≤ margin above threshold (value w Y v.1)}
  have closed : IsClosed positive := isClosed_le continuous_const (continuousOn_iff_continuous_restrict.mp cm)
  have start : (⟨t,hit.1⟩ : I) ∈ positive := hit.2
  obtain ⟨v,hv,minimal⟩ := closed.isCompact.exists_isMinOn
    (show positive.Nonempty from ⟨_,start⟩) (continuous_subtype_val.continuousOn : ContinuousOn (fun u : I => u.1) positive)
  have firstHit : FirstHit w win above threshold Y v.1 :=
    ⟨⟨v.2,hv⟩,fun u hu => isMinOn_iff.mp minimal (⟨u,hu.1⟩ : I) hu.2⟩
  exact ⟨v.1,firstHit,firstHit.2 hit⟩

private theorem tile_ends (rows : List Row) (lo hi : ℚ) (ok : tiles hi lo rows = true) :
    ∃ f l, rows.head? = some f ∧ rows.getLast? = some l ∧ f ∈ rows ∧ l ∈ rows ∧ f.start = lo ∧ l.finish = hi := by
  induction rows generalizing lo with
  | nil => simp [tiles] at ok
  | cons f rs ih =>
    obtain ⟨start,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases rs with
    | nil => exact ⟨f,f,rfl,rfl,by simp,by simp,of_decide_eq_true start,by simpa using tail⟩
    | cons g gs =>
      obtain ⟨_,l,_,last,_,member,_,finish⟩ := ih f.finish (by simpa using tail)
      exact ⟨f,l,rfl,by simpa only [List.getLast?_cons_cons] using last,by simp,List.mem_cons_of_mem _ member,
        of_decide_eq_true start,finish⟩

/-- The first and last reported margins use the original fitted endpoint
projections and full-step errors for the same physical trajectory. -/
theorem endpoint_margins {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (rows : List Row) (checked : rowsOK w win above threshold rows = true)
    (projections : NominalBounds w conditioned rows) :
    ∃ f l, rows.head? = some f ∧ rows.getLast? = some l ∧ ∀ z Y, Paths w conditioned z Y →
      ProxyCalibration.inside f.signedStart (margin above threshold (value w Y win.lower)) ∧
      ProxyCalibration.inside l.signedEnd (margin above threshold (value w Y win.upper)) := by
  obtain ⟨all,tilesOk⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨f,l,head,last,hf,hl,start,finish⟩ := tile_ends rows _ _ tilesOk
  refine ⟨f,l,head,last,?_⟩
  intro z Y path
  have valid (r : Row) (mem : r ∈ rows) : validRow w win above threshold r :=
    of_decide_eq_true (List.all_eq_true.mp all r mem)
  have eval (r : Row) (mem : r ∈ rows) := physical_band w win above threshold conditioned r
    (valid r mem) z Y path (projections r mem z Y path)
  have fwd (r : Row) (mem : r ∈ rows) : (r.start:ℝ) < r.finish := by
    exact_mod_cast (valid r mem).2.2.2.1
  have fst := eval f hf f.start ⟨le_rfl,(fwd f hf).le⟩
  have lst := eval l hl l.finish ⟨(fwd l hl).le,le_rfl⟩
  rw [← start,← finish]
  exact ⟨by simpa [FirstHitEnvelope.line,FirstHitEnvelope.fraction,FirstHitEnvelope.blend,ProxyCalibration.inside] using fst,
    by simpa [FirstHitEnvelope.line,FirstHitEnvelope.fraction,FirstHitEnvelope.blend,ProxyCalibration.inside,
      (sub_pos.mpr (fwd l hl)).ne'] using lst⟩

structure WorldSound {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (rows : List Row) : Prop where
  noHit : first rows true = none → ∀ z Y, Paths w conditioned z Y → ∀ t, ¬Hit w win above threshold Y t
  noEarlier : ∀ lo, first rows true = some lo → ∀ z Y, Paths w conditioned z Y →
    ∀ t, Hit w win above threshold Y t → (lo:ℝ) ≤ t
  hitBy : ∀ hi, first rows false = some hi → ∀ z Y, Paths w conditioned z Y →
    ∃ t, FirstHit w win above threshold Y t ∧ t ≤ (hi:ℝ)
  leastOfHit : ∀ z Y, Paths w conditioned z Y → ∀ t, Hit w win above threshold Y t →
    ∃ u, FirstHit w win above threshold Y u ∧ u ≤ t

theorem world_sound {n} (w : World n) (win : Window) (above : Bool) (threshold : ℚ)
    (conditioned : Bool) (rows : List Row) (adopted : CoupledSubwindowMean.admitted w win = true)
    (checked : rowsOK w win above threshold rows = true) (projections : NominalBounds w conditioned rows) :
    WorldSound w win above threshold conditioned rows := by
  obtain ⟨all,tilesOk⟩ := Bool.and_eq_true_iff.mp checked
  have valid (r : Row) (mem : r ∈ rows) : validRow w win above threshold r :=
    of_decide_eq_true (List.all_eq_true.mp all r mem)
  have source (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (path : Paths w conditioned z Y)
      (t : ℝ) (hit : Hit w win above threshold Y t) :
      ∃ v ∈ rows.filterMap (Row.root · true), (v:ℝ) ≤ t := by
    obtain ⟨r,mem,ht⟩ := covered rows _ _ tilesOk t hit.1
    have vr := valid r mem
    have upper := (physical_band w win above threshold conditioned r vr z Y path
      (projections r mem z Y path) t ht).2
    have pred := hit.2.trans upper
    have ordered := vr.2.2.2.1
    cases h : r.root true with
    | none => exact False.elim ((not_lt_of_ge pred) (FirstHitEnvelope.root_none ordered h ht))
    | some v => exact ⟨v,List.mem_filterMap.mpr ⟨r,mem,h⟩,(FirstHitEnvelope.root_spec ordered h).2.2 t ht pred⟩
  refine ⟨?_,?_,?_,least_of_hit w win above threshold conditioned adopted⟩
  · intro missing z Y path t hit
    obtain ⟨v,mem,_⟩ := source z Y path t hit
    rw [FirstHitEnvelope.earliest_none missing] at mem
    simp at mem
  · intro lo earliest' z Y path t hit
    obtain ⟨v,mem,prior⟩ := source z Y path t hit
    have lower := (FirstHitEnvelope.earliest_spec earliest').2 v mem
    exact (show (lo:ℝ) ≤ v by exact_mod_cast lower).trans prior
  · intro hi earliest' z Y path
    obtain ⟨r,mem,rootEq⟩ := List.mem_filterMap.mp (FirstHitEnvelope.earliest_spec earliest').1
    have vr := valid r mem
    have spec := FirstHitEnvelope.root_spec vr.2.2.2.1
      (show root r.start r.finish r.signedStart.1 r.signedEnd.1 = some hi from rootEq)
    have bounds := physical_band w win above threshold conditioned r vr z Y path
      (projections r mem z Y path) hi spec.1
    have left : win.lower ≤ r.start := by rw [vr.2.1]; exact le_max_left _ _
    have right : r.finish ≤ win.upper := by rw [vr.2.2.1]; exact min_le_left _ _
    have inWindow : (hi:ℝ) ∈ Icc (win.lower:ℝ) (win.upper:ℝ) :=
      ⟨(show (win.lower:ℝ) ≤ r.start by exact_mod_cast left).trans spec.1.1,
       spec.1.2.trans (show (r.finish:ℝ) ≤ win.upper by exact_mod_cast right)⟩
    exact least_of_hit w win above threshold conditioned adopted z Y path hi ⟨inWindow,spec.2.1.trans bounds.1⟩

#print axioms margin_in_display
#print axioms source_target
#print axioms paths_iff_original
#print axioms inhabited_iff
#print axioms least_of_hit
#print axioms endpoint_margins
#print axioms endpoint_hit
#print axioms world_sound
end SciCert.UQ.CoupledFirstHit
