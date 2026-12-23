import SciCert.UQ.StratigraphicReadingUpdate
import SciCert.UQ.CalibratedProjection
import SciCert.UQ.ProxyPrediction

/-! Closed support is checked on the actual dated half-planes, including
null regions. Exclusion uses an outer relaxation. A robust witness accepts
every signal allowed by the original pointwise sensor enclosures. -/
namespace SciCert.UQ.StratigraphicClosedReadingSupport

open SciCert.Statistics.AffineFeasibility (Row Fits coeff entry PointOK point_sound)
open SciCert.Statistics.AffineProjection (covers covers_normalize normalize)
open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor)
open ProxyCalibration (Segment inside optionalInside inverseSegment)
open StratigraphicPosteriorOriginals (Reconstruction WorldId)
open StratigraphicReadingUpdate (Replay roster)
open scoped BigOperators

private def row (f : Form) : Row := ⟨[-f.first,-f.second],f.base⟩

private def rowOrder (a b : Form) : Bool :=
  decide (-a.first < -b.first ∨ a.first = b.first ∧
    (-a.second < -b.second ∨ a.second = b.second ∧ a.base ≤ b.base))

def prior (r : Region) : List Row := (r.rows.mergeSort rowOrder).map row

theorem prior_fits (r : Region) (x : Fin 2 → ℝ) : Fits 2 (prior r) x ↔ x ∈ domain r.rows := by
  have one (f : Form) : (∑ j : Fin 2, (coeff (row f) j : ℝ) * x j) ≤ ((row f).bound : ℝ) ↔
      0 ≤ f.realValue x := by
    simp [row,coeff,Fin.sum_univ_two,Form.realValue] <;> constructor <;> intro h <;> linarith
  have permutation := List.mergeSort_perm r.rows rowOrder
  rw [AffineRegionBounds.mem_domain]
  constructor
  · intro checked f member
    have present : row f ∈ prior r :=
      List.mem_map.mpr ⟨f,permutation.mem_iff.mpr member,rfl⟩
    obtain ⟨i,equal⟩ := List.mem_iff_get.mp present
    have accepted := checked i
    rw [equal] at accepted
    exact (one f).mp accepted
  · intro checked i
    obtain ⟨f,member,equal⟩ := List.mem_map.mp (List.get_mem (prior r) i)
    rw [← equal]
    exact (one f).mpr (checked f (permutation.mem_iff.mp member))

def segments (s : Sensor) : List Segment := ProxyCalibrationOriginals.segmentsOf s.knots

def valid (s : Sensor) : Bool :=
  (decide (2 ≤ s.knots.length) && decide (0 ≤ s.response.radius ∧ 0 ≤ s.discrepancy)) &&
    (segments s).all (fun t => decide (t.x0 < t.x1))

private def overlap (s : Sensor) (p : ℚ) (t : Segment) : Band :=
  (max (p-s.response.radius) t.x0,min (p+s.response.radius) t.x1)

def contracted (s : Sensor) : Band := (s.reading.1+s.discrepancy,s.reading.2-s.discrepancy)

theorem valid_segments {s : Sensor} (wellFormed : valid s = true) :
    ∀ t ∈ segments s, t.x0 < t.x1 := fun t used =>
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp wellFormed).2 t used)

private def entireBranch (s : Sensor) (p : ℚ) (t : Segment) : Bool :=
  let span := overlap s p t
  if span.2 < span.1 then true
  else match inverseSegment t (contracted s) with
    | none => false
    | some band => decide (band.1 ≤ span.1 ∧ span.2 ≤ band.2)

private def nominal (s : Sensor) (p : List ℚ) : ℚ :=
  s.response.nominal.eval (entry p 0,entry p 1)

private def assignment (p : List ℚ) (i : Fin 2) : ℝ := entry p i

private theorem nominal_eq (s : Sensor) (p : List ℚ) :
    (nominal s p : ℝ) = s.response.nominal.realValue (assignment p) := by
  simp [nominal,assignment,Form.eval,Form.realValue,Rat.cast_add,Rat.cast_mul]

private def robust (s : Sensor) (p : List ℚ) : Bool :=
  let center := nominal s p
  (segments s).any (fun t => decide (t.x0 ≤ center ∧ center ≤ t.x1)) &&
    (segments s).all (entireBranch s center)

private theorem robust_sound {s : Sensor} {p : List ℚ} (wellFormed : valid s = true) (checked : robust s p = true) :
    (∃ reading, s.Realizes (assignment p) reading) ∧
    ∀ reading, s.Realizes (assignment p) reading → inside s.reading reading := by
  have signs : 0 ≤ s.response.radius ∧ 0 ≤ s.discrepancy :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp wellFormed).1).2
  have ordered := (Bool.and_eq_true_iff.mp wellFormed).2
  obtain ⟨anchor,safe⟩ := Bool.and_eq_true_iff.mp checked
  constructor
  · obtain ⟨t,member,placed⟩ := List.any_eq_true.mp anchor
    have domainR : t.x0 ≤ nominal s p ∧ nominal s p ≤ t.x1 := of_decide_eq_true placed
    have domainX : inside (t.x0,t.x1) (nominal s p) := by
      constructor
      · exact_mod_cast domainR.1
      · exact_mod_cast domainR.2
    refine ⟨t.value (nominal s p),t,member,nominal s p,domainX,?_,?_⟩
    · rw [nominal_eq,sub_self,abs_zero]
      exact_mod_cast signs.1
    · rw [sub_self,abs_zero]
      exact_mod_cast signs.2
  · intro reading actual
    obtain ⟨t,member,input,onSegment,withinInput,withinOutput⟩ := actual
    have validSegment : t.x0 < t.x1 := of_decide_eq_true (List.all_eq_true.mp ordered t member)
    have accepted := List.all_eq_true.mp safe t member
    let span := overlap s (nominal s p) t
    have inputHere : inside span input := by
      have around := abs_le.mp withinInput
      rw [← nominal_eq s p] at around
      simp only [span,overlap,inside,Rat.cast_max,Rat.cast_min,Rat.cast_add,Rat.cast_sub,
        max_le_iff,le_min_iff]
      exact ⟨⟨by linarith [around.1],onSegment.1⟩,⟨by linarith [around.2],onSegment.2⟩⟩
    have nonempty : ¬ span.2 < span.1 := by
      have h := inputHere.1.trans inputHere.2
      exact not_lt_of_ge (by exact_mod_cast h)
    have confined : optionalInside (inverseSegment t (contracted s)) input := by
      change (if span.2 < span.1 then true else
        match inverseSegment t (contracted s) with
        | none => false
        | some b => decide (b.1 ≤ span.1 ∧ span.2 ≤ b.2)) = true at accepted
      rw [if_neg nonempty] at accepted
      cases found : inverseSegment t (contracted s) with
      | none => simp [found] at accepted
      | some b =>
        have insideR : b.1 ≤ span.1 ∧ span.2 ≤ b.2 := of_decide_eq_true (by simpa [found] using accepted)
        exact ⟨(show (b.1 : ℝ) ≤ span.1 by exact_mod_cast insideR.1).trans inputHere.1,
          inputHere.2.trans (show (span.2 : ℝ) ≤ b.2 by exact_mod_cast insideR.2)⟩
    have readingBand := ((ProxyCalibration.inverse_segment_iff t validSegment (contracted s) input).mp confined).2
    simp only [contracted,inside,Rat.cast_add,Rat.cast_sub] at readingBand
    obtain ⟨lo,hi⟩ := abs_le.mp withinOutput
    exact ⟨by linarith [readingBand.1],by linarith [readingBand.2]⟩

def outer (s : Sensor) : CalibratedProjection.Sensor :=
  let f := s.response.nominal
  ⟨f.base,[f.first,f.second],normalize (ProxyCalibration.relaxed (segments s) s.reading
    s.discrepancy s.response.radius)⟩

def rosterOf (project : Sensor → CalibratedProjection.Sensor) (sensors : List Sensor) :
    List CalibratedProjection.Sensor :=
  let tagged := sensors.map fun s => (s.name,project s)
  (tagged.mergeSort fun a b => decide (a.2.bands.length < b.2.bands.length ∨
    a.2.bands.length = b.2.bands.length ∧ a.1 ≤ b.1)).map Prod.snd

def outerRoster := rosterOf outer

theorem rosterOf_iff {project : Sensor → CalibratedProjection.Sensor} {ss : List Sensor}
    {selected : CalibratedProjection.Sensor} :
    selected ∈ rosterOf project ss ↔ ∃ s ∈ ss, project s = selected := by
  constructor
  · intro member
    obtain ⟨tag,sorted,rfl⟩ := List.mem_map.mp member
    obtain ⟨s,used,rfl⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp sorted)
    exact ⟨s,used,rfl⟩
  · rintro ⟨s,used,rfl⟩
    exact List.mem_map.mpr ⟨(s.name,project s),
      (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_map.mpr ⟨s,used,rfl⟩),rfl⟩

theorem form_value (f : Form) (x : Fin 2 → ℝ) :
    SciCert.Statistics.AffineProjection.value 2 f.base [f.first,f.second] x = f.realValue x := by
  simp [SciCert.Statistics.AffineProjection.value,Form.realValue,entry,Fin.sum_univ_two,add_assoc]

theorem relaxed_fit {s : Sensor} {x : Fin 2 → ℝ} {reading : ℝ}
    (wellFormed : valid s = true) (realized : s.Realizes x reading) (accepted : inside s.reading reading) :
    covers (SciCert.Statistics.AffineProjection.value 2 (outer s).base (outer s).coefficients x) (outer s).bands := by
  obtain ⟨t,member,input,onSegment,withinInput,withinOutput⟩ := realized
  have kept := ProxyCalibration.relaxed_reading_sound (valid_segments wellFormed) member onSegment accepted withinOutput withinInput
  have same : SciCert.Statistics.AffineProjection.value 2 (outer s).base (outer s).coefficients x =
      s.response.nominal.realValue x := by
    exact form_value s.response.nominal x
  rw [same]
  change covers _ (normalize _)
  rw [covers_normalize,ProxyPrediction.covers_iff]
  exact kept

def sensors (r : Replay) : List Sensor := roster r.world r.samples

def FitsReadings (r : Replay) : Prop :=
  ∃ region ∈ r.regions, ∃ x ∈ domain region.rows, ∃ response : Sensor → ℝ,
    ∀ s ∈ sensors r, s.Realizes x (response s) ∧ inside s.reading (response s)

def RobustFit (r : Replay) : Prop :=
  ∃ region ∈ r.regions, ∃ x ∈ domain region.rows,
    ∀ s ∈ sensors r, (∃ reading, s.Realizes x reading) ∧
      ∀ reading, s.Realizes x reading → inside s.reading reading

inductive Outcome where
  | robustFit (cell : Nat) (coordinates : List ℚ)
  | excluded (trees : List CalibratedProjection.Tree)
  | unresolved

private def excludedIn (ss : List Sensor) (region : Region) (tree : CalibratedProjection.Tree) : Bool :=
  decide (CalibratedProjection.check 2 (prior region) 0 [0,0] 0 (outerRoster ss) tree = some [])

private def excludeAll (ss : List Sensor) : List Region → List CalibratedProjection.Tree → Bool
  | [],[] => true
  | r :: rs,t :: ts => excludedIn ss r t && excludeAll ss rs ts
  | _,_ => false

private theorem excludeAll_one {ss : List Sensor} {regions : List Region} {trees : List CalibratedProjection.Tree}
    (checked : excludeAll ss regions trees = true) {region : Region} (member : region ∈ regions) :
    ∃ tree, excludedIn ss region tree = true := by
  induction regions generalizing trees with
  | nil => simp at member
  | cons head tail ih =>
    cases trees with
    | nil => simp [excludeAll] at checked
    | cons tree rest =>
      have good := Bool.and_eq_true_iff.mp (show (excludedIn ss head tree && excludeAll ss tail rest) = true from checked)
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨tree,good.1⟩
      · exact ih good.2 later

def Outcome.checked (r : Replay) : Outcome → Bool
  | .robustFit index p => (sensors r).all valid &&
      match r.regions[index]? with
      | none => false
      | some region => decide (PointOK 2 (prior region) p) && (sensors r).all (fun s => robust s p)
  | .excluded trees => (sensors r).all valid && excludeAll (sensors r) r.regions trees
  | .unresolved => true

def Outcome.Sound (r : Replay) : Outcome → Prop
  | .robustFit _ _ => RobustFit r
  | .excluded _ => ¬ FitsReadings r
  | .unresolved => True

theorem Outcome.sound {r : Replay} {outcome : Outcome} (accepted : outcome.checked r = true) :
    outcome.Sound r := by
  cases outcome with
  | unresolved => trivial
  | robustFit index p =>
    obtain ⟨wellFormed,position⟩ := Bool.and_eq_true_iff.mp accepted
    cases selected : r.regions[index]? with
    | none => simp [selected] at position
    | some region =>
      have witness : (decide (PointOK 2 (prior region) p) && (sensors r).all (fun s => robust s p)) = true := by
        simpa [selected] using position
      obtain ⟨point,guarantee⟩ := Bool.and_eq_true_iff.mp witness
      have member : region ∈ r.regions := List.mem_of_getElem? selected
      refine ⟨region,member,assignment p,(prior_fits _ _).mp (point_sound (of_decide_eq_true point)),?_⟩
      intro s hs
      exact robust_sound (List.all_eq_true.mp wellFormed s hs) (List.all_eq_true.mp guarantee s hs)
  | excluded trees =>
    obtain ⟨wellFormed,allExcluded⟩ := Bool.and_eq_true_iff.mp accepted
    rintro ⟨region,member,x,dated,response,realized⟩
    obtain ⟨tree,verified⟩ := excludeAll_one allExcluded member
    have rejected : CalibratedProjection.check 2 (prior region) 0 [0,0] 0
        (outerRoster (sensors r)) tree = some [] := of_decide_eq_true verified
    have empty := (CalibratedProjection.check_iff rejected (by norm_num) 0).mpr
    apply empty
    refine ⟨x,⟨(prior_fits _ _).mpr dated,?_⟩,?_⟩
    · intro projected used
      obtain ⟨s,member,rfl⟩ := rosterOf_iff.mp used
      exact relaxed_fit (List.all_eq_true.mp wellFormed s member) (realized s member).1 (realized s member).2
    · simp [SciCert.Statistics.AffineProjection.value,entry,Fin.sum_univ_two]

abbrev Reports := List (WorldId × Outcome)

def checked : List Replay → Reports → Bool
  | [],[] => true
  | r :: rs,(id,o) :: ps => decide (r.id = id) && (o.checked r && checked rs ps)
  | _,_ => false

private theorem reports_sound {rows : List Replay} {reports : Reports} (accepted : checked rows reports = true) :
    List.Forall₂ (fun (r : Replay) (p : WorldId × Outcome) => r.id = p.1 ∧ p.2.Sound r) rows reports := by
  induction rows generalizing reports with
  | nil =>
    cases reports with
    | nil => exact .nil
    | cons _ _ => simp [checked] at accepted
  | cons r rest ih =>
    cases reports with
    | nil => simp [checked] at accepted
    | cons p more =>
      obtain ⟨id,outcome⟩ := p
      have key := (Bool.and_eq_true_iff.mp accepted).1
      obtain ⟨localOK,restOK⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2
      exact .cons ⟨of_decide_eq_true key,Outcome.sound localOK⟩ (ih restOK)

def Sound (s : Reconstruction) (release : StratigraphicReadingScore.Readings) (phase : Bool)
    (rows : List Replay) (reports : Reports) : Prop :=
  (∀ r ∈ rows, r.Original s release phase) ∧
  List.Forall₂ (fun (r : Replay) (p : WorldId × Outcome) => r.id = p.1 ∧ p.2.Sound r) rows reports

theorem sound {s release phase rows reports} (opened : StratigraphicReadingUpdate.replay s release phase = some rows)
    (accepted : checked rows reports = true) : Sound s release phase rows reports :=
  ⟨fun _ used => StratigraphicReadingUpdate.original opened used,reports_sound accepted⟩

#print axioms Outcome.sound
#print axioms sound
end SciCert.UQ.StratigraphicClosedReadingSupport
