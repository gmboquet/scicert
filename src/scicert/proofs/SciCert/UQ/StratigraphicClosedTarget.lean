import SciCert.UQ.StratigraphicClosedReadingSupport

/-! Project all dated cells through the fitted and signed reading supports.
The outer projection keeps target error. The inner projection uses robust
reading bands and an exact target response on the same coordinates. -/
namespace SciCert.UQ.StratigraphicClosedTarget

open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open SciCert.Statistics.AffineProjection (covers covers_normalize normalize)
open CalibratedPolygonPosterior (Sensor)
open ProxyCalibration (inside)
open StratigraphicClosedReadingSupport (prior prior_fits valid valid_segments segments contracted
  outer outerRoster rosterOf rosterOf_iff form_value relaxed_fit sensors)
open StratigraphicPosteriorOriginals (Reconstruction WorldId)
open StratigraphicReadingUpdate (Replay)

private def contract (radius : ℚ) (band : Band) : Option Band :=
  let lo := band.1 + radius
  let hi := band.2 - radius
  if lo ≤ hi then some (lo,hi) else none

private def inner (s : Sensor) : CalibratedProjection.Sensor :=
  let f := s.response.nominal
  let inverse := normalize (ProxyCalibration.inverseCurve (segments s) (contracted s))
  ⟨f.base,[f.first,f.second],inverse.filterMap (contract s.response.radius)⟩

private def sensorValue (s : CalibratedProjection.Sensor) (x : Fin 2 → ℝ) : ℝ :=
  SciCert.Statistics.AffineProjection.value 2 s.base s.coefficients x

private theorem inner_accepts {s : Sensor} {x : Fin 2 → ℝ} {reading : ℝ}
    (wellFormed : valid s = true) (bounded : covers (sensorValue (inner s) x) (inner s).bands)
    (realized : s.Realizes x reading) : inside s.reading reading := by
  have same : sensorValue (inner s) x = s.response.nominal.realValue x :=
    form_value s.response.nominal x
  rw [same,ProxyPrediction.covers_iff] at bounded
  obtain ⟨band,present,position⟩ := bounded
  obtain ⟨raw,fromInverse,shrunk⟩ := List.mem_filterMap.mp present
  have endpoints : band = (raw.1+s.response.radius,raw.2-s.response.radius) := by
    by_cases nonempty : raw.1+s.response.radius ≤ raw.2-s.response.radius
    · simpa [contract,nonempty] using shrunk.symm
    · simp [contract,nonempty] at shrunk
  obtain ⟨actual,actualMember,input,actualPosition,physical,calibration⟩ := realized
  have inputBand : inside raw input := by
    rw [endpoints] at position
    obtain ⟨lo,hi⟩ := abs_le.mp physical
    simp only [inside,Rat.cast_add,Rat.cast_sub] at position
    exact ⟨by linarith [position.1],by linarith [position.2]⟩
  have inverse : ProxyCalibration.covers (ProxyCalibration.inverseCurve (segments s) (contracted s)) input := by
    rw [← ProxyPrediction.covers_iff,← covers_normalize,ProxyPrediction.covers_iff]
    exact ⟨raw,fromInverse,inputBand⟩
  have ordered := valid_segments wellFormed
  obtain ⟨reference,referenceMember,referencePosition,contractedReading⟩ :=
    (ProxyCalibration.curve_inverse_iff ordered (contracted s) input).mp inverse
  have sameOutput : actual.value input = reference.value input := by
    cases knots : s.knots with
    | nil => simp [knots,ProxyCalibrationOriginals.segmentsOf] at actualMember
    | cons first rest =>
      have ordered' : ∀ t ∈ ProxyCalibrationOriginals.segmentsOf (first :: rest), t.x0 < t.x1 := by
        simpa only [segments,knots] using ordered
      have a := ProxyCurveTransport.value_on_segment ordered'
        (by simpa only [segments,knots] using actualMember) actualPosition
      have b := ProxyCurveTransport.value_on_segment ordered'
        (by simpa only [segments,knots] using referenceMember) referencePosition
      exact a.symm.trans b
  rw [sameOutput] at calibration
  obtain ⟨lo,hi⟩ := abs_le.mp calibration
  simp only [contracted,inside,Rat.cast_add,Rat.cast_sub] at contractedReading
  exact ⟨by linarith [contractedReading.1],by linarith [contractedReading.2]⟩

structure Bracket where
  lower : List Band
  upper : List Band
  deriving DecidableEq

def Bracket.exact (b : Bracket) : Bool := decide (b.lower = b.upper)

structure Certificates where
  inner : Option (List CalibratedProjection.Tree)
  outer : List CalibratedProjection.Tree

structure WorldReport where
  id : WorldId
  certificates : Certificates
  bounds : Bracket

abbrev Reports := List WorldReport

private def run (f : Form) (radius : ℚ) (inputs : List CalibratedProjection.Sensor) :
    List Region → List CalibratedProjection.Tree → Option (List Band)
  | [],[] => some []
  | region :: rest, tree :: trees => do
    let here ← CalibratedProjection.check 2 (prior region) f.base [f.first,f.second] radius inputs tree
    let other ← run f radius inputs rest trees
    return here ++ other
  | _,_ => none

private theorem covered_append (y : ℝ) (left right : List Band) :
    covers y (left ++ right) ↔ covers y left ∨ covers y right := by
  induction left with
  | nil => simp [covers]
  | cons p ps ih => simp only [List.cons_append,covers,ih,or_assoc]

private theorem run_iff (f : Form) (radius : ℚ) (nonnegative : 0 ≤ radius)
    (inputs : List CalibratedProjection.Sensor) {regions : List Region} {trees : List CalibratedProjection.Tree}
    {bands : List Band} (checked : run f radius inputs regions trees = some bands) (y : ℝ) :
    covers y bands ↔ ∃ region ∈ regions,
      CalibratedProjection.possible 2 (prior region) f.base [f.first,f.second] radius inputs y := by
  induction regions generalizing trees bands with
  | nil =>
    cases trees with
    | nil =>
      have empty : bands = [] := by simpa [run] using checked.symm
      simp [empty,covers]
    | cons _ _ => simp [run] at checked
  | cons r rs ih =>
    cases trees with
    | nil => simp [run] at checked
    | cons tree rest =>
      rw [run] at checked
      obtain ⟨here,localCheck,next⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨other,restCheck,published⟩ := Option.bind_eq_some_iff.mp next
      rw [← Option.some.inj published,covered_append,CalibratedProjection.check_iff localCheck nonnegative y,
        ih restCheck]
      simp only [List.mem_cons]
      constructor
      · rintro (current | ⟨region,member,fits⟩)
        · exact ⟨r,Or.inl rfl,current⟩
        · exact ⟨region,Or.inr member,fits⟩
      · rintro ⟨region,(rfl | member),fits⟩
        · exact Or.inl fits
        · exact Or.inr ⟨region,member,fits⟩

private def lowerChecked (r : Replay) (report : WorldReport) : Bool :=
  if r.world.target.radius = 0 then
    match report.certificates.inner with
    | none => false
    | some trees => decide ((run r.world.target.nominal 0 (rosterOf inner (sensors r)) r.regions trees).map normalize =
        some report.bounds.lower)
  else report.certificates.inner.isNone && report.bounds.lower.isEmpty

private def worldChecked (r : Replay) (report : WorldReport) : Bool :=
  (sensors r).all valid &&
    (decide (0 ≤ r.world.target.radius) &&
      (decide ((run r.world.target.nominal r.world.target.radius (outerRoster (sensors r)) r.regions
        report.certificates.outer).map normalize = some report.bounds.upper) && lowerChecked r report))

def checked : List Replay → Reports → Bool
  | [],[] => true
  | r :: rs, p :: ps => decide (r.id = p.id) && (worldChecked r p && checked rs ps)
  | _,_ => false

def aggregate (reports : Reports) : Bracket :=
  ⟨normalize (reports.flatMap fun p => p.bounds.lower),normalize (reports.flatMap fun p => p.bounds.upper)⟩

abbrev Point := Fin 2 → ℝ
abbrev Readings := Sensor → Point → ℝ

def Admissible (r : Replay) (readings : Readings) (target : Point → ℝ) : Prop :=
  ∀ region ∈ r.regions, ∀ x ∈ domain region.rows,
    (∀ s ∈ sensors r, s.Realizes x (readings s x)) ∧
    |target x - r.world.target.nominal.realValue x| ≤ (r.world.target.radius : ℝ)

def Attainable (r : Replay) (readings : Readings) (target : Point → ℝ) (y : ℝ) : Prop :=
  ∃ region ∈ r.regions, ∃ x ∈ domain region.rows,
    (∀ s ∈ sensors r, inside s.reading (readings s x)) ∧ y = target x

def Encloses (b : Bracket) (actual : ℝ → Prop) : Prop :=
  (∀ y, covers y b.lower → actual y) ∧ (∀ y, actual y → covers y b.upper)

private theorem world_sound {r : Replay} {published : WorldReport} (checked : worldChecked r published = true)
    (readings : Readings) (target : Point → ℝ) (actual : Admissible r readings target) :
    Encloses published.bounds (Attainable r readings target) := by
  obtain ⟨sensorOK,rest⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨sign,rest⟩ := Bool.and_eq_true_iff.mp rest
  obtain ⟨upperChecked,innerChecked⟩ := Bool.and_eq_true_iff.mp rest
  have sensorValid (s : Sensor) (member : s ∈ sensors r) := List.all_eq_true.mp sensorOK s member
  have nonnegative : 0 ≤ r.world.target.radius := of_decide_eq_true sign
  have upper : (run r.world.target.nominal r.world.target.radius (outerRoster (sensors r)) r.regions
      published.certificates.outer).map normalize = some published.bounds.upper := of_decide_eq_true upperChecked
  obtain ⟨outerBands,outerRun,upperEq⟩ := Option.map_eq_some_iff.mp upper
  constructor
  · intro y included
    by_cases exactTarget : r.world.target.radius = 0
    · cases selected : published.certificates.inner with
      | none => simp [lowerChecked,exactTarget,selected] at innerChecked
      | some trees =>
        have innerRun : (run r.world.target.nominal 0 (rosterOf inner (sensors r)) r.regions trees).map normalize =
            some published.bounds.lower := by
          apply of_decide_eq_true
          simpa [lowerChecked,exactTarget,selected] using innerChecked
        obtain ⟨innerBands,opened,innerShape⟩ := Option.map_eq_some_iff.mp innerRun
        rw [← innerShape,covers_normalize] at included
        obtain ⟨region,member,x,fits,targetBand⟩ := (run_iff _ _ (by norm_num) _ opened y).mp included
        have dated := (prior_fits _ _).mp fits.1
        obtain ⟨physical,targetError⟩ := actual region member x dated
        rw [form_value] at targetBand
        have valueFit := abs_le.mp targetBand
        rw [exactTarget] at targetError
        have valueActual := abs_le.mp targetError
        simp only [Rat.cast_zero] at valueFit valueActual
        refine ⟨region,member,x,dated,?_,by linarith [valueFit.2,valueFit.1,valueActual.2,valueActual.1]⟩
        intro s used
        have selected : inner s ∈ rosterOf inner (sensors r) := rosterOf_iff.mpr ⟨s,used,rfl⟩
        exact inner_accepts (sensorValid s used) (fits.2 _ selected) (physical s used)
    · have empty : published.bounds.lower = [] := by
        have shape := (Bool.and_eq_true_iff.mp (show
          (published.certificates.inner.isNone && published.bounds.lower.isEmpty) = true from by
            simpa [lowerChecked,exactTarget] using innerChecked)).2
        simpa using shape
      simp [empty,covers] at included
  · rintro y ⟨region,member,x,dated,accepted,rfl⟩
    obtain ⟨physical,targetError⟩ := actual region member x dated
    rw [← upperEq,covers_normalize]
    apply (run_iff _ _ nonnegative _ outerRun (target x)).mpr
    refine ⟨region,member,x,⟨(prior_fits _ _).mpr dated,?_⟩,?_⟩
    · intro projected used
      obtain ⟨s,registered,rfl⟩ := rosterOf_iff.mp used
      exact relaxed_fit (sensorValid s registered) (physical s registered) (accepted s registered)
    · simpa only [form_value] using targetError

private def Aligned := List.Forall₂ (fun (r : Replay) (p : WorldReport) => r.id = p.id ∧ worldChecked r p = true)

private theorem aligned {rows : List Replay} {reports : Reports} (accepted : checked rows reports = true) :
    Aligned rows reports := by
  induction rows generalizing reports with
  | nil =>
    cases reports with
    | nil => exact .nil
    | cons _ _ => simp [checked] at accepted
  | cons r rs ih =>
    cases reports with
    | nil => simp [checked] at accepted
    | cons p ps =>
      have same := (Bool.and_eq_true_iff.mp accepted).1
      obtain ⟨localOK,other⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).2
      exact .cons ⟨of_decide_eq_true same,localOK⟩ (ih other)

private theorem aligned_members {rows : List Replay} {reports : Reports} (paired : Aligned rows reports) :
    (∀ p ∈ reports, ∃ r ∈ rows, worldChecked r p = true) ∧
    (∀ r ∈ rows, ∃ p ∈ reports, worldChecked r p = true) := by
  unfold Aligned at paired
  induction paired with
  | nil => simp
  | @cons r p rs ps head _ ih =>
    constructor
    · intro q used
      rcases List.mem_cons.mp used with rfl | later
      · exact ⟨r,by simp,head.2⟩
      · obtain ⟨row,member,checked⟩ := ih.1 q later
        exact ⟨row,List.mem_cons_of_mem _ member,checked⟩
    · intro q used
      rcases List.mem_cons.mp used with rfl | later
      · exact ⟨p,by simp,head.2⟩
      · obtain ⟨record,member,checked⟩ := ih.2 q later
        exact ⟨record,List.mem_cons_of_mem _ member,checked⟩

private def PerWorld (transform : Replay → Replay) (rows : List Replay) (reports : Reports) (readings : Replay → Readings)
    (targets : Replay → Point → ℝ) : Prop :=
  List.Forall₂ (fun (r : Replay) (p : WorldReport) =>
    (transform r).id = p.id ∧ Encloses p.bounds (Attainable (transform r) (readings r) (targets r))) rows reports

private theorem per_world {rows : List Replay} {reports : Reports} (transform : Replay → Replay)
    (paired : List.Forall₂ (fun (r : Replay) (p : WorldReport) =>
      (transform r).id = p.id ∧ worldChecked (transform r) p = true) rows reports)
    (readings : Replay → Readings) (targets : Replay → Point → ℝ) :
    (∀ r ∈ rows, Admissible (transform r) (readings r) (targets r)) →
      PerWorld transform rows reports readings targets := by
  induction paired with
  | nil => intro _; exact .nil
  | @cons r p rs ps head _ ih =>
    intro actual
    exact .cons ⟨head.1,world_sound head.2 (readings r) (targets r) (actual r (by simp))⟩
      (ih (fun q used => actual q (List.mem_cons_of_mem _ used)))

private theorem aggregate_iff (reports : Reports) (field : WorldReport → List Band) (y : ℝ) :
    covers y (normalize (reports.flatMap field)) ↔ ∃ p ∈ reports, covers y (field p) := by
  rw [covers_normalize,ProxyPrediction.covers_iff]
  constructor
  · rintro ⟨band,joined,within⟩
    obtain ⟨p,member,found⟩ := List.mem_flatMap.mp joined
    exact ⟨p,member,(ProxyPrediction.covers_iff _ _).mpr ⟨band,found,within⟩⟩
  · rintro ⟨p,member,covered⟩
    obtain ⟨band,found,within⟩ := (ProxyPrediction.covers_iff _ _).mp covered
    exact ⟨band,List.mem_flatMap.mpr ⟨p,member,found⟩,within⟩

def FamilyEncloses (transform : Replay → Replay) (rows : List Replay) (reports : Reports)
    (readings : Replay → Readings) (targets : Replay → Point → ℝ) : Prop :=
  PerWorld transform rows reports readings targets ∧
  Encloses (aggregate reports) (fun y => ∃ r ∈ rows, Attainable (transform r) (readings r) (targets r) y)

theorem mapped_encloses {rows : List Replay} {reports : Reports} (transform : Replay → Replay)
    (accepted : checked (rows.map transform) reports = true) (readings : Replay → Readings) (targets : Replay → Point → ℝ)
    (actual : ∀ r ∈ rows, Admissible (transform r) (readings r) (targets r)) :
    FamilyEncloses transform rows reports readings targets := by
  have paired := aligned accepted
  have members := aligned_members paired
  have alignedOriginal : List.Forall₂ (fun (r : Replay) (p : WorldReport) =>
      (transform r).id = p.id ∧ worldChecked (transform r) p = true) rows reports := by
    simpa only [Aligned,List.forall₂_map_left_iff] using paired
  have each (r) (used : r ∈ rows) (p) (localOK : worldChecked (transform r) p = true) :=
    world_sound localOK (readings r) (targets r) (actual r used)
  refine ⟨per_world transform alignedOriginal readings targets actual,?_⟩
  constructor
  · intro y lower
    obtain ⟨p,member,covered⟩ := (aggregate_iff reports (fun p => p.bounds.lower) y).mp lower
    obtain ⟨selected,inTransformed,verified⟩ := members.1 p member
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp inTransformed
    exact ⟨r,used,(each r used p verified).1 y covered⟩
  · rintro y ⟨r,used,fits⟩
    have selected : transform r ∈ rows.map transform := List.mem_map.mpr ⟨r,used,rfl⟩
    obtain ⟨p,member,verified⟩ := members.2 (transform r) selected
    exact (aggregate_iff reports (fun p => p.bounds.upper) y).mpr
      ⟨p,member,(each r used p verified).2 y fits⟩

def Sound (s : Reconstruction) (released : StratigraphicReadingScore.Readings) (phase : Bool)
    (rows : List Replay) (reports : Reports) : Prop :=
  (∀ r ∈ rows, r.Original s released phase) ∧
  ∀ (readings : Replay → Readings) (target : Replay → Point → ℝ),
    (∀ r ∈ rows, Admissible r (readings r) (target r)) →
    FamilyEncloses id rows reports readings target

theorem sound {s released phase rows reports} (opened : StratigraphicReadingUpdate.replay s released phase = some rows)
    (accepted : checked rows reports = true) : Sound s released phase rows reports := by
  refine ⟨fun _ used => StratigraphicReadingUpdate.original opened used,?_⟩
  intro readings targets actual
  exact mapped_encloses id (by simpa using accepted) readings targets actual

theorem exact_iff {b : Bracket} {actual : ℝ → Prop} (bounded : Encloses b actual) (complete : b.exact = true)
    (y : ℝ) : covers y b.lower ↔ actual y := by
  have equal : b.lower = b.upper := of_decide_eq_true complete
  exact ⟨bounded.1 y,fun h => equal.symm ▸ bounded.2 y h⟩

#print axioms sound
#print axioms exact_iff
end SciCert.UQ.StratigraphicClosedTarget
