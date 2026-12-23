import SciCert.UQ.AffineLikelihoodIntegral
import SciCert.UQ.AffineEventIntegral
import SciCert.UQ.ProxyCurveTransport
import Mathlib.Data.List.Forall2

/-! Rational replay of calibrated triangular likelihoods on a common clipped
prior. The date cells share the original prior density, and each curve
segment is used simultaneously by its likelihood and predicted response. -/
namespace SciCert.UQ.CalibratedPolygonPosterior

open AffinePolygonMoments
open AffineTriangleFan (Region)
open MeasureTheory

structure Response where
  nominal : Form
  reduction : ℚ
  structural : ℚ
  deriving DecidableEq

def Response.radius (response : Response) : ℚ := response.reduction + response.structural

def readingWidth (band : Band) : ℚ := (band.2-band.1)/2

structure Sensor where
  name : String
  response : Response
  knots : List Band
  discrepancy : ℚ
  reading : Band
  fitted : Bool
  /-- For an interval-only observation the support also includes its bin span. -/
  intervalNoiseWidth : Option ℚ := none
  deriving DecidableEq

def Sensor.instrumentWidth (s : Sensor) : ℚ := s.intervalNoiseWidth.getD (readingWidth s.reading)

def Sensor.ofCalibration (name : String) (response : Response) (c : ProxyCalibrationOriginals.Result)
    (fitted : Bool) : Sensor :=
  ⟨name,response,c.knots,c.discrepancy,c.readingBand,fitted,c.plannedWidth.orElse (fun _ => c.intervalObservation.map Prod.snd)⟩

theorem Sensor.ofCalibration_width (name : String) (response : Response) (c : ProxyCalibrationOriginals.Result)
    (fitted : Bool) : (Sensor.ofCalibration name response c fitted).instrumentWidth = c.instrumentWidth := by
  cases planned : c.plannedWidth <;> cases interval : c.intervalObservation <;>
    simp [Sensor.ofCalibration,Sensor.instrumentWidth,ProxyCalibrationOriginals.Result.instrumentWidth,
      readingWidth,planned,interval]

/-- The point-likelihood factors can only use measurements that actually report a point. -/
def Sensor.fittedOK (s : Sensor) : Bool :=
  !s.fitted || decide (s.intervalNoiseWidth = none ∧ s.reading.1 < s.reading.2)

/-- A realized reading uses a registered calibration segment and the
physical and calibration errors adopted for this sensor. -/
def Sensor.Realizes (sensor : Sensor) (x : Fin 2 → ℝ) (actual : ℝ) : Prop :=
  ∃ t ∈ ProxyCalibrationOriginals.segmentsOf sensor.knots, ∃ input : ℝ,
    ProxyCalibration.inside (t.x0,t.x1) input ∧
      |input - sensor.response.nominal.realValue x| ≤ (sensor.response.radius : ℝ) ∧
      |actual - t.value input| ≤ (sensor.discrepancy : ℝ)

structure LocalSensor where
  name : String
  nominal : Form
  radius : ℚ
  reading : Band
  fitted : Bool

/-- All branch and moment evaluations retain the half-planes from which the
numeric vertices were clipped. Repeated shapes share one geometry check. -/
private abbrev GeometryM := StateM (List Region)

private def keepRegion (seen : List Region) (r : Region) : List Region :=
  if r ∈ seen then seen else r :: seen

private def record (r : Region) : GeometryM Unit :=
  modify (keepRegion · r)

private theorem keptRegions (seen added : List Region) {r : Region}
    (present : r ∈ seen ∨ r ∈ added) : r ∈ added.foldl keepRegion seen := by
  induction added generalizing seen with
  | nil =>
    simpa using present
  | cons next rest ih =>
    rw [List.foldl_cons]
    apply ih
    have inPrefix : r ∈ seen ∨ r = next ∨ r ∈ rest := by simpa only [List.mem_cons] using present
    by_cases already : next ∈ seen
    · rw [keepRegion, if_pos already]
      rcases inPrefix with earlier | rfl | later
      · exact Or.inl earlier
      · exact Or.inl already
      · exact Or.inr later
    · rw [keepRegion, if_neg already]
      rcases inPrefix with earlier | rfl | later
      · exact Or.inl (List.mem_cons.mpr (Or.inr earlier))
      · exact Or.inl (by simp)
      · exact Or.inr later

private def eventMoment (r : Region) (factors : List Form) (cached : Option ℚ)
    (plan : AffineEventIntegral.Plan) : GeometryM ℚ := do
  if let .clipped region := plan then record region
  return plan.evaluate r factors cached

private def strictMoment (r : Region) (factors : List Form) (mass : ℚ) (f : Form) : GeometryM ℚ :=
  eventMoment r factors (some mass) (AffineEventIntegral.strictPlan r f)

private def nominalBand (domain : Region) (sensor : Sensor) : Band :=
  domain.extent sensor.response.nominal

private def expandedBand (domain : Region) (sensor : Sensor) : Band :=
  ProxyCalibration.widen (nominalBand domain sensor) sensor.response.radius

structure PreparedCurve (domain : Region) (sensor : Sensor) where
  first : Band
  rest : List Band
  original : sensor.knots = first :: rest
  valid : ∀ s ∈ ProxyCalibrationOriginals.segmentsOf (first :: rest), s.x0 < s.x1
  nominalProof : AffineRegionBounds.bounds domain.rows sensor.response.nominal (nominalBand domain sensor) = true
  domainLower : first.1 ≤ (expandedBand domain sensor).1
  domainUpper : (expandedBand domain sensor).2 ≤ (ProxyCurveTransport.lastKnot first rest).1
  physicalRadius : 0 ≤ sensor.response.radius
  discrepancy : 0 ≤ sensor.discrepancy

def PreparedCurve.segments {domain sensor} (p : PreparedCurve domain sensor) : List ProxyCalibration.Segment :=
  ProxyCalibrationOriginals.segmentsOf (p.first :: p.rest)

private def PreparedCurve.candidates {domain sensor} (p : PreparedCurve domain sensor) :
    List ProxyCalibration.Segment :=
  (p.segments.filter (ProxyCurveTransport.relevant (expandedBand domain sensor))).filter
    (ProxyCurveTransport.relevant (nominalBand domain sensor))

def PreparedCurve.branches {domain sensor} (p : PreparedCurve domain sensor) : List ProxyCalibration.Segment :=
  let band := nominalBand domain sensor
  if band.1 = band.2 then p.candidates.take 1 else p.candidates

structure SensorErrors where
  slope : ℚ
  reduction : ℚ
  structural : ℚ
  calibration : ℚ
  deriving DecidableEq

def PreparedCurve.errors {domain sensor} (p : PreparedCurve domain sensor) : SensorErrors :=
  let slope := ProxyCurveTransport.localSlope (expandedBand domain sensor) p.segments
  ⟨slope, slope*sensor.response.reduction, slope*sensor.response.structural+sensor.discrepancy,
    sensor.discrepancy⟩

def PreparedCurve.radius {domain sensor} (p : PreparedCurve domain sensor) : ℚ :=
  ProxyCurveTransport.localSlope (expandedBand domain sensor) p.segments * sensor.response.radius + sensor.discrepancy

theorem PreparedCurve.radius_nonnegative {domain sensor} (p : PreparedCurve domain sensor) :
    0 ≤ p.radius :=
  add_nonneg (mul_nonneg (ProxyCurveTransport.localSlope_nonneg _ _) p.physicalRadius) p.discrepancy

theorem PreparedCurve.radius_components {domain sensor} (p : PreparedCurve domain sensor) :
    p.radius = p.errors.reduction + p.errors.structural := by
  simp only [PreparedCurve.radius, PreparedCurve.errors, Response.radius]
  ring

private theorem PreparedCurve.branch_candidate {domain sensor} (p : PreparedCurve domain sensor)
    {s : ProxyCalibration.Segment} (membership : s ∈ p.branches) : s ∈ p.candidates := by
  unfold PreparedCurve.branches at membership
  dsimp only at membership
  split at membership
  · exact List.mem_of_mem_take membership
  · exact membership

private theorem PreparedCurve.branch_member {domain sensor} (p : PreparedCurve domain sensor)
    {s : ProxyCalibration.Segment} (membership : s ∈ p.branches) : s ∈ p.segments :=
  (List.mem_filter.mp (List.mem_filter.mp (p.branch_candidate membership)).1).1

private theorem PreparedCurve.branches_nodup {domain sensor} (p : PreparedCurve domain sensor) :
    p.branches.Nodup := by
  have original : p.segments.Nodup := ProxyCurveTransport.segments_nodup p.first p.rest p.valid
  have candidates : p.candidates.Nodup := (original.filter _).filter _
  unfold PreparedCurve.branches
  dsimp only
  split
  · exact List.Nodup.sublist (List.take_sublist 1 _) candidates
  · exact candidates

def prepareCurve (domain : Region) (sensor : Sensor) :
    Option {p : PreparedCurve domain sensor // p.branches ≠ []} := do
  match original : sensor.knots with
  | [] => none
  | first :: tail =>
    let limits := expandedBand domain sensor
    if good :
      (∀ s ∈ ProxyCalibrationOriginals.segmentsOf (first :: tail), s.x0 < s.x1) ∧
      AffineRegionBounds.bounds domain.rows sensor.response.nominal (nominalBand domain sensor) = true ∧
      first.1 ≤ limits.1 ∧ limits.2 ≤ (ProxyCurveTransport.lastKnot first tail).1 ∧
      0 ≤ sensor.response.radius ∧ 0 ≤ sensor.discrepancy then
      let p : PreparedCurve domain sensor :=
        ⟨first,tail,original,good.1,good.2.1,good.2.2.1,good.2.2.2.1,good.2.2.2.2.1,good.2.2.2.2.2⟩
      if nonempty : p.branches ≠ [] then return ⟨p,nonempty⟩ else none
    else none

/-- The total spline evaluation agrees with a registered segment whenever
the verified physical response enclosure applies. -/
theorem PreparedCurve.physical_segment {base : Region} {sensor : Sensor}
    (p : PreparedCurve base sensor) (branches : p.branches ≠ [])
    (x : Fin 2 → ℝ) (hx : x ∈ AffineRegionBounds.domain base.rows) {y : ℝ}
    (error : |y - sensor.response.nominal.realValue x| ≤ (sensor.response.radius : ℝ)) :
    ∃ t ∈ ProxyCalibrationOriginals.segmentsOf sensor.knots,
      ProxyCalibration.inside (t.x0,t.x1) y ∧ ProxyCurveTransport.value sensor.knots y = t.value y := by
  have bounds : ProxyCalibration.inside (expandedBand base sensor) y :=
    ProxyCalibration.target_enclosed (AffineRegionBounds.bounds_sound p.nominalProof hx) error
  have low : (p.first.1 : ℝ) ≤ y :=
    (by exact_mod_cast p.domainLower : (p.first.1 : ℝ) ≤ ((expandedBand base sensor).1 : ℝ)).trans bounds.1
  have high : y ≤ ((ProxyCurveTransport.lastKnot p.first p.rest).1 : ℝ) :=
    bounds.2.trans (by exact_mod_cast p.domainUpper)
  cases last : p.rest with
  | nil =>
    exfalso
    apply branches
    cases h : p.branches with
    | nil => rfl
    | cons t ts =>
      have used := p.branch_member (show t ∈ p.branches by simp [h])
      simp [PreparedCurve.segments,last,ProxyCalibrationOriginals.segmentsOf] at used
  | cons b bs =>
    have right : y ≤ ((ProxyCurveTransport.lastKnot b bs).1 : ℝ) := by
      simpa only [last,ProxyCurveTransport.lastKnot] using high
    obtain ⟨t,registered,position⟩ := ProxyCurveTransport.covered_segment p.first b bs y low right
    refine ⟨t,by simpa only [p.original,last] using registered,position,?_⟩
    rw [p.original,last]
    exact ProxyCurveTransport.value_on_segment (by simpa only [last] using p.valid) registered position

def branchOutput (f : Form) (s : ProxyCalibration.Segment) : Form :=
  ((f.shift (-s.x0)).scale s.slope).shift s.y0

theorem branchOutput_value (f : Form) (s : ProxyCalibration.Segment) (x : Fin 2 → ℝ) :
    (branchOutput f s).realValue x = s.value (f.realValue x) := by
  simp [branchOutput,AffineRegionBounds.shift_value,AffineRegionBounds.scale_value,
    ProxyCalibration.Segment.value,Rat.cast_neg]
  <;> ring

private theorem covered_nominal {domain sensor} (p : PreparedCurve domain sensor)
    (nonempty : p.branches ≠ []) (x : Fin 2 → ℝ) (position : x ∈ AffineRegionBounds.domain domain.rows) :
    ∃ s ∈ p.segments, ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x) := by
  have calibrated : ProxyCalibration.inside (nominalBand domain sensor) (sensor.response.nominal.realValue x) :=
    AffineRegionBounds.bounds_sound p.nominalProof position
  have radius : (0 : ℝ) ≤ (sensor.response.radius : ℝ) := by exact_mod_cast p.physicalRadius
  have extended : ProxyCalibration.inside (expandedBand domain sensor) (sensor.response.nominal.realValue x) :=
    ProxyCalibration.target_enclosed calibrated (by simpa using radius)
  have coverageLeft : (p.first.1 : ℝ) ≤ ((expandedBand domain sensor).1 : ℝ) := by
    exact_mod_cast p.domainLower
  have coverageRight : ((expandedBand domain sensor).2 : ℝ) ≤ ((ProxyCurveTransport.lastKnot p.first p.rest).1 : ℝ) := by
    exact_mod_cast p.domainUpper
  cases tail : p.rest with
  | nil =>
    exact (nonempty (by simp [PreparedCurve.branches,PreparedCurve.candidates,PreparedCurve.segments,
      ProxyCalibrationOriginals.segmentsOf,tail])).elim
  | cons b rest =>
    have right : sensor.response.nominal.realValue x ≤ ((ProxyCurveTransport.lastKnot b rest).1 : ℝ) := by
      simpa [tail,ProxyCurveTransport.lastKnot] using extended.2.trans coverageRight
    simpa only [PreparedCurve.segments,tail] using
      ProxyCurveTransport.covered_segment p.first b rest (sensor.response.nominal.realValue x)
        (coverageLeft.trans extended.1) right

private theorem avoids_knots (f : Form) (segments : List ProxyCalibration.Segment)
    (vary : AffineRegionBounds.nonconstant f = true) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)), ∀ s ∈ segments,
      f.realValue x ≠ (s.x0 : ℝ) ∧ f.realValue x ≠ (s.x1 : ℝ) := by
  induction segments with
  | nil => simp
  | cons s tail ih =>
    filter_upwards [AffineRegionBounds.avoids_level f s.x0 vary,
      AffineRegionBounds.avoids_level f s.x1 vary, ih] with x lower upper later
    intro t ht
    rw [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨lower,upper⟩
    · exact later t ht

private theorem varying_of_extent {r : Region} {f : Form}
    (wide : (r.extent f).1 ≠ (r.extent f).2) : AffineRegionBounds.nonconstant f = true := by
  by_cases a : f.first = 0 <;> by_cases b : f.second = 0
  · exact (wide (AffinePolygonMoments.extent_constant r.vertices f a b)).elim
  · simp [AffineRegionBounds.nonconstant,a,b]
  · simp [AffineRegionBounds.nonconstant,a,b]
  · simp [AffineRegionBounds.nonconstant,a,b]

private theorem relevant_of_interior {limits : Band} {s : ProxyCalibration.Segment} {x : ℝ}
    (span : limits.1 < limits.2) (domain : ProxyCalibration.inside limits x)
    (interior : (s.x0 : ℝ) < x ∧ x < (s.x1 : ℝ)) :
    ProxyCurveTransport.relevant limits s = true := by
  have left : s.x0 < limits.2 := by exact_mod_cast interior.1.trans_le domain.2
  have right : limits.1 < s.x1 := by exact_mod_cast domain.1.trans_lt interior.2
  simp [ProxyCurveTransport.relevant,span,left,right]

theorem PreparedCurve.nominal_branch_ae {domain sensor} (p : PreparedCurve domain sensor)
    (nonempty : p.branches ≠ []) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)), x ∈ AffineRegionBounds.domain domain.rows →
      ∃! s : ProxyCalibration.Segment,
        s ∈ p.branches ∧ ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x) := by
  let f := sensor.response.nominal
  let band := nominalBand domain sensor
  by_cases same : band.1 = band.2
  · have atMost : p.branches.length ≤ 1 := by
      simp [PreparedCurve.branches,same,band,List.length_take]
    cases branches : p.branches with
    | nil => exact (nonempty branches).elim
    | cons s rest =>
      rw [branches,List.length_cons] at atMost
      have emptyTail : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst rest
      filter_upwards [] with x member
      have nominal := AffineRegionBounds.bounds_sound p.nominalProof member
      have upper : f.realValue x ≤ (band.2 : ℝ) := nominal.2
      rw [← same] at upper
      have atValue : f.realValue x = (band.1 : ℝ) := le_antisymm upper nominal.1
      have active := (List.mem_filter.mp (p.branch_candidate (s := s) (by simp [branches]))).2
      have closed : s.x0 ≤ band.1 ∧ band.1 ≤ s.x1 := by
        simpa [ProxyCurveTransport.relevant,band,same] using active
      refine ⟨s,⟨by simp [branches],?_⟩,?_⟩
      · change ProxyCalibration.inside (s.x0,s.x1) (f.realValue x)
        rw [atValue]
        exact ⟨by exact_mod_cast closed.1,by exact_mod_cast closed.2⟩
      · intro t ht
        simpa only [branches,List.mem_singleton] using ht.1
  · have varying := varying_of_extent (r := domain) (f := f) same
    filter_upwards [avoids_knots f p.segments varying] with x away region
    have nominal : ProxyCalibration.inside band (f.realValue x) :=
      AffineRegionBounds.bounds_sound p.nominalProof region
    have span : band.1 < band.2 := lt_of_le_of_ne (by exact_mod_cast nominal.1.trans nominal.2) same
    obtain ⟨s,registered,closed⟩ := covered_nominal p nonempty x region
    have strict : (s.x0 : ℝ) < f.realValue x ∧ f.realValue x < (s.x1 : ℝ) :=
      ⟨lt_of_le_of_ne closed.1 (Ne.symm (away s registered).1),lt_of_le_of_ne closed.2 (away s registered).2⟩
    have radius : (0 : ℝ) ≤ (sensor.response.radius : ℝ) := by exact_mod_cast p.physicalRadius
    have extended : ProxyCalibration.inside (expandedBand domain sensor) (f.realValue x) :=
      ProxyCalibration.target_enclosed nominal (by simpa using radius)
    have expandedSpan : (expandedBand domain sensor).1 < (expandedBand domain sensor).2 := by
      change band.1-sensor.response.radius < band.2+sensor.response.radius
      linarith [p.physicalRadius]
    have used : s ∈ p.branches := by
      change s ∈ (if band.1 = band.2 then p.candidates.take 1 else p.candidates)
      rw [if_neg same]
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨registered,relevant_of_interior expandedSpan extended strict⟩,relevant_of_interior span nominal strict⟩
    refine ⟨s,⟨used,closed⟩,?_⟩
    intro t ht
    have other := p.branch_member ht.1
    exact ProxyCurveTransport.interior_unique p.valid other registered
      ⟨lt_of_le_of_ne ht.2.1 (Ne.symm (away t other).1),lt_of_le_of_ne ht.2.2 (away t other).2⟩ strict

/-- The chosen nominal segment and the original actual calibration share the
same nuisance assignment. The transported radius includes the output error
even when the physical error crosses a knot. -/
theorem PreparedCurve.error_sound {domain sensor} (p : PreparedCurve domain sensor)
    (x : Fin 2 → ℝ) (position : x ∈ AffineRegionBounds.domain domain.rows)
    (s t : ProxyCalibration.Segment) (used : s ∈ p.branches) (registered : t ∈ p.segments)
    (nominalSegment : ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x))
    (actual calibrated : ℝ) (actualSegment : ProxyCalibration.inside (t.x0,t.x1) actual)
    (inputError : |actual - sensor.response.nominal.realValue x| ≤ (sensor.response.radius : ℝ))
    (outputError : |calibrated - t.value actual| ≤ (sensor.discrepancy : ℝ)) :
    |calibrated - (branchOutput sensor.response.nominal s).realValue x| ≤ (p.radius : ℝ) := by
  let nominal := sensor.response.nominal.realValue x
  have base : ProxyCalibration.inside (nominalBand domain sensor) nominal :=
    AffineRegionBounds.bounds_sound p.nominalProof position
  have radius : (0 : ℝ) ≤ (sensor.response.radius : ℝ) := by exact_mod_cast p.physicalRadius
  have nominalBound : ProxyCalibration.inside (expandedBand domain sensor) nominal :=
    ProxyCalibration.target_enclosed base (by simpa using radius)
  have actualBound : ProxyCalibration.inside (expandedBand domain sensor) actual :=
    ProxyCalibration.target_enclosed base inputError
  have nominalValue := ProxyCurveTransport.value_on_segment p.valid (p.branch_member used) nominalSegment
  have actualValue := ProxyCurveTransport.value_on_segment p.valid registered actualSegment
  rw [branchOutput_value, ← nominalValue]
  apply ProxyCurveTransport.output_error p.first p.rest _ nominal actual calibrated
    sensor.response.radius sensor.discrepancy p.valid p.domainLower nominalBound actualBound inputError
  simpa only [actualValue] using outputError

theorem PreparedCurve.realized_error {domain sensor} (p : PreparedCurve domain sensor)
    (x : Fin 2 → ℝ) (inside : x ∈ AffineRegionBounds.domain domain.rows)
    (s : ProxyCalibration.Segment) (used : s ∈ p.branches)
    (nominal : ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x))
    (actual : ℝ) (reading : sensor.Realizes x actual) :
    |actual - (branchOutput sensor.response.nominal s).realValue x| ≤ (p.radius : ℝ) := by
  obtain ⟨t, registered, input, position, physical, discrepancy⟩ := reading
  have original : t ∈ p.segments := by
    simpa only [PreparedCurve.segments, ← p.original] using registered
  exact p.error_sound x inside s t used original nominal input actual position physical discrepancy

private def relevantSegments (child : Region) (f : Form) (segments : List ProxyCalibration.Segment) :
    List ProxyCalibration.Segment :=
  let span := child.extent f
  if span.1 = span.2 then (segments.filter fun s => s.x0 ≤ span.1 ∧ span.1 ≤ s.x1).take 1
  else segments.filter fun s => s.x0 < span.2 ∧ span.1 < s.x1

private theorem relevantSegments_sublist (child : Region) (f : Form) (segments : List ProxyCalibration.Segment) :
    (relevantSegments child f segments).Sublist segments := by
  unfold relevantSegments
  dsimp only
  split
  · exact (List.take_sublist 1 _).trans List.filter_sublist
  · exact List.filter_sublist

private def partitionCurve (child : Region) (f : Form) (segments : List ProxyCalibration.Segment) :
    List (Region × ProxyCalibration.Segment) :=
  (relevantSegments child f segments).map fun s =>
    (AffineEventIntegral.clipBand child f (s.x0,s.x1), s)

def PreparedCurve.cells {root sensor} (p : PreparedCurve root sensor) (child : Region) :
    List (Region × ProxyCalibration.Segment) :=
  partitionCurve child sensor.response.nominal p.branches

noncomputable def activeRegions {α : Type*} (cells : List (Region × α)) (x : Fin 2 → ℝ) :
    List (Region × α) := by
  classical
  exact cells.filter fun c => decide (x ∈ AffineRegionBounds.domain c.1.rows)

private theorem singleton_of_unique {α : Type*} {xs : List α} {s : α}
    (nodup : xs.Nodup) (picked : s ∈ xs) (only : ∀ t ∈ xs, t = s) : xs = [s] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup nodup (List.nodup_singleton s)).mpr
  intro x
  rw [List.mem_singleton]
  exact ⟨only x, fun h => h.symm ▸ picked⟩

open scoped Classical in
/-- The actual clipped cells select exactly one original segment almost
everywhere in a checked subregion of the prepared calibration domain. -/
theorem PreparedCurve.cells_active_ae {root sensor} (p : PreparedCurve root sensor)
    (nonempty : p.branches ≠ []) (child : Region) (geometry : child.verified = true)
    (subset : AffineRegionBounds.domain child.rows ⊆ AffineRegionBounds.domain root.rows) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
      (activeRegions (p.cells child) x).length = if x ∈ AffineRegionBounds.domain child.rows then 1 else 0 := by
  classical
  let f := sensor.response.nominal
  let span := child.extent f
  let ordered := relevantSegments child f p.branches
  let cell := fun s : ProxyCalibration.Segment => (AffineEventIntegral.clipBand child f (s.x0,s.x1), s)
  have fromOriginal : ordered.Sublist p.branches := relevantSegments_sublist child f p.branches
  have awayKnots : ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)), span.1 ≠ span.2 →
      ∀ s ∈ p.branches, f.realValue x ≠ (s.x0 : ℝ) ∧ f.realValue x ≠ (s.x1 : ℝ) := by
    by_cases collapsed : span.1 = span.2
    · filter_upwards [] with x
      exact fun separated => (separated collapsed).elim
    · have varying := varying_of_extent (r := child) (f := f) collapsed
      filter_upwards [avoids_knots f p.segments varying] with x away
      exact fun _ s chosen => away s (p.branch_member chosen)
  filter_upwards [p.nominal_branch_ae nonempty, ae_imp_of_ae_restrict (Region.extent_ae geometry f), awayKnots]
    with x covers range away
  let accepts := fun s : ProxyCalibration.Segment =>
    decide (x ∈ AffineEventIntegral.bandDomain child f (s.x0,s.x1))
  have accepted (s : ProxyCalibration.Segment) : accepts s = true ↔
      x ∈ AffineRegionBounds.domain child.rows ∧ ProxyCalibration.inside (s.x0,s.x1) (f.realValue x) := by
    simp only [accepts, decide_eq_true_eq]
    rfl
  have mapped : activeRegions (p.cells child) x = (ordered.filter accepts).map cell := by
    simp only [activeRegions, PreparedCurve.cells, partitionCurve, List.filter_map, Function.comp_def,
      AffineEventIntegral.clipBand_domain, ordered, accepts, cell, f]
  rw [mapped, List.length_map]
  by_cases inside : x ∈ AffineRegionBounds.domain child.rows
  · obtain ⟨s,⟨used,valid⟩,unique⟩ := covers (subset inside)
    have bounds : ProxyCalibration.inside span (f.realValue x) := range inside
    have kept : s ∈ ordered := by
      by_cases collapsed : span.1 = span.2
      · have location : f.realValue x = (span.1 : ℝ) :=
          le_antisymm (by simpa only [←collapsed] using bounds.2) bounds.1
        let hits := p.branches.filter fun t => decide (t.x0 ≤ span.1 ∧ span.1 ≤ t.x1)
        have coversSpan : s.x0 ≤ span.1 ∧ span.1 ≤ s.x1 := by
          change ProxyCalibration.inside (s.x0,s.x1) (f.realValue x) at valid
          rw [location] at valid
          exact ⟨by exact_mod_cast valid.1, by exact_mod_cast valid.2⟩
        have hit : s ∈ hits := List.mem_filter.mpr ⟨used, decide_eq_true coversSpan⟩
        have only (t : ProxyCalibration.Segment) (ht : t ∈ hits) : t = s := by
          obtain ⟨member, covers⟩ := List.mem_filter.mp ht
          have hitBounds : t.x0 ≤ span.1 ∧ span.1 ≤ t.x1 := of_decide_eq_true covers
          apply unique t
          refine ⟨member, ?_⟩
          rw [location]
          exact ⟨by exact_mod_cast hitBounds.1, by exact_mod_cast hitBounds.2⟩
        have single : hits = [s] := singleton_of_unique (p.branches_nodup.filter _) hit only
        change s ∈ (if span.1 = span.2 then hits.take 1 else _)
        simp [collapsed, single]
      · have boundaries := away collapsed s used
        have left : (s.x0 : ℝ) < f.realValue x := lt_of_le_of_ne valid.1 (Ne.symm boundaries.1)
        have right : f.realValue x < (s.x1 : ℝ) := lt_of_le_of_ne valid.2 boundaries.2
        have overlaps : s.x0 < span.2 ∧ span.1 < s.x1 :=
          ⟨by exact_mod_cast left.trans_le bounds.2, by exact_mod_cast bounds.1.trans_lt right⟩
        change s ∈ (if span.1 = span.2 then _ else p.branches.filter _)
        rw [if_neg collapsed]
        exact List.mem_filter.mpr ⟨used, decide_eq_true overlaps⟩
    have single : ordered.filter accepts = [s] := by
      apply singleton_of_unique ((List.Nodup.sublist fromOriginal p.branches_nodup).filter accepts)
      · exact List.mem_filter.mpr ⟨kept, (accepted s).mpr ⟨inside,valid⟩⟩
      · intro t selected
        obtain ⟨member, takes⟩ := List.mem_filter.mp selected
        exact unique t ⟨fromOriginal.subset member, ((accepted t).mp takes).2⟩
    simp [single, inside]
  · have empty : ordered.filter accepts = [] := List.filter_eq_nil_iff.mpr fun s _ takes =>
      inside ((accepted s).mp takes).1
    simp [empty, inside]

private theorem PreparedCurve.cell_constraints {root sensor} (p : PreparedCurve root sensor)
    (child region : Region) (s : ProxyCalibration.Segment) (member : (region,s) ∈ p.cells child) :
    s ∈ p.branches ∧ ∀ x ∈ AffineRegionBounds.domain region.rows,
      x ∈ AffineRegionBounds.domain child.rows ∧
        ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x) := by
  obtain ⟨t, used, same⟩ := List.mem_map.mp member
  have sameSegment : t = s := congrArg Prod.snd same
  subst s
  have sameRegion : AffineEventIntegral.clipBand child sensor.response.nominal (t.x0,t.x1) = region :=
    congrArg Prod.fst same
  subst region
  have original := (relevantSegments_sublist child sensor.response.nominal p.branches).subset used
  refine ⟨original, ?_⟩
  intro x inside
  rw [AffineEventIntegral.clipBand_domain] at inside
  exact inside

/-- A retained cell's response comes from the corresponding original
segment, evaluated at the same nuisance point as its clipping constraints. -/
theorem PreparedCurve.cell_sound {root sensor} (p : PreparedCurve root sensor)
    (child region : Region) (s : ProxyCalibration.Segment) (member : (region,s) ∈ p.cells child)
    (x : Fin 2 → ℝ) (inside : x ∈ AffineRegionBounds.domain region.rows) :
    x ∈ AffineRegionBounds.domain child.rows ∧ s ∈ p.branches ∧
      ProxyCalibration.inside (s.x0,s.x1) (sensor.response.nominal.realValue x) ∧
      (branchOutput sensor.response.nominal s).realValue x =
        ProxyCurveTransport.curveValue p.first p.rest (sensor.response.nominal.realValue x) := by
  obtain ⟨original, constraints⟩ := p.cell_constraints child region s member
  obtain ⟨onParent, position⟩ := constraints x inside
  refine ⟨onParent, original, position, ?_⟩
  rw [branchOutput_value]
  exact (ProxyCurveTransport.value_on_segment p.valid (p.branch_member original) position).symm

structure PreparedSensor (root : Region) where
  sensor : Sensor
  curve : PreparedCurve root sensor
  nonempty : curve.branches ≠ []

def prepareSensor (root : Region) (s : Sensor) : Option (PreparedSensor root) := do
  let p ← prepareCurve root s
  return ⟨s, p.val, p.property⟩

theorem preparedSensors_source (root : Region) (sensors : List Sensor) {prepared : List (PreparedSensor root)}
    (selected : sensors.mapM (prepareSensor root) = some prepared) :
    prepared.map PreparedSensor.sensor = sensors := by
  induction sensors generalizing prepared with
  | nil =>
    have same : prepared = [] := by simpa using selected.symm
    simp [same]
  | cons s rest ih =>
    rw [List.mapM_cons] at selected
    cases head : prepareCurve root s with
    | none => simp [prepareSensor, head, Option.bind] at selected
    | some curve =>
      cases tail : rest.mapM (prepareSensor root) with
      | none => simp [prepareSensor, head, tail, Option.bind] at selected
      | some ready =>
        have same : prepared = ⟨s, curve.val, curve.property⟩ :: ready := by
          simpa [prepareSensor, head, tail] using selected.symm
        simp [same, ih tail]

def PreparedSensor.localSensor {root : Region} (p : PreparedSensor root) (segment : ProxyCalibration.Segment) :
    LocalSensor :=
  let s := p.sensor
  ⟨s.name, branchOutput s.response.nominal segment, p.curve.radius, s.reading, s.fitted⟩

def PreparedSensor.matches {root : Region} (x : Fin 2 → ℝ) (p : PreparedSensor root) (selected : LocalSensor) :
    Prop :=
  ∃ s ∈ p.curve.branches,
    ProxyCalibration.inside (s.x0,s.x1) (p.sensor.response.nominal.realValue x) ∧ selected = p.localSensor s

def PreparedSensor.matchesOn {root : Region} (region : Region) (p : PreparedSensor root)
    (selected : LocalSensor) : Prop :=
  ∃ s ∈ p.curve.branches, selected = p.localSensor s ∧
    ∀ x ∈ AffineRegionBounds.domain region.rows,
      ProxyCalibration.inside (s.x0,s.x1) (p.sensor.response.nominal.realValue x)

structure CalibrationPartition where
  components : List (Region × List LocalSensor)
  regions : List Region

private def continueCell {root : Region} (p : PreparedSensor root)
    (next : Region → CalibrationPartition) (cell : Region × ProxyCalibration.Segment) :
    CalibrationPartition :=
  if cell.1.vertices.length < 3 then ⟨[], [cell.1]⟩
  else
    let tail := next cell.1
    let selected := p.localSensor cell.2
    ⟨tail.components.map (fun part => (part.1, selected :: part.2)), tail.regions⟩

def partitionCalibration {root : Region} : List (PreparedSensor root) → Region → CalibrationPartition
  | [], base => ⟨[(base,[])], [base]⟩
  | p :: ps, base =>
    let branches := (p.curve.cells base).map (continueCell p (partitionCalibration ps))
    ⟨branches.flatMap CalibrationPartition.components, base :: branches.flatMap CalibrationPartition.regions⟩

/-- The retained roster uses the declared readings in their original
order, with one registered calibration segment over each whole cell. -/
theorem partitionCalibration_roster {root : Region} (sensors : List (PreparedSensor root)) (base : Region)
    {part : Region × List LocalSensor} (used : part ∈ (partitionCalibration sensors base).components) :
    (AffineRegionBounds.domain part.1.rows ⊆ AffineRegionBounds.domain base.rows) ∧
      List.Forall₂ (PreparedSensor.matchesOn part.1) sensors part.2 := by
  induction sensors generalizing base part with
  | nil =>
    have same : part = (base,[]) := by simpa [partitionCalibration] using used
    subst part
    exact ⟨Set.Subset.rfl, .nil⟩
  | cons p rest ih =>
    let next := continueCell p (partitionCalibration rest)
    change part ∈ ((p.curve.cells base).map next).flatMap CalibrationPartition.components at used
    obtain ⟨branch, inList, member⟩ := List.mem_flatMap.mp used
    obtain ⟨⟨child,segment⟩, childUsed, rfl⟩ := List.mem_map.mp inList
    by_cases small : child.vertices.length < 3
    · simp [next, continueCell, small] at member
    · have mapped : part ∈ (partitionCalibration rest child).components.map
          (fun c => (c.1, p.localSensor segment :: c.2)) := by
        simpa only [next, continueCell, if_neg small] using member
      obtain ⟨tail, entered, rfl⟩ := List.mem_map.mp mapped
      obtain ⟨inChild, tailSensors⟩ := ih child entered
      obtain ⟨original, constraints⟩ := p.curve.cell_constraints base child segment childUsed
      exact ⟨fun x hx => (constraints x (inChild hx)).1,
        .cons ⟨segment, original, rfl, fun x hx => (constraints x (inChild hx)).2⟩ tailSensors⟩

/-- Pointwise form of the roster correspondence for one shared nuisance assignment. -/
theorem partitionCalibration_responses {root : Region} (sensors : List (PreparedSensor root)) (base : Region)
    {part : Region × List LocalSensor} (used : part ∈ (partitionCalibration sensors base).components)
    {x : Fin 2 → ℝ} (position : x ∈ AffineRegionBounds.domain part.1.rows) :
    x ∈ AffineRegionBounds.domain base.rows ∧ List.Forall₂ (PreparedSensor.matches x) sensors part.2 := by
  obtain ⟨included, checked⟩ := partitionCalibration_roster sensors base used
  refine ⟨included position, List.Forall₂.imp (fun p l related => ?_) checked⟩
  obtain ⟨s, used, value, covering⟩ := related
  exact ⟨s, used, covering x position, value⟩

private theorem activeRegions_length_map {α β : Type*} (parts : List (Region × α)) (f : α → β)
    (x : Fin 2 → ℝ) :
    (activeRegions (parts.map fun entry => (entry.1, f entry.2)) x).length =
      (activeRegions parts x).length := by
  classical
  simp only [activeRegions, List.filter_map, Function.comp_def, List.length_map]

open scoped Classical in
private theorem count_cells (cells : List (Region × ProxyCalibration.Segment))
    (next : Region × ProxyCalibration.Segment → CalibrationPartition)
    (count : ∀ c ∈ cells, ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
      (activeRegions (next c).components x).length = if x ∈ AffineRegionBounds.domain c.1.rows then 1 else 0) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
      (activeRegions ((cells.map next).flatMap CalibrationPartition.components) x).length =
        (activeRegions cells x).length := by
  classical
  induction cells with
  | nil => simp [activeRegions]
  | cons c rest ih =>
    filter_upwards [count c (by simp), ih (fun d h => count d (List.mem_cons.mpr (Or.inr h)))]
      with x head tail
    have add :
        (activeRegions (((c :: rest).map next).flatMap CalibrationPartition.components) x).length =
          (activeRegions (next c).components x).length +
            (activeRegions ((rest.map next).flatMap CalibrationPartition.components) x).length := by
      simp only [List.map_cons, List.flatMap_cons, activeRegions, List.filter_append, List.length_append]
    rw [add, head, tail]
    by_cases inside : x ∈ AffineRegionBounds.domain c.1.rows <;>
      simp [activeRegions, List.filter_cons, inside, Nat.add_comm]

open scoped Classical in
/-- The joint calibration cells used by the replay count one shared
nuisance point exactly once almost everywhere. Null pruned branches are
accounted for by their original clipping constraints. -/
theorem partitionCalibration_active_ae {root : Region} (sensors : List (PreparedSensor root)) (base : Region)
    (within : AffineRegionBounds.domain base.rows ⊆ AffineRegionBounds.domain root.rows)
    (checked : ∀ r ∈ (partitionCalibration sensors base).regions, r.verified = true) :
    ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
      (activeRegions (partitionCalibration sensors base).components x).length =
        if x ∈ AffineRegionBounds.domain base.rows then 1 else 0 := by
  classical
  induction sensors generalizing base with
  | nil =>
    filter_upwards [] with x
    by_cases inside : x ∈ AffineRegionBounds.domain base.rows <;> simp [partitionCalibration, activeRegions, inside]
  | cons p ps ih =>
    let cells := p.curve.cells base
    let next := continueCell p (partitionCalibration ps)
    have baseChecked : base.verified = true := checked base (by simp [partitionCalibration])
    have checkBranch (c : Region × ProxyCalibration.Segment) (used : c ∈ cells)
        (r : Region) (seen : r ∈ (next c).regions) : r.verified = true := by
      apply checked r
      change r ∈ base :: (cells.map next).flatMap CalibrationPartition.regions
      exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
        ⟨next c, List.mem_map.mpr ⟨c, used, rfl⟩, seen⟩))
    have counted (c : Region × ProxyCalibration.Segment) (used : c ∈ cells) :
        ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)),
          (activeRegions (next c).components x).length =
            if x ∈ AffineRegionBounds.domain c.1.rows then 1 else 0 := by
      by_cases small : c.1.vertices.length < 3
      · have good := checkBranch c used c.1 (by simp [next, continueCell, small])
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Region.small_null good small)] with x outside
        simp [next, continueCell, small, activeRegions, outside]
      · have childWithin : AffineRegionBounds.domain c.1.rows ⊆ AffineRegionBounds.domain root.rows :=
          fun x position => within (p.curve.cell_sound base c.1 c.2 used x position).1
        have childChecked (r : Region) (seen : r ∈ (partitionCalibration ps c.1).regions) :
            r.verified = true := checkBranch c used r (by simpa only [next, continueCell, if_neg small] using seen)
        filter_upwards [ih c.1 childWithin childChecked] with x hx
        simpa only [next, continueCell, if_neg small, activeRegions_length_map] using hx
    filter_upwards [count_cells cells next counted, p.curve.cells_active_ae p.nonempty base baseChecked within]
      with x partitioned original
    exact partitioned.trans original

private theorem indicator_sum_active {α : Type*} (cells : List (Region × α))
    (weight : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    (cells.map (fun c => (AffineRegionBounds.domain c.1.rows).indicator weight x)).sum =
      ((activeRegions cells x).length : ℝ) * weight x := by
  classical
  induction cells with
  | nil => simp [activeRegions]
  | cons c cs ih =>
    change (AffineRegionBounds.domain c.1.rows).indicator weight x +
      (cs.map (fun d => (AffineRegionBounds.domain d.1.rows).indicator weight x)).sum =
        ((activeRegions (c :: cs) x).length : ℝ) * weight x
    rw [ih]
    by_cases inside : x ∈ AffineRegionBounds.domain c.1.rows <;>
      simp [activeRegions, List.filter_cons, Set.indicator, inside, Nat.cast_succ, add_mul, add_comm]

/-- An integrable scientific quantity on the original dated region can be summed
over the actual joint calibration cells, with the shared density unchanged. -/
theorem partitionCalibration_setIntegral {root : Region} (sensors : List (PreparedSensor root)) (base : Region)
    (within : AffineRegionBounds.domain base.rows ⊆ AffineRegionBounds.domain root.rows)
    (checked : ∀ r ∈ (partitionCalibration sensors base).regions, r.verified = true)
    (weight : (Fin 2 → ℝ) → ℝ) (integrable : IntegrableOn weight (AffineRegionBounds.domain base.rows)) :
    (∫ x in AffineRegionBounds.domain base.rows, weight x) =
      ((partitionCalibration sensors base).components.map
        fun c => ∫ x in AffineRegionBounds.domain c.1.rows, weight x).sum := by
  classical
  let μ : Measure (Fin 2 → ℝ) := volume
  let parts := (partitionCalibration sensors base).components
  let piece := fun c : Region × List LocalSensor => (AffineRegionBounds.domain c.1.rows).indicator weight
  have cover := partitionCalibration_active_ae sensors base within checked
  have localIntegrable (c : Region × List LocalSensor) (used : c ∈ parts) :
      IntegrableOn weight (AffineRegionBounds.domain c.1.rows) :=
    integrable.mono_set (partitionCalibration_roster sensors base used).1
  have sumPieces (cs : List (Region × List LocalSensor))
      (all : ∀ c ∈ cs, IntegrableOn weight (AffineRegionBounds.domain c.1.rows)) :
      Integrable (fun x => (cs.map fun c => piece c x).sum) μ ∧
        (∫ x, (cs.map fun c => piece c x).sum ∂μ) =
          (cs.map fun c => ∫ x in AffineRegionBounds.domain c.1.rows, weight x).sum := by
    induction cs with
    | nil => simp [integrable_zero]
    | cons c cs ih =>
      obtain ⟨tailInt, tailValue⟩ := ih (fun d hd => all d (List.mem_cons.mpr (Or.inr hd)))
      have measurable := (AffineRegionBounds.domain_closed c.1.rows).measurableSet
      have headInt : Integrable (piece c) μ := (all c (by simp)).integrable_indicator measurable
      have headValue : (∫ x, piece c x ∂μ) = ∫ x in AffineRegionBounds.domain c.1.rows, weight x :=
        integral_indicator measurable
      refine ⟨headInt.add tailInt, ?_⟩
      simp only [List.map_cons, List.sum_cons]
      rw [integral_add headInt tailInt, headValue, tailValue]
  have agreement : (fun x => (parts.map fun c => piece c x).sum) =ᵐ[μ]
      (AffineRegionBounds.domain base.rows).indicator weight := by
    filter_upwards [cover] with x count
    change (parts.map (fun c => (AffineRegionBounds.domain c.1.rows).indicator weight x)).sum =
      (AffineRegionBounds.domain base.rows).indicator weight x
    rw [indicator_sum_active, count]
    by_cases inside : x ∈ AffineRegionBounds.domain base.rows <;> simp [Set.indicator, inside]
  rw [← integral_indicator (AffineRegionBounds.domain_closed base.rows).measurableSet,
    ← integral_congr_ae agreement]
  exact (sumPieces parts localIntegrable).2

def readingCenter (band : Band) : ℚ := (band.1+band.2)/2

def likelihoodObservation (sensor : LocalSensor) : AffineLikelihoodIntegral.Observation :=
  ⟨sensor.nominal.shift (-readingCenter sensor.reading), readingWidth sensor.reading, sensor.radius⟩

def localLikelihood (domain : Region) (sensors : List LocalSensor) (upper : Bool) :
    AffineLikelihoodIntegral.Expansion :=
  AffineLikelihoodIntegral.triangular domain ((sensors.filter LocalSensor.fitted).map likelihoodObservation) upper

private def signedMoment (domain : Region) (factors : List Form) (form : Form)
    (positive : Bool) : GeometryM ℚ :=
  let sign := AffineEventIntegral.oriented form positive
  eventMoment domain (form :: factors) none (AffineEventIntegral.strictPlan domain sign)

structure FirstMoment where
  bounds : Band
  support : Option Band
  deriving DecidableEq

def addBand (a b : Band) : Band := (a.1+b.1,a.2+b.2)

def hull (a b : Option Band) : Option Band :=
  match a,b with
  | none, b => b
  | a, none => a
  | some l, some r => some (min l.1 r.1,max l.2 r.2)

def FirstMoment.add (a b : FirstMoment) : FirstMoment :=
  ⟨addBand a.bounds b.bounds, hull a.support b.support⟩

structure Masses where
  evidence : Band
  event : Band
  complement : Band
  before : Band
  after : Band
  ties : Band
  moment : FirstMoment
  predictions : List (String × FirstMoment)
  deriving DecidableEq

def empty (names : List String) : Masses :=
  ⟨(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),⟨(0,0),none⟩,names.map fun k => (k,⟨(0,0),none⟩)⟩

def Masses.add (a b : Masses) : Masses :=
  ⟨addBand a.evidence b.evidence, addBand a.event b.event, addBand a.complement b.complement,
   addBand a.before b.before, addBand a.after b.after, addBand a.ties b.ties, a.moment.add b.moment,
   List.zipWith (fun p q => (p.1, p.2.add q.2)) a.predictions b.predictions⟩

private def sided (upper : Bool) (q : ℚ) : Band := if upper then (0,q) else (q,0)

structure CalibrationCellReplay where
  sensors : List LocalSensor
  lower : AffineEventIntegral.BandReplay × List Region
  upper : AffineEventIntegral.BandReplay × List Region

def replayCalibrationCell (target : Response) (event : Band) (cell : Region × List LocalSensor) :
    CalibrationCellReplay :=
  let side := fun upper =>
    let likelihood := localLikelihood cell.1 cell.2 upper
    let bands := AffineEventIntegral.replayBands likelihood target.nominal event target.radius upper
    (bands, likelihood.regions ++ bands.regions)
  ⟨cell.2, side false, side true⟩

def replayTotals (cells : List CalibrationCellReplay) (field : AffineEventIntegral.BandReplay → ℚ) : Band :=
  ((cells.map fun c => field c.lower.1).sum, (cells.map fun c => field c.upper.1).sum)

private def momentContribution (domain : Region) (fs : List Form) (mass : ℚ) (target : Response)
    (lag : Option Form) (sensors : List LocalSensor) (upper : Bool) : GeometryM Masses := do
  let order : ℚ × ℚ × ℚ ← match lag with
    | none => pure (0,0,0)
    | some lag => do
      let forward ← strictMoment domain fs mass lag
      let backward ← strictMoment domain fs mass lag.reverse
      pure (forward, backward, AffineEventIntegral.tieMass lag mass)
  let signed (f : Form) (radius : ℚ) : GeometryM FirstMoment := do
    let lower ← signedMoment domain fs (f.shift (-radius)) (!upper)
    let upperMoment ← signedMoment domain fs (f.shift radius) upper
    let (lo,hi) := domain.extent f
    return ⟨(lower,upperMoment), if upper then some (lo-radius,hi+radius) else none⟩
  let targetMoment ← signed target.nominal target.radius
  let predictions ← (sensors.filter fun s => !s.fitted).mapM fun s => do
    return (s.name, ← signed s.nominal s.radius)
  return ⟨(0,0), (0,0), (0,0), sided upper order.1, sided upper order.2.1, sided upper order.2.2,
    targetMoment, predictions⟩

private def integrateMoments (target : Response) (lag : Option Form)
    (cells : List CalibrationCellReplay) (total : Masses) : GeometryM Masses := do
  let mut sum := total
  for cell in cells do
    for upper in [false,true] do
      let bands := if upper then cell.upper.1 else cell.lower.1
      for row in bands.rows do
        let (p,fs) := row.component
        sum := sum.add (← momentContribution p fs row.mass target lag cell.sensors upper)
  return sum

private def integrateLocal (target : Response) (event : Band) (lag : Option Form)
    (pairs : List (Region × List LocalSensor)) (total : Masses) : GeometryM Masses :=
  let cells := pairs.map (replayCalibrationCell target event)
  fun initial =>
    let evaluated := (integrateMoments target lag cells total).run []
    let visits := cells.flatMap (fun c => c.lower.2 ++ c.upper.2)
    ({ evaluated.1 with
        evidence := addBand total.evidence (replayTotals cells AffineEventIntegral.BandReplay.evidence)
        event := addBand total.event (replayTotals cells AffineEventIntegral.BandReplay.event)
        complement := addBand total.complement (replayTotals cells AffineEventIntegral.BandReplay.complement) },
      (visits ++ evaluated.2).foldl keepRegion initial)

theorem integrateLocal_replayTotals (target : Response) (event : Band) (lag : Option Form)
    (pairs : List (Region × List LocalSensor)) (seed : Masses) (trace : List Region) :
    let cells := pairs.map (replayCalibrationCell target event)
    let output := ((integrateLocal target event lag pairs seed).run trace).1
    output.evidence = addBand seed.evidence (replayTotals cells AffineEventIntegral.BandReplay.evidence) ∧
    output.event = addBand seed.event (replayTotals cells AffineEventIntegral.BandReplay.event) ∧
    output.complement = addBand seed.complement (replayTotals cells AffineEventIntegral.BandReplay.complement) :=
  ⟨rfl, rfl, rfl⟩

theorem integrateLocal_records (target : Response) (event : Band) (lag : Option Form)
    (pairs : List (Region × List LocalSensor)) (seed : Masses) (trace : List Region) (r : Region)
    (recorded : r ∈ trace ∨ ∃ cell ∈ pairs,
      let pass := replayCalibrationCell target event cell
      r ∈ pass.lower.2 ++ pass.upper.2) :
    r ∈ ((integrateLocal target event lag pairs seed).run trace).2 := by
  let cells := pairs.map (replayCalibrationCell target event)
  let visited := ((integrateMoments target lag cells seed).run []).2
  change r ∈ ((cells.flatMap (fun c => c.lower.2 ++ c.upper.2)) ++ visited).foldl keepRegion trace
  apply keptRegions
  rcases recorded with earlier | ⟨cell, member, seen⟩
  · exact Or.inl earlier
  · apply Or.inr
    apply List.mem_append.mpr
    exact Or.inl (List.mem_flatMap.mpr
      ⟨replayCalibrationCell target event cell, List.mem_map.mpr ⟨cell, member, rfl⟩, seen⟩)

def replayCalibratedRegion (plan : CalibrationPartition) (target : Response) (event : Band) (lag : Option Form)
    (seed : Masses) (trace : List Region) : Masses × List Region :=
  (integrateLocal target event lag plan.components seed).run (plan.regions.foldl keepRegion trace)

theorem replayCalibratedRegion_totals (plan : CalibrationPartition) (target : Response) (event : Band)
    (lag : Option Form) (seed : Masses) (trace : List Region) :
    let cells := plan.components.map (replayCalibrationCell target event)
    let output := (replayCalibratedRegion plan target event lag seed trace).1
    output.evidence = addBand seed.evidence (replayTotals cells AffineEventIntegral.BandReplay.evidence) ∧
    output.event = addBand seed.event (replayTotals cells AffineEventIntegral.BandReplay.event) ∧
    output.complement = addBand seed.complement (replayTotals cells AffineEventIntegral.BandReplay.complement) :=
  integrateLocal_replayTotals target event lag plan.components seed _

theorem replayCalibratedRegion_records (plan : CalibrationPartition) (target : Response) (event : Band)
    (lag : Option Form) (seed : Masses) (trace : List Region) (r : Region)
    (recorded : r ∈ trace ∨ r ∈ plan.regions ∨ ∃ cell ∈ plan.components,
      let pass := replayCalibrationCell target event cell
      r ∈ pass.lower.2 ++ pass.upper.2) :
    r ∈ (replayCalibratedRegion plan target event lag seed trace).2 := by
  unfold replayCalibratedRegion
  apply integrateLocal_records
  rcases recorded with earlier | parent | branch
  · exact Or.inl (keptRegions trace plan.regions (Or.inl earlier))
  · exact Or.inl (keptRegions trace plan.regions (Or.inr parent))
  · exact Or.inr branch

def FirstMoment.scale (m : FirstMoment) (weight : ℚ) : FirstMoment :=
  ⟨(weight*m.bounds.1,weight*m.bounds.2), if weight = 0 then none else m.support⟩

def Masses.scale (r : Masses) (weight : ℚ) : Masses :=
  let q (b : Band) : Band := (weight*b.1,weight*b.2)
  ⟨q r.evidence, q r.event, q r.complement, q r.before, q r.after, q r.ties, r.moment.scale weight,
    r.predictions.map fun (k,m) => (k,m.scale weight)⟩

def Masses.normalize (r : Masses) (area : ℚ) : Masses :=
  let q (b : Band) : Band := (b.1/area,b.2/area)
  let moment (m : FirstMoment) : FirstMoment := ⟨q m.bounds, m.support⟩
  ⟨q r.evidence, q r.event, q r.complement, q r.before, q r.after, q r.ties, moment r.moment,
    r.predictions.map fun (k,m) => (k,moment m)⟩

structure Integrated where
  masses : Masses
  exact : Bool
  regions : List Region
  errors : List (String × SensorErrors)
  deriving DecidableEq

def Integrated.geometry (replay : Integrated) : Bool := replay.regions.all Region.verified

/-- The actual integration calls made by the arithmetic replay have their
own checked polygon partition, including regions pruned for zero area. -/
theorem Integrated.recorded_integral (replay : Integrated) (pass : replay.geometry = true)
    (r : Region) (recorded : r ∈ replay.regions) (fs : List Form) :
    (r.integral fs : ℝ) = ∫ x in AffineRegionBounds.domain r.rows, AffineTriangleFan.factorValue fs x :=
  Region.integral_sound (List.all_eq_true.mp pass r recorded) fs

private def combineErrors (old current : List (String × SensorErrors)) : List (String × SensorErrors) :=
  current.map fun (name,e) =>
    match old.lookup name with
    | none => (name,e)
    | some prev => (name,⟨max e.slope prev.slope,max e.reduction prev.reduction,
                           max e.structural prev.structural,max e.calibration prev.calibration⟩)

def initialReplay (domains : List Region) (sensors : List Sensor) : Integrated :=
  ⟨empty ((sensors.filter (fun s => !s.fitted)).map Sensor.name), true, domains, []⟩

def replayRegion (base : Region) (model : List (PreparedSensor base)) (target : Response)
    (event : Band) (lag : Option Form) (state : Integrated) : Integrated :=
  let step := replayCalibratedRegion (partitionCalibration model base) target event lag state.masses state.regions
  let errors := combineErrors state.errors (model.map fun p => (p.sensor.name,p.curve.errors))
  let exactReplay := state.exact && target.radius == 0 && model.all (fun p => p.curve.radius == 0)
  ⟨step.1, exactReplay, step.2, errors⟩

def replayRegions (sensors : List Sensor) (target : Response) (event : Band) (lag : Option Form) :
    List Region → Integrated → Option Integrated
  | [], state => some state
  | base :: rest, state =>
    if 0 < base.integral [] then
      match sensors.mapM (prepareSensor base) with
      | none => none
      | some prepared => replayRegions sensors target event lag rest (replayRegion base prepared target event lag state)
    else replayRegions sensors target event lag rest state

theorem replayRegions_keeps (sensors : List Sensor) (target : Response) (event : Band) (lag : Option Form)
    (domains : List Region) (state : Integrated) {result : Integrated}
    (accepted : replayRegions sensors target event lag domains state = some result)
    {r : Region} (recorded : r ∈ state.regions) : r ∈ result.regions := by
  induction domains generalizing state result with
  | nil =>
    have same : state = result := Option.some.inj accepted
    simpa only [same] using recorded
  | cons base rest ih =>
    by_cases positive : 0 < base.integral []
    · rw [replayRegions, if_pos positive] at accepted
      cases prepared : sensors.mapM (prepareSensor base) with
      | none => simp [prepared] at accepted
      | some model =>
        have later : r ∈ (replayRegion base model target event lag state).regions :=
          replayCalibratedRegion_records (partitionCalibration model base) target event lag state.masses state.regions
            r (Or.inl recorded)
        exact ih (replayRegion base model target event lag state)
          (by simpa only [prepared] using accepted) later
    · rw [replayRegions, if_neg positive] at accepted
      exact ih state accepted recorded

private theorem replay_regions_prepared (sensors : List Sensor) (target : Response) (event : Band)
    (lag : Option Form) (domains : List Region) (state : Integrated) {result : Integrated}
    (accepted : replayRegions sensors target event lag domains state = some result)
    {d : Region} (used : d ∈ domains) (positive : 0 < d.integral []) :
    ∃ prepared : List (PreparedSensor d), sensors.mapM (prepareSensor d) = some prepared := by
  induction domains generalizing state with
  | nil => simp at used
  | cons base rest ih =>
    by_cases active : 0 < base.integral []
    · rw [replayRegions,if_pos active] at accepted
      cases ready : sensors.mapM (prepareSensor base) with
      | none => simp [ready] at accepted
      | some prepared =>
        rcases List.mem_cons.mp used with same | later
        · subst d
          exact ⟨prepared,ready⟩
        · exact ih _ (by simpa only [ready] using accepted) later
    · rw [replayRegions,if_neg active] at accepted
      rcases List.mem_cons.mp used with same | later
      · exact False.elim (active (same ▸ positive))
      · exact ih state accepted later

def Integrated.normalize (r : Integrated) (area : ℚ) : Integrated :=
  {r with masses := r.masses.normalize area}

/-- Empty and zero-area cells contribute zero mass. The input prior has one
normalization area even when split across differently calibrated chronology cells. -/
def integrate (domains : List Region) (area : ℚ) (target : Response) (event : Band)
    (sensors : List Sensor) (lag : Option Form) : Option Integrated :=
  if 0 < area ∧ 0 ≤ target.radius ∧ (sensors.all Sensor.fittedOK) = true then
    (replayRegions sensors target event lag domains (initialReplay domains sensors)).map (·.normalize area)
  else none

theorem integrate_valid {domains : List Region} {area : ℚ} {target : Response} {event : Band}
    {sensors : List Sensor} {lag : Option Form} {result : Integrated}
    (accepted : integrate domains area target event sensors lag = some result) :
    0 < area ∧
      (∀ s ∈ sensors, s.fitted = true → s.reading.1 < s.reading.2) ∧
      ∃ replay, replayRegions sensors target event lag domains (initialReplay domains sensors) = some replay ∧
        result = replay.normalize area := by
  by_cases ready : 0 < area ∧ 0 ≤ target.radius ∧
      (sensors.all Sensor.fittedOK) = true
  · rw [integrate, if_pos ready] at accepted
    cases hb : replayRegions sensors target event lag domains (initialReplay domains sensors) with
    | none => simp [hb] at accepted
    | some replay =>
      have widths (s : Sensor) (used : s ∈ sensors) (fitted : s.fitted = true) : s.reading.1 < s.reading.2 := by
        have recorded := List.all_eq_true.mp ready.2.2 s used
        exact (show s.intervalNoiseWidth = none ∧ s.reading.1 < s.reading.2 by
          simpa [Sensor.fittedOK,fitted] using recorded).2
      exact ⟨ready.1, widths, replay, rfl, by simpa [hb] using accepted.symm⟩
  · rw [integrate, if_neg ready] at accepted
    cases accepted

/-- Every fitted density is attached to an actual point-reading instrument.
Interval-only observations can enter as separate censoring events. -/
theorem integrate_fitted_point {domains area target event sensors lag result}
    (accepted : integrate domains area target event sensors lag = some result)
    (s : Sensor) (used : s ∈ sensors) (fitted : s.fitted = true) :
    s.intervalNoiseWidth = none ∧ s.instrumentWidth = readingWidth s.reading := by
  unfold integrate at accepted
  split at accepted
  · rename_i ready
    have ok := List.all_eq_true.mp ready.2.2 s used
    have typed : s.intervalNoiseWidth = none ∧ s.reading.1 < s.reading.2 := by
      simpa [Sensor.fittedOK,fitted] using ok
    exact ⟨typed.1,by simp [Sensor.instrumentWidth,typed.1]⟩
  · contradiction

theorem integrate_records {domains : List Region} {area : ℚ} {target : Response} {event : Band}
    {sensors : List Sensor} {lag : Option Form} {result : Integrated}
    (accepted : integrate domains area target event sensors lag = some result)
    {r : Region} (used : r ∈ domains) : r ∈ result.regions := by
  obtain ⟨_, _, replay, run, rfl⟩ := integrate_valid accepted
  exact replayRegions_keeps sensors target event lag domains (initialReplay domains sensors) run used

theorem integrate_prepared_curve {domains : List Region} {area : ℚ} {target : Response} {event : Band}
    {sensors : List Sensor} {lag : Option Form} {result : Integrated}
    (accepted : integrate domains area target event sensors lag = some result)
    {d : Region} (used : d ∈ domains) (positive : 0 < d.integral []) {sensor : Sensor}
    (registered : sensor ∈ sensors) : Nonempty {p : PreparedCurve d sensor // p.branches ≠ []} := by
  obtain ⟨_,_,replay,run,_⟩ := integrate_valid accepted
  obtain ⟨prepared,selected⟩ :=
    replay_regions_prepared sensors target event lag domains (initialReplay domains sensors) run used positive
  have roster := preparedSensors_source d sensors selected
  obtain ⟨p,_,same⟩ := List.mem_map.mp (roster.symm ▸ registered)
  subst sensor
  exact ⟨⟨p.curve,p.nonempty⟩⟩

theorem integrate_target_radius {domains : List Region} {area : ℚ} {target : Response} {event : Band}
    {sensors : List Sensor} {lag : Option Form} {result : Integrated}
    (accepted : integrate domains area target event sensors lag = some result) : 0 ≤ target.radius := by
  by_contra h
  simp [integrate, h] at accepted

#print axioms Integrated.recorded_integral
#print axioms branchOutput_value
#print axioms PreparedCurve.nominal_branch_ae
#print axioms PreparedCurve.cells_active_ae
#print axioms PreparedCurve.cell_sound
#print axioms partitionCalibration_responses
#print axioms partitionCalibration_roster
#print axioms preparedSensors_source
#print axioms partitionCalibration_active_ae
#print axioms partitionCalibration_setIntegral
#print axioms integrateLocal_replayTotals
#print axioms integrateLocal_records
#print axioms replayCalibratedRegion_totals
#print axioms replayCalibratedRegion_records
#print axioms replayRegions_keeps
#print axioms Sensor.ofCalibration_width
#print axioms integrate_fitted_point
#print axioms integrate_valid
#print axioms integrate_records
#print axioms PreparedCurve.radius_components
#print axioms PreparedCurve.error_sound
#print axioms PreparedCurve.realized_error
end SciCert.UQ.CalibratedPolygonPosterior
