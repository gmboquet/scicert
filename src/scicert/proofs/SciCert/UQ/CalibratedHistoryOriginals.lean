import SciCert.Wire.StableSort
import SciCert.Statistics.ContinuousForwardOriginals
import SciCert.UQ.ProxyCalibrationOriginals
import SciCert.UQ.CalibratedProjection
import SciCert.UQ.TriangularHistoryEnvelope

/-! Original physical laws, calibration curves and dated readings for shared-history
set projection. The real reference model evaluates all ages, states and additive
calibrations at a single nuisance assignment within each world. -/
namespace SciCert.UQ.CalibratedHistoryOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (Fields inventory label? priorRows)
open AffineFeasibility (Row Fits entry)
open ContinuousForwardOriginals (Form Profile Response CheckedProbe InBox Satisfies)
open ProxyCalibration (Band)
open scoped BigOperators

private def mid {n} (p : Profile) (box : Fin n → Band) : ℚ :=
  let a := p.age.range n box
  (a.1 + a.2) / 2 - p.start

private def span {n} (p : Profile) (box : Fin n → Band) : ℚ :=
  let a := p.age.range n box
  (a.2 - a.1) / 2

/-- Both rational reductions use elapsed time in the original law's seconds. -/
def response {n} (centered : Bool) (box : Fin n → Band) (p : Profile) : Response :=
  if centered then
    let a := p.age.range n box
    let m := mid p box
    let s := span p box
    let f := Form.sample n p.initial p.age p.calibration p.start (p.rate + 2*p.curvature*m)
    ⟨f.base + p.curvature * (s^2/2 - m^2), f.coefficients, a.1, a.2,
     |p.curvature| * s^2/2, p.structural, none⟩
  else p.summary box none

private theorem radius_nonnegative {n} {box : Fin n → Band} (centered : Bool) (p : CheckedProbe box) :
    0 ≤ (response centered box p.profile).radius := by
  have hs := p.structuralNonneg
  cases centered <;> simp [response, Profile.summary, Response.radius, ContinuousForwardOriginals.reductionRadius] <;>
    positivity

noncomputable def signal {n} (r : Response) (x : Fin n → ℝ) : ℝ :=
  AffineProjection.value n r.base r.coefficients x

theorem response_encloses {n} {box : Fin n → Band} (centered : Bool)
    (probe : CheckedProbe box) (x : Fin n → ℝ) (d : ℝ) (hx : InBox box x)
    (hd : |d| ≤ (probe.profile.structural : ℝ)) :
    |probe.profile.reference x d - signal (response centered box probe.profile) x| ≤
      ((response centered box probe.profile).radius : ℝ) := by
  cases centered
  · exact ContinuousForwardOriginals.profile_reference_enclosed probe.profile box none x d hx probe.clockStart hd
  · let p := probe.profile
    let elapsed := p.age.value x - (p.start : ℝ)
    let m : ℝ := mid p box
    let s : ℝ := span p box
    have ha := ContinuousForwardOriginals.affine_age_bounds p.age box x hx
    have hms : |elapsed - m| ≤ s := by
      rw [abs_le]
      dsimp [elapsed, m, s, mid, span]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    have he := TriangularHistoryEnvelope.centered_quadratic_error (curvature := (p.curvature : ℝ)) hms
    let rate := p.rate + 2*p.curvature*mid p box
    let f := Form.sample n p.initial p.age p.calibration p.start rate
    have hline : signal (response true box p) x =
        p.initial.value x + (rate : ℝ)*elapsed + p.calibration.value x +
          (p.curvature : ℝ)*(s^2/2 - m^2) := by
      have hv := ContinuousForwardOriginals.nominal_composition p.initial p.age p.calibration p.start rate x
      change ((f.base + p.curvature*((span p box)^2/2 - (mid p box)^2) : ℚ) : ℝ) +
        (∑ j : Fin n, (entry f.coefficients j : ℝ) * x j) = _
      have hv' : (f.base : ℝ) + (∑ j : Fin n, (entry f.coefficients j : ℝ)*x j) =
          p.initial.value x + (rate : ℝ)*elapsed + p.calibration.value x := hv
      dsimp [s,m]
      push_cast
      linarith
    have hdiff : p.reference x d - signal (response true box p) x =
        (p.curvature : ℝ)*(elapsed^2 - (2*m*elapsed - m^2 + s^2/2)) + d := by
      rw [hline]
      dsimp [Profile.reference, elapsed, rate, m, s]
      push_cast
      ring
    change |p.reference x d - signal (response true box p) x| ≤
      ((|p.curvature| * (span p box)^2/2 + p.structural : ℚ) : ℝ)
    rw [hdiff]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add he hd)

private def axisRow {n : Nat} (j : Fin n) (a bound : ℚ) : Row :=
  ⟨List.ofFn (fun i : Fin n => if i = j then a else 0), bound⟩

/-- Upper, lower for each registered axis, followed by named restrictions. -/
def boxPrior {n} (box : Fin n → Band) (extra : List Row) : List Row :=
  (List.ofFn fun j => [axisRow j 1 (box j).2, axisRow j (-1) (-(box j).1)]).flatten ++ extra

private theorem axis_satisfies {n : Nat} (x : Fin n → ℝ) (j : Fin n) (a b : ℚ) :
    Satisfies x (axisRow j a b) ↔ (a : ℝ)*x j ≤ (b : ℝ) := by
  have term (k : Fin n) : (entry (axisRow j a b).coeffs k : ℝ)*x k =
      if k = j then (a : ℝ)*x k else 0 := by
    by_cases same : k = j <;> simp [axisRow, entry, same]
  change ((∑ k : Fin n, (entry (axisRow j a b).coeffs k : ℝ) * x k) ≤ (b : ℝ)) ↔ _
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem box_prior_iff {n} (box : Fin n → Band) (extra : List Row) (x : Fin n → ℝ) :
    Fits n (boxPrior box extra) x ↔ InBox box x ∧ ∀ r ∈ extra, Satisfies x r := by
  have fits (rows : List Row) : Fits n rows x ↔ ∀ r ∈ rows, Satisfies x r := by
    constructor
    · intro h r hr
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
      exact h i
    · intro h i
      exact h _ (List.get_mem _ i)
  rw [fits]
  unfold boxPrior
  rw [List.forall_mem_append,List.forall_mem_flatten,List.forall_mem_ofFn_iff]
  simp [axis_satisfies,InBox,and_comm]

theorem box_from_prior {n} (box : Fin n → Band) (extra : List Row)
    (x : Fin n → ℝ) (h : Fits n (boxPrior box extra) x) : InBox box x :=
  ((box_prior_iff box extra x).mp h).1

structure Channel {n} (box : Fin n → Band) (centered : Bool) where
  probe : CheckedProbe box
  calibration : ProxyCalibrationOriginals.Result
  ageLo : calibration.ageBand.1 ≤ (probe.profile.age.range n box).1
  ageHi : (probe.profile.age.range n box).2 ≤ calibration.ageBand.2

def Channel.name {n box centered} (c : @Channel n box centered) := c.calibration.channel
def Channel.response {n box centered} (c : @Channel n box centered) :=
  CalibratedHistoryOriginals.response centered box c.probe.profile

theorem Channel.radius_nonneg {n box centered} (c : @Channel n box centered) : 0 ≤ c.response.radius :=
  radius_nonnegative centered c.probe

def Channel.sensor {n box centered} (c : @Channel n box centered) : CalibratedProjection.Sensor :=
  ⟨c.response.base, c.response.coefficients, AffineProjection.normalize
    (c.calibration.components.map (fun p => ProxyCalibration.widen p c.response.radius))⟩

structure World (n : Nat) where
  box : Fin n → Band
  restrictions : List Row
  centered : Bool
  targetProbe : CheckedProbe box
  channels : List (Channel box centered)

def World.prior {n} (w : World n) := boxPrior w.box w.restrictions
theorem World.in_box {n} (w : World n) (x : Fin n → ℝ) (h : Fits n w.prior x) : InBox w.box x :=
  box_from_prior w.box w.restrictions x h

def World.target {n} (w : World n) := response w.centered w.box w.targetProbe.profile
theorem World.target_radius_nonneg {n} (w : World n) : 0 ≤ w.target.radius :=
  radius_nonnegative w.centered w.targetProbe

def World.sensors {n} (w : World n) := w.channels.map Channel.sensor

def World.exact {n} (w : World n) : Bool :=
  (w.target.radius == 0) && w.channels.all fun c => (c.response.radius == 0) && (c.calibration.discrepancy == 0)

private def interval? (v : Value) : Option Band := do
  let .array [a,b] := v | none
  let lo ← rational? 256 a
  let hi ← rational? 256 b
  guard (lo ≤ hi)
  return (lo,hi)

def reconstruct (wrapper model law request : Value) (curves readings : List (String × Value))
    (modelPin physicalPin lawPin targetId world : String) (axes constraints channels : List String) :
    Option (World axes.length) := do
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
                   "nuisance_constraints","channels","worlds","probes"] model
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  let bounds ← inventory (← field? m "nuisance_bounds") axes 1
  let bs ← axes.mapM fun a => do interval? (← field? bounds a)
  let box : Fin axes.length → Band := fun j => bs[j.val]?.getD (0,0)
  let cs ← inventory (← field? m "nuisance_constraints") constraints 0
  let rows ← priorRows axes constraints bounds cs
  let extra := rows.drop (2 * axes.length)
  guard (rows = boxPrior box extra)
  let entries ← inventory (← field? m "channels") channels 1
  let w ← object? ["format","physical_model","calibrations"] wrapper
  let curveIds ← object? channels (← field? w "calibrations")
  let req ← object? ["format","model_digest","target_id","trajectory_reduction"] request
  let .string reduction ← field? req "trajectory_reduction" | none
  let centered := reduction == "centered-affine-on-age-support/v1"
  let probes ← object? ["target","channels"] (← field? m "probes")
  let rawChannels ← object? channels (← field? probes "channels")
  let readProbe ← ContinuousForwardOriginals.probeReader axes box law
  let target ← readProbe (← field? probes "target") chart.type false
  let cs ← channels.mapM fun ch => do
    let entry ← object? ["quantity","unit","support","source"] (← field? entries ch)
    let .string curveId ← field? curveIds ch | none
    let .string readingId ← field? entry "source" | none
    let calibration ← ProxyCalibrationOriginals.reconstruct wrapper model (← curves.lookup curveId)
      (← readings.lookup readingId) request modelPin physicalPin curveId readingId targetId ch
    guard (calibration.reduction = reduction)
    guard (ProxyCalibrationOriginals.admitInputChart model law calibration world lawPin)
    let probe ← readProbe (← field? rawChannels ch) calibration.inputType true
    if h : calibration.ageBand.1 ≤ (probe.profile.age.range axes.length box).1 ∧
           (probe.profile.age.range axes.length box).2 ≤ calibration.ageBand.2 then
      let c : Channel box centered := ⟨probe, calibration, h.1, h.2⟩
      return (c, curveId, readingId)
    else none
  let curvePins := curves.map Prod.fst
  let readingPins := readings.map Prod.fst
  guard (curvePins.Nodup ∧ curvePins.all (fun k => cs.any fun row => row.2.1 == k))
  guard (readingPins.Nodup ∧ readingPins.all (fun k => cs.any fun row => row.2.2 == k))
  let order (a b : Channel box centered) : Bool :=
    if a.sensor.bands.length = b.sensor.bands.length then decide (a.name ≤ b.name)
    else decide (a.sensor.bands.length < b.sensor.bands.length)
  return ⟨box, extra, centered, target, (cs.map Prod.fst).stableSort order⟩

/-- The actual latent input belongs to a segment's closed domain. Its
calibrated output admits a reading in the measured band and the original
curve's output-discrepancy envelope. -/
def Channel.readingAt {n box centered} (c : @Channel n box centered) (input : ℝ) : Prop :=
  ∃ s ∈ c.calibration.segments, ProxyCalibration.inside (s.x0,s.x1) input ∧
    ∃ v : ℝ, ProxyCalibration.inside c.calibration.readingBand v ∧
      |v - s.value input| ≤ (c.calibration.discrepancy : ℝ)

def Channel.compatible {n box centered} (c : @Channel n box centered) (x : Fin n → ℝ) : Prop :=
  ProxyCalibration.inside c.calibration.ageBand (c.probe.profile.age.value x) ∧
    ∃ d : ℝ, |d| ≤ (c.probe.profile.structural : ℝ) ∧ c.readingAt (c.probe.profile.reference x d)

theorem Channel.age_in_reading {n box centered} (c : @Channel n box centered) (x : Fin n → ℝ)
    (hx : InBox box x) : ProxyCalibration.inside c.calibration.ageBand (c.probe.profile.age.value x) := by
  have h := ContinuousForwardOriginals.affine_age_bounds c.probe.profile.age box x hx
  exact ⟨(by exact_mod_cast c.ageLo : (c.calibration.ageBand.1 : ℝ) ≤
           ((c.probe.profile.age.range n box).1 : ℝ)).trans h.1,
         h.2.trans (by exact_mod_cast c.ageHi)⟩

/-- Physical target and conditioned readings at one shared real nuisance assignment. -/
def World.realizable {n} (w : World n) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, Fits n w.prior x ∧
    (conditioned = true → ∀ c ∈ w.channels, c.compatible x) ∧
    ∃ d : ℝ, |d| ≤ (w.targetProbe.profile.structural : ℝ) ∧ y = w.targetProbe.profile.reference x d

def World.possible {n} (w : World n) (conditioned : Bool) (y : ℝ) : Prop :=
  CalibratedProjection.possible n w.prior w.target.base w.target.coefficients w.target.radius
    (if conditioned then w.sensors else []) y

private theorem covers_iff (x : ℝ) (bands : List Band) :
    AffineProjection.covers x bands ↔ ∃ b ∈ bands, ProxyCalibration.inside b x := by
  induction bands with
  | nil => simp [AffineProjection.covers]
  | cons b bs ih =>
    simp only [AffineProjection.covers, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨p, mem, h⟩)
      · exact ⟨b, Or.inl rfl, h⟩
      · exact ⟨p, Or.inr mem, h⟩
    · rintro ⟨q, (rfl | mem), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, mem, h⟩

theorem Channel.enclosed {n box centered} (c : @Channel n box centered) (x : Fin n → ℝ)
    (hx : InBox box x) (actual : c.compatible x) :
    AffineProjection.covers (signal c.response x) c.sensor.bands := by
  obtain ⟨_, d, hd, reading⟩ := actual
  have h := (ProxyCalibrationOriginals.components_reading_iff c.calibration _).mpr reading
  obtain ⟨b, member, inside⟩ := (covers_iff _ _).mp h
  have bound := response_encloses centered c.probe x d hx hd
  change AffineProjection.covers _ (AffineProjection.normalize _)
  rw [AffineProjection.covers_normalize, covers_iff]
  refine ⟨_, List.mem_map.mpr ⟨b,member,rfl⟩, ?_⟩
  apply ProxyCalibration.target_enclosed inside
  rwa [abs_sub_comm]

private theorem zero_reference {n box} (centered : Bool) (p : @CheckedProbe n box)
    (x : Fin n → ℝ) (hx : InBox box x) (hz : (response centered box p.profile).radius = 0) :
    p.profile.reference x 0 = signal (response centered box p.profile) x := by
  have hd : |(0 : ℝ)| ≤ (p.profile.structural : ℝ) := by
    rw [abs_zero]
    exact_mod_cast p.structuralNonneg
  have h := response_encloses centered p x 0 hx hd
  rw [hz, Rat.cast_zero, abs_nonpos_iff] at h
  exact sub_eq_zero.mp h

theorem Channel.exact_reading {n box centered} (c : @Channel n box centered) (x : Fin n → ℝ)
    (hx : InBox box x) (hz : c.response.radius = 0)
    (h : AffineProjection.covers (signal c.response x) c.sensor.bands) : c.compatible x := by
  have hr : AffineProjection.covers (signal c.response x) c.calibration.components := by
    simpa [Channel.sensor, AffineProjection.covers_normalize, hz, ProxyCalibration.widen_zero] using h
  refine ⟨c.age_in_reading x hx, 0, ?_, ?_⟩
  · rw [abs_zero]; exact_mod_cast c.probe.structuralNonneg
  · rw [zero_reference centered c.probe x hx hz]
    exact (ProxyCalibrationOriginals.components_reading_iff c.calibration _).mp hr

theorem world_enclosed {n} (w : World n) (conditioned : Bool) (y : ℝ) :
    w.realizable conditioned y → w.possible conditioned y := by
  rintro ⟨x, prior, hc, d, hd, hy⟩
  have hx := box_from_prior w.box w.restrictions x prior
  refine ⟨x, ⟨prior, ?_⟩, ?_⟩
  · cases conditioned with
    | false => simp
    | true =>
      intro s member
      obtain ⟨c, used, rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map Channel.sensor from member)
      exact c.enclosed x hx (hc rfl c used)
  · rw [hy]
    exact response_encloses w.centered w.targetProbe x d hx hd

theorem world_exact {n} (w : World n) (conditioned : Bool) (y : ℝ) (h : w.exact = true) :
    w.realizable conditioned y ↔ w.possible conditioned y := by
  refine ⟨world_enclosed w conditioned y, ?_⟩
  have hz : w.target.radius = 0 ∧ ∀ c ∈ w.channels, c.response.radius = 0 ∧ c.calibration.discrepancy = 0 := by
    simpa only [World.exact, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using h
  rintro ⟨x, ⟨prior, sensors⟩, hy⟩
  have hx := box_from_prior w.box w.restrictions x prior
  refine ⟨x, prior, ?_, 0, ?_, ?_⟩
  · rintro rfl c used
    exact c.exact_reading x hx (hz.2 c used).1 (sensors c.sensor (List.mem_map.mpr ⟨c,used,rfl⟩))
  · rw [abs_zero]; exact_mod_cast w.targetProbe.structuralNonneg
  · rw [hz.1, Rat.cast_zero, abs_nonpos_iff] at hy
    exact (sub_eq_zero.mp hy).trans (zero_reference w.centered w.targetProbe x hx hz.1).symm

/-- A bound on the original prior's affine input extrema transfers to the
actual physical sensor input, including its structural and reduction error. -/
theorem Channel.prior_input_enclosed {n box centered} (c : @Channel n box centered)
    (extrema : Band) (x : Fin n → ℝ) (d : ℝ) (hx : InBox box x)
    (hd : |d| ≤ (c.probe.profile.structural : ℝ))
    (he : AffineProjection.inside (AffineProjection.value n c.response.base c.response.coefficients x) extrema) :
    ProxyCalibration.inside (ProxyCalibration.widen extrema c.response.radius) (c.probe.profile.reference x d) :=
  ProxyCalibration.target_enclosed he (response_encloses centered c.probe x d hx hd)

private def lastInput (b : Band) : List Band → ℚ
  | [] => b.1
  | c :: cs => lastInput c cs

def curveDomain? : List Band → Option Band
  | a :: b :: cs => some (a.1, lastInput b cs)
  | _ => none

private theorem between_knots (a b : Band) (tail : List Band) (x : ℝ)
    (left : (a.1 : ℝ) ≤ x) (right : x ≤ (lastInput b tail : ℝ)) :
    ∃ s ∈ ProxyCalibrationOriginals.segmentsOf (a :: b :: tail), ProxyCalibration.inside (s.x0,s.x1) x := by
  induction tail generalizing a b with
  | nil =>
    exact ⟨⟨a.1,b.1,a.2,b.2⟩, by simp [ProxyCalibrationOriginals.segmentsOf], left, right⟩
  | cons c cs ih =>
    by_cases here : x ≤ (b.1 : ℝ)
    · exact ⟨⟨a.1,b.1,a.2,b.2⟩, by simp [ProxyCalibrationOriginals.segmentsOf], left, here⟩
    · obtain ⟨s, member, domain⟩ := ih b c (le_of_not_ge here) right
      exact ⟨s, List.mem_cons_of_mem _ member, domain⟩

theorem knots_covered (knots : List Band) (domain : Band) (x : ℝ)
    (hd : curveDomain? knots = some domain) (hx : ProxyCalibration.inside domain x) :
    ∃ s ∈ ProxyCalibrationOriginals.segmentsOf knots, ProxyCalibration.inside (s.x0,s.x1) x := by
  cases hk : knots with
  | nil => simp [hk, curveDomain?] at hd
  | cons a tail =>
    cases tail with
    | nil => simp [hk, curveDomain?] at hd
    | cons b cs =>
      have eq : (a.1, lastInput b cs) = domain := by simpa [hk, curveDomain?] using hd
      subst domain
      exact between_knots a b cs x hx.1 hx.2

theorem domain_covered (r : ProxyCalibrationOriginals.Result) (domain : Band) (x : ℝ)
    (hd : curveDomain? r.knots = some domain) (hx : ProxyCalibration.inside domain x) :
    ∃ s ∈ r.segments, ProxyCalibration.inside (s.x0,s.x1) x := knots_covered r.knots domain x hd hx

/-- Every admissible actual physical input lies on at least one segment. The
numeric certificate ranges over the entire original prior, before fitting. -/
theorem World.channel_covered {n} (w : World n) (c : Channel w.box w.centered)
    (tree : CalibratedProjection.Tree) (enclosure domain : Band)
    (h : CalibratedProjection.check n w.prior c.response.base c.response.coefficients
      c.response.radius [] tree = some [enclosure])
    (hk : curveDomain? c.calibration.knots = some domain)
    (hl : domain.1 ≤ enclosure.1) (hu : enclosure.2 ≤ domain.2)
    (x : Fin n → ℝ) (hx : Fits n w.prior x) (d : ℝ) (hd : |d| ≤ (c.probe.profile.structural : ℝ)) :
    ∃ s ∈ c.calibration.segments, ProxyCalibration.inside (s.x0,s.x1) (c.probe.profile.reference x d) := by
  have nominal : CalibratedProjection.possible n w.prior c.response.base c.response.coefficients
      c.response.radius [] (c.probe.profile.reference x d) :=
    ⟨x, ⟨hx, by simp⟩, response_encloses w.centered c.probe x d (w.in_box x hx) hd⟩
  have covered := (CalibratedProjection.check_iff h c.radius_nonneg _).mpr nominal
  have inside : AffineProjection.inside (c.probe.profile.reference x d) enclosure := by
    simpa [AffineProjection.covers] using covered
  apply domain_covered c.calibration domain _ hk
  exact ⟨(by exact_mod_cast hl : (domain.1 : ℝ) ≤ enclosure.1).trans inside.1,
         inside.2.trans (by exact_mod_cast hu)⟩

#print axioms response_encloses
#print axioms world_enclosed
#print axioms world_exact
#print axioms Channel.prior_input_enclosed
#print axioms World.channel_covered
end SciCert.UQ.CalibratedHistoryOriginals
