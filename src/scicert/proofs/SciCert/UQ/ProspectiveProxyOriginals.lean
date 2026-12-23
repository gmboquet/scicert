import SciCert.UQ.CalibratedHistoryOriginals
import SciCert.UQ.ProxyPrediction

/-! Predict a previously unmeasured proxy from the fitted histories. The issued
acquisition contains the instrument specification and a probe on the original
latent coordinates. A later reading supplies the only new value in the update. -/
namespace SciCert.UQ.ProspectiveProxyOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (label? named)
open ProxyCalibration (Band)
open ProxyCalibrationOriginals (Transfer)
open CalibratedHistoryOriginals (World Channel)
open ContinuousForwardOriginals (CheckedProbe)

def fitRequest? (q : Value) (wrapperPin target acquisitionPin : String) : Option Value := do
  let f ← object? ["format","model_digest","target_id","acquisition_digest","trajectory_reduction"] q
  literal? "scicert-prospective-proxy-request/1" (← field? f "format")
  literal? wrapperPin (← field? f "model_digest")
  literal? target (← field? f "target_id")
  literal? acquisitionPin (← field? f "acquisition_digest")
  let reduction ← field? f "trajectory_reduction"
  return .object [("format", .string "scicert-calibrated-history-set-request/1"),
    ("model_digest", .string wrapperPin), ("target_id", .string target), ("trajectory_reduction", reduction)]

structure Case (n : Nat) where
  base : World n
  probe : CheckedProbe base.box
  curve : Transfer
  channel : String
  state : String
  quantity : String
  support : String
  datum : String
  timeUnit : String
  family : String
  collection : String
  calibrationPin : String
  age : Band
  outputUnit : Measures.Unit
  instrumentRadius : ℚ
  radiusNonneg : 0 ≤ instrumentRadius
  ageLo : age.1 ≤ (probe.profile.age.range n base.box).1
  ageHi : (probe.profile.age.range n base.box).2 ≤ age.2

def reconstruct (wrapper model law q survey curve : Value) (curves readings : List (String × Value))
    (wrapperPin modelPin lawPin acquisitionPin curvePin target world : String)
    (axes constraints channels : List String) : Option (Case axes.length) := do
  let req ← fitRequest? q wrapperPin target acquisitionPin
  let base ← CalibratedHistoryOriginals.reconstruct wrapper model law req curves readings
    wrapperPin modelPin lawPin target world axes constraints channels
  let a ← object? ["format","channel","quantity","support","unit","time_datum","time_unit","age",
    "absolute_error","probe","calibration_digest","family","collection"] survey
  literal? "scicert-prospective-proxy-acquisition/1" (← field? a "format")
  literal? curvePin (← field? a "calibration_digest")
  let .string timeUnit ← field? a "time_unit" | none
  guard (timeUnit = "s")
  let ch ← label? (← field? a "channel")
  guard (!channels.contains ch)
  let quantity ← label? (← field? a "quantity")
  let support ← label? (← field? a "support")
  let .string datum ← field? a "time_datum" | none
  let .string family ← field? a "family" | none
  let .string collection ← field? a "collection" | none
  guard ([datum, family, collection, acquisitionPin, curvePin].all Measures.digestSyntax)
  let u ← MeasureSource.unit? 256 (← field? a "unit")
  let age ← ProxyCalibrationOriginals.band? (← field? a "age")
  let e ← rational? 256 (← field? a "absolute_error")
  let probeDoc ← field? a "probe"
  let pf ← object? ["state","support","time_datum","age","calibration","structural_error"] probeDoc
  let state ← label? (← field? pf "state")
  literal? support (← field? pf "support")
  literal? datum (← field? pf "time_datum")
  let transfer ← ProxyCalibrationOriginals.readTransfer curve state quantity support datum u.type
  let reader ← ContinuousForwardOriginals.probeReader axes base.box law
  let p ← reader probeDoc transfer.inputType true
  let radius := e * u.scale
  if h : 0 ≤ radius ∧ age.1 ≤ (p.profile.age.range axes.length base.box).1 ∧
      (p.profile.age.range axes.length base.box).2 ≤ age.2 then
    return ⟨base, p, transfer, ch, state, quantity, support, datum, timeUnit, family, collection,
      curvePin, age, u, radius, h.1, h.2.1, h.2.2⟩
  else none

def Case.future {n} (c : Case n) : World n := {c.base with targetProbe := c.probe}

def Case.segments {n} (c : Case n) := ProxyCalibrationOriginals.segmentsOf c.curve.knots
def Case.error {n} (c : Case n) := c.curve.discrepancy + c.instrumentRadius
theorem Case.error_nonneg {n} (c : Case n) : 0 ≤ c.error := add_nonneg c.curve.nonnegative c.radiusNonneg

def Case.exact {n} (c : Case n) := c.future.exact && (c.curve.discrepancy == 0)

def Case.readingPossible {n} (c : Case n) (y : ℝ) : Prop :=
  ∃ x, c.future.realizable true x ∧ ∃ s ∈ c.segments,
    ProxyCalibration.inside (s.x0,s.x1) x ∧ |y - s.value x| ≤ (c.error : ℝ)

def Case.projectInput {n} (c : Case n) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n c.future.prior c.future.target.base c.future.target.coefficients
    c.future.target.radius c.future.sensors tree

def Case.projectReading {n} (c : Case n) (inputs : List Band) := ProxyPrediction.prediction c.segments inputs c.error

theorem reading_enclosed {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (h : c.projectInput tree = some inputs) (y : ℝ) :
    c.readingPossible y → AffineProjection.covers y (c.projectReading inputs) := by
  rintro ⟨x, hx, s, hs, hd, he⟩
  have hc := (CalibratedProjection.check_iff h c.future.target_radius_nonneg x).mpr
    (CalibratedHistoryOriginals.world_enclosed c.future true x hx)
  exact ProxyPrediction.future_reading_mem c.error_nonneg hc hs hd he

theorem reading_exact {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (h : c.projectInput tree = some inputs) (exactCase : c.exact = true) (y : ℝ) :
    c.readingPossible y ↔ AffineProjection.covers y (c.projectReading inputs) := by
  refine ⟨reading_enclosed c tree inputs h y, ?_⟩
  intro hy
  obtain ⟨x, hx, s, hs, hd, he⟩ := (ProxyPrediction.prediction_iff c.segments inputs c.error c.error_nonneg y).mp hy
  have ok : c.future.exact = true := (Bool.and_eq_true_iff.mp exactCase).1
  exact ⟨x, (CalibratedHistoryOriginals.world_exact c.future true x ok).mpr
    ((CalibratedProjection.check_iff h c.future.target_radius_nonneg x).mp hx), s, hs, hd, he⟩

def coversDomain (knots inputs : List Band) : Bool :=
  match CalibratedHistoryOriginals.curveDomain? knots with
  | none => false
  | some d => inputs.all fun p => decide (d.1 ≤ p.1 ∧ p.2 ≤ d.2)

private theorem inside_domain (d : Band) (inputs : List Band) (x : ℝ)
    (ok : inputs.all (fun p => decide (d.1 ≤ p.1 ∧ p.2 ≤ d.2)) = true) :
    AffineProjection.covers x inputs → ProxyCalibration.inside d x := by
  induction inputs with
  | nil => exact False.elim
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hl, hu⟩ : d.1 ≤ p.1 ∧ p.2 ≤ d.2 := of_decide_eq_true hp
    rintro (h | h)
    · exact ⟨(by exact_mod_cast hl : (d.1 : ℝ) ≤ p.1).trans h.1, h.2.trans (by exact_mod_cast hu)⟩
    · exact ih ht h

theorem forecast_domain {n} (c : Case n) (tree : CalibratedProjection.Tree) (inputs : List Band)
    (h : c.projectInput tree = some inputs) (ok : coversDomain c.curve.knots inputs = true)
    (x : ℝ) (hx : c.future.realizable true x) :
    ∃ s ∈ c.segments, ProxyCalibration.inside (s.x0,s.x1) x := by
  have hc := (CalibratedProjection.check_iff h c.future.target_radius_nonneg x).mpr
    (CalibratedHistoryOriginals.world_enclosed c.future true x hx)
  cases hd : CalibratedHistoryOriginals.curveDomain? c.curve.knots with
  | none => simp [coversDomain, hd] at ok
  | some domain =>
    apply CalibratedHistoryOriginals.knots_covered _ domain x hd
    exact inside_domain domain inputs x (by simpa [coversDomain, hd] using ok) hc

structure ReleasedReading (instrumentRadius : ℚ) where
  center : ℚ

def ReleasedReading.bounds {radius} (r : ReleasedReading radius) : Band :=
  (r.center - radius, r.center + radius)

/-- A release must match the acquisition's physical chart, error budget and complete age interval. -/
def Case.readRelease {n} (c : Case n) (reading : Value) : Option (ReleasedReading c.instrumentRadius) := do
  let r ← object? ["format","channel","quantity","support","unit","value","absolute_error","time_unit","time_datum","age"] reading
  literal? "scicert-bounded-channel-observation/4" (← field? r "format")
  literal? c.channel (← field? r "channel")
  literal? c.quantity (← field? r "quantity")
  literal? c.support (← field? r "support")
  literal? c.datum (← field? r "time_datum")
  literal? c.timeUnit (← field? r "time_unit")
  let u ← MeasureSource.unit? 256 (← field? r "unit")
  guard (u.type = c.outputUnit.type ∧ (← ProxyCalibrationOriginals.band? (← field? r "age")) = c.age)
  let center := (← rational? 256 (← field? r "value")) * u.scale + u.offset
  let e := (← rational? 256 (← field? r "absolute_error")) * u.scale
  guard (e = c.instrumentRadius)
  return ⟨center⟩

def Case.releasedChannel {n} (c : Case n) (r : ReleasedReading c.instrumentRadius) :
    Channel c.base.box c.base.centered :=
  let ordered : r.bounds.1 ≤ r.bounds.2 := by
    dsimp [ReleasedReading.bounds]
    linarith [c.radiusNonneg]
  let measurement : ProxyCalibrationOriginals.Result := ⟨c.curve.knots, r.bounds, c.curve.discrepancy, c.age,
    c.curve.inputType, if c.base.centered then "centered-affine-on-age-support/v1" else "drop-quadratic-from-origin/v1",
    c.channel, c.state, c.support, c.datum, c.probe.profile.age.range n c.base.box,
    c.curve.validSegments, ordered, c.curve.nonnegative, c.curve.stages, c.curve.chain, none, none⟩
  ⟨c.probe, measurement, c.ageLo, c.ageHi⟩

def Case.acquiredChannel {n} (c : Case n) (reading : Value) : Option (Channel c.base.box c.base.centered) :=
  (c.readRelease reading).map c.releasedChannel

def centerComparison (isExact containsCenter : Bool) : String :=
  if containsCenter then
    if isExact then "inside-attainable-support" else "inside-outer-enclosure"
  else "outside-predicted-support"

def targetCompatibility (isExact empty : Bool) : String :=
  if empty then "excluded"
  else if isExact then "attainable-with-shared-witness" else "permitted-by-outer-enclosure"

def Case.addChannel {n} (c : Case n) (ch : Channel c.base.box c.base.centered) : World n :=
  {c.base with channels := if ch.sensor.bands.isEmpty then ch :: c.base.channels else c.base.channels ++ [ch]}

def Case.withReading {n} (c : Case n) (reading : Value) : Option (World n) :=
  (c.acquiredChannel reading).map c.addChannel

private theorem readings_after_add {n} (c : Case n) (ch : Channel c.base.box c.base.centered) (x : Fin n → ℝ) :
    (∀ s ∈ (c.addChannel ch).channels, s.compatible x) ↔
      (∀ s ∈ c.base.channels, s.compatible x) ∧ ch.compatible x := by
  change (∀ s ∈ (if ch.sensor.bands.isEmpty then ch :: c.base.channels else c.base.channels ++ [ch]),
    s.compatible x) ↔ _
  split
  · rw [List.forall_mem_cons, and_comm]
  · rw [List.forall_mem_append]
    simp

private theorem released_readingAt {n} (c : Case n) (r : ReleasedReading c.instrumentRadius) (z : ℝ) :
    (c.releasedChannel r).readingAt z ↔ ∃ s ∈ c.segments,
      ProxyCalibration.inside (s.x0,s.x1) z ∧ |(r.center : ℝ) - s.value z| ≤ (c.error : ℝ) := by
  let measurement := (c.releasedChannel r).calibration
  have inverse : (c.releasedChannel r).readingAt z ↔
      ProxyCalibration.fits measurement.segments measurement.outputBand z :=
    (ProxyCalibrationOriginals.components_reading_iff measurement z).symm.trans
      (ProxyCalibrationOriginals.components_iff measurement z)
  rw [inverse]
  change (∃ s ∈ c.segments, ProxyCalibration.inside (s.x0,s.x1) z ∧
    ProxyCalibration.inside (ProxyCalibration.widen r.bounds c.curve.discrepancy) (s.value z)) ↔ _
  have band (v : ℝ) : ProxyCalibration.inside (ProxyCalibration.widen r.bounds c.curve.discrepancy) v ↔
      |(r.center : ℝ) - v| ≤ (c.error : ℝ) := by
    simp only [ProxyCalibration.inside, ProxyCalibration.widen, ReleasedReading.bounds, Case.error,
      Rat.cast_sub, Rat.cast_add, abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  simp_rw [band]

/-- A physical reading-center witness and a physical target witness after release
exist on exactly the same admissible histories, for any registered error radii. -/
theorem released_center_iff_target {n} (c : Case n) {reading : Value}
    {r : ReleasedReading c.instrumentRadius} {w : World n} (hr : c.readRelease reading = some r)
    (hw : c.withReading reading = some w) :
    c.readingPossible (r.center : ℝ) ↔ ∃ y, w.realizable true y := by
  let ch := c.releasedChannel r
  have eq : c.addChannel ch = w := by simpa [Case.withReading, Case.acquiredChannel, hr, ch] using hw
  subst w
  constructor
  · rintro ⟨z, ⟨x, prior, fitted, d, hd, hz⟩, forecast⟩
    have readingAt := (released_readingAt c r z).mpr forecast
    rw [hz] at readingAt
    have accepted : ch.compatible x :=
      ⟨ch.age_in_reading x (c.base.in_box x prior), d, hd, readingAt⟩
    have allChannels := (readings_after_add c ch x).mpr ⟨fitted rfl, accepted⟩
    refine ⟨c.base.targetProbe.profile.reference x 0, x, prior, fun _ => allChannels, 0, ?_, rfl⟩
    change |(0 : ℝ)| ≤ (c.base.targetProbe.profile.structural : ℝ)
    rw [abs_zero]
    exact_mod_cast c.base.targetProbe.structuralNonneg
  · rintro ⟨_, x, prior, compatible, _⟩
    obtain ⟨fitted, acquired⟩ := (readings_after_add c ch x).mp (compatible rfl)
    obtain ⟨_, d, hd, readingAt⟩ := acquired
    let z := c.probe.profile.reference x d
    exact ⟨z, ⟨x, prior, fun _ => fitted, d, hd, rfl⟩, (released_readingAt c r z).mp readingAt⟩

/-- Dropping the released reading retains the very same assignment, target and structural discrepancy. -/
theorem update_subset {n} {c : Case n} {reading : Value} {w : World n}
    (h : c.withReading reading = some w) (y : ℝ) : w.realizable true y → c.base.realizable true y := by
  cases hc : c.acquiredChannel reading with
  | none => simp [Case.withReading, hc] at h
  | some ch =>
    have hw : c.addChannel ch = w := by simpa [Case.withReading, hc] using h
    subst w
    rintro ⟨x, prior, compatible, d, bound, target⟩
    refine ⟨x, prior, ?_, d, bound, target⟩
    intro fit sensor member
    apply compatible fit sensor
    change sensor ∈ (if ch.sensor.bands.isEmpty then ch :: c.base.channels else c.base.channels ++ [ch])
    split
    · exact List.mem_cons_of_mem _ member
    · exact List.mem_append_left _ member

#print axioms reading_enclosed
#print axioms reading_exact
#print axioms forecast_domain
#print axioms update_subset
#print axioms released_center_iff_target

end SciCert.UQ.ProspectiveProxyOriginals
