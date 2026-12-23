import SciCert.Wire.StableSort
import SciCert.UQ.CoupledHistoryOriginals
import SciCert.UQ.CalibratedPosteriorSensors
import SciCert.UQ.CalibratedPosteriorStudyBounds

/-! Likelihood integrals for coupled ODE histories reconstructed from original laws,
dated instrument readings, calibration curves, solver steps and finite history priors. -/
namespace SciCert.UQ.CoupledPosteriorOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated Sensor PreparedCurve branchOutput)
open CoupledHistoryOriginals (World Channel)
open CalibratedPosteriorMixture (Prior)
open CalibratedPosteriorBounds (Direction Contains)
open MeasureTheory

/-- A one-dimensional source is integrated over a unit-width dummy axis. -/
def planarAge (n : Nat) (a : ContinuousForwardOriginals.Form) : Form :=
  ⟨a.base,AffineFeasibility.entry a.coefficients 0,
    if n = 1 then 0 else AffineFeasibility.entry a.coefficients 1⟩

def clocks {n} (x : Fin 2 → ℝ) (j : Fin n) := if j.val = 0 then x 0 else x 1

theorem planar_age_value {n} (hn : n = 1 ∨ n = 2) (a : ContinuousForwardOriginals.Form) (x : Fin 2 → ℝ) :
    (planarAge n a).realValue x = a.value (clocks x : Fin n → ℝ) := by
  rcases hn with rfl | rfl
  · simp [planarAge,Form.realValue,ContinuousForwardOriginals.Form.value,clocks,Fin.sum_univ_succ]
  · simp [planarAge,Form.realValue,ContinuousForwardOriginals.Form.value,clocks,Fin.sum_univ_two,add_assoc]

def ageLag (n : Nat) (first second : ContinuousForwardOriginals.Form) : Form :=
  (planarAge n second).minus (planarAge n first)

theorem original_lag_value {n} (hn : n = 1 ∨ n = 2) (first second : ContinuousForwardOriginals.Form)
    (x : Fin 2 → ℝ) : (ageLag n first second).realValue x =
    second.value (clocks x : Fin n → ℝ) - first.value (clocks x : Fin n → ℝ) := by
  rw [← planar_age_value hn second x, ← planar_age_value hn first x]
  simp only [ageLag,Form.minus,Form.realValue,Rat.cast_sub]
  ring

theorem first_before_iff {n} (hn : n = 1 ∨ n = 2) (first second : ContinuousForwardOriginals.Form)
    (x : Fin 2 → ℝ) : 0 < (ageLag n first second).realValue x ↔
    first.value (clocks x : Fin n → ℝ) < second.value (clocks x : Fin n → ℝ) := by
  rw [original_lag_value hn]; exact sub_pos

theorem tie_iff {n} (hn : n = 1 ∨ n = 2) (first second : ContinuousForwardOriginals.Form)
    (x : Fin 2 → ℝ) : (ageLag n first second).realValue x = 0 ↔
    first.value (clocks x : Fin n → ℝ) = second.value (clocks x : Fin n → ℝ) := by
  rw [original_lag_value hn, sub_eq_zero]; exact eq_comm

theorem reverse_lag (n : Nat) (first second : ContinuousForwardOriginals.Form) :
    (ageLag n first second).reverse = ageLag n second first := by
  unfold ageLag Form.reverse Form.scale Form.minus
  congr 1 <;> ring

/-- Strict integration clips on elapsed clock time; reversing the arguments gives
the reverse event, with no boundary mass included in either strict direction. -/
theorem original_strict_integral {n} (hn : n = 1 ∨ n = 2) (first second : ContinuousForwardOriginals.Form)
    (r : Region) (fs : List Form) (base : r.verified = true)
    (valid : (AffineEventIntegral.strictPlan r (ageLag n first second)).valid = true) :
    ((AffineEventIntegral.strictPlan r (ageLag n first second)).evaluate r fs (some (r.integral fs)) : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows ∩ {x | first.value (clocks (n := n) x) < second.value (clocks (n := n) x)},
        AffineTriangleFan.factorValue fs x := by
  have domain : AffineEventIntegral.strictDomain r (ageLag n first second) =
      AffineRegionBounds.domain r.rows ∩ {x | first.value (clocks (n := n) x) < second.value (clocks (n := n) x)} := by
    ext x
    exact and_congr_right fun _ => first_before_iff hn first second x
  rw [AffineEventIntegral.strict_integral r _ fs _ (fun _ h => (Option.some.inj h).symm) base valid,domain]

theorem original_tie_integral {n} (hn : n = 1 ∨ n = 2) (first second : ContinuousForwardOriginals.Form)
    (r : Region) (fs : List Form) (base : r.verified = true) :
    (AffineEventIntegral.tieMass (ageLag n first second) (r.integral fs) : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows ∩ {x | first.value (clocks (n := n) x) = second.value (clocks (n := n) x)},
        AffineTriangleFan.factorValue fs x := by
  have line : AffineRegionBounds.line (ageLag n first second) =
      {x | first.value (clocks (n := n) x) = second.value (clocks (n := n) x)} := by
    ext x
    exact tie_iff hn first second x
  rw [AffineEventIntegral.tie_integral r _ fs base,line]

def orderLag? {n} (w : World n) (order : Option (String × String)) : Option (Option Form) := do
  match order with
  | none => return none
  | some (first,second) =>
    guard (first ≠ second)
    let a ← w.channels.find? (fun c => c.name == first)
    let b ← w.channels.find? (fun c => c.name == second)
    guard (a.calibration.timeDatum = w.datum ∧ b.calibration.timeDatum = w.datum)
    return some (ageLag n a.probe.age b.probe.age)

/-- Recover the two named original clocks and their shared datum from successful
registration of a precedence query in this physical world. -/
theorem original_order_lag {n} (w : World n) (first second : String) (lag : Form)
    (registered : orderLag? w (some (first,second)) = some (some lag)) :
    first ≠ second ∧ ∃ a b,
      w.channels.find? (fun c => c.name == first) = some a ∧
      w.channels.find? (fun c => c.name == second) = some b ∧
      a.calibration.timeDatum = w.datum ∧ b.calibration.timeDatum = w.datum ∧
      lag = ageLag n a.probe.age b.probe.age := by
  by_cases distinct : first ≠ second
  · refine ⟨distinct,?_⟩
    cases ha : w.channels.find? (fun c => c.name == first) with
    | none => simp [orderLag?,distinct,ha] at registered
    | some a =>
      cases hb : w.channels.find? (fun c => c.name == second) with
      | none => simp [orderLag?,distinct,ha,hb] at registered
      | some b =>
        by_cases clocksMatch : a.calibration.timeDatum = w.datum ∧ b.calibration.timeDatum = w.datum
        · have eq : ageLag n a.probe.age b.probe.age = lag := by
            simpa [orderLag?,distinct,ha,hb,clocksMatch] using registered
          exact ⟨a,b,rfl,rfl,clocksMatch.1,clocksMatch.2,eq.symm⟩
        · simp [orderLag?,distinct,ha,hb,clocksMatch] at registered
  · simp [orderLag?,distinct] at registered

def sensorOf {n m law box start h steps} (c : @Channel n m law box start h steps) (fitted : Bool) : Sensor :=
  CalibratedPolygonPosterior.Sensor.ofCalibration c.name (CalibratedPosteriorSensors.response c.response) c.calibration fitted

/-- Every solution of the original ODE obeys the propagated sensor bound at its
shared registered age. The planar coordinate has the same nominal affine response,
including when one physical coordinate is extruded by a nuisance-free unit interval. -/
theorem original_sensor_error {n m law box start h steps region fitted}
    (c : @Channel n m law box start h steps) (p : PreparedCurve region (sensorOf c fitted))
    (z : Fin n → ℝ) (x : Fin 2 → ℝ) (Y : ℝ → Fin m → ℝ)
    (hr : x ∈ AffineRegionBounds.domain region.rows)
    (hz : ContinuousForwardOriginals.InBox box z) (flow : law.Physical h steps z Y)
    (coordinates : (CalibratedPosteriorSensors.form c.response).realValue x =
      AffineProjection.value n c.response.base c.response.coefficients z)
    (s t : ProxyCalibration.Segment) (ns : s ∈ p.branches) (actual : t ∈ c.calibration.segments)
    (nominal : ProxyCalibration.inside (s.x0,s.x1) ((CalibratedPosteriorSensors.form c.response).realValue x))
    (d y : ℝ) (hd : |d| ≤ (c.probe.structural : ℝ))
    (position : ProxyCalibration.inside (t.x0,t.x1) (CoupledHistoryOriginals.signal c.probe z Y d))
    (sensor : |y - t.value (CoupledHistoryOriginals.signal c.probe z Y d)| ≤ (c.calibration.discrepancy : ℝ)) :
    |y - (branchOutput (CalibratedPosteriorSensors.form c.response) s).realValue x| ≤ (p.radius : ℝ) := by
  have registered : t ∈ p.segments := by
    change t ∈ ProxyCalibrationOriginals.segmentsOf (p.first :: p.rest)
    rw [← p.original]
    exact actual
  have bound : |CoupledHistoryOriginals.signal c.probe z Y d -
      (CalibratedPosteriorSensors.form c.response).realValue x| ≤ (c.response.radius : ℝ) := by
    rw [coordinates]
    exact CoupledHistoryOriginals.probe_enclosed c.probe z Y hz flow d hd
  exact p.error_sound x hr s t ns registered nominal (CoupledHistoryOriginals.signal c.probe z Y d)
    y position bound sensor

structure WorldIntegrals where
  name : String
  lawPin : String
  base : Region
  area : ℚ
  eventBand : Band
  integral : Integrated
  zeroDefect : Bool
  target : ContinuousForwardOriginals.Response
  sensors : List (String × (ContinuousForwardOriginals.Response × ℚ))
  lag : Option Form
  deriving DecidableEq

def WorldIntegrals.exact (w : WorldIntegrals) := w.integral.exact && w.zeroDefect

def WorldIntegrals.physicalRadiiZero (w : WorldIntegrals) : Bool :=
  (w.target.radius == 0) && w.sensors.all fun c => c.2.1.radius == 0

def integrateWorld {n} (name lawPin : String) (w : World n) (event : Band) (withheld : List String)
    (order : Option (String × String) := none) :
    Option WorldIntegrals := do
  let base ← CalibratedPosteriorStudy.physicalDomain w.box w.restrictions
  let area := base.integral []
  guard (0 < area)
  let channels := w.channels.stableSort (fun a b => a.name ≤ b.name)
  let names := channels.map (fun c => c.name)
  guard (withheld.Nodup ∧ ∀ k ∈ withheld, k ∈ names)
  let sensors := channels.map (fun c => sensorOf c (!(withheld.contains c.name)))
  let lag ← orderLag? w order
  let integral ← CalibratedPolygonPosterior.integrate [base] area (CalibratedPosteriorSensors.response w.target)
    event sensors lag
  return ⟨name,lawPin,base,area,event,integral,w.zeroDefect,w.target,
    channels.map (fun c => (c.name,(c.response,c.calibration.discrepancy))),lag⟩

structure Reconstruction where
  worlds : List WorldIntegrals
  priors : List (String × Prior)
  withheld : List String
  eventBand : Band
  steps : Nat
  order : Option (String × String)
  deriving DecidableEq

structure LagWindowRegistration where
  first : String
  second : String
  band : Band
  deriving DecidableEq

/-- Elapsed seconds of the second registered reading minus those of the first. -/
def lagWindow? (request : Value) : Option LagWindowRegistration := do
  let fs ← object? ["format","model_digest","target_id","steps","law","history_priors","event",
    "withheld_channels","lag_window"] request
  literal? "scicert-coupled-history-posterior-request/5" (← field? fs "format")
  let ls ← object? ["first","second","lower_seconds","upper_seconds"] (← field? fs "lag_window")
  let first ← AffineMeasurementOriginals.label? (← field? ls "first")
  let second ← AffineMeasurementOriginals.label? (← field? ls "second")
  let lo ← rational? 256 (← field? ls "lower_seconds")
  let hi ← rational? 256 (← field? ls "upper_seconds")
  guard (first ≠ second ∧ lo ≤ hi)
  return ⟨first,second,(lo,hi)⟩

private def intervalReadings? (format field : String) (minimum : Nat) (extra : List String) (request : Value) : Option (List Value) := do
  let q ← object? (["format","model_digest","target_id","steps","law","history_priors","event",
    "withheld_channels",field] ++ extra) request
  literal? format (← field? q "format")
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  let forecast ← object? ["dependence","readings"] (← field? q field)
  literal? "unrestricted-given-history-and-fit/v1" (← field? forecast "dependence")
  let .array readings ← field? forecast "readings" | none
  guard (minimum ≤ readings.length ∧ readings.length ≤ 8)
  let names ← readings.mapM fun row => do
    let fields ← object? ["channel","unit","lower","upper"] row
    AffineMeasurementOriginals.label? (← field? fields "channel")
  guard (names.Nodup ∧ ∀ name ∈ names, name ∈ withheld)
  return readings

/-- Registered intervals for a vector of future instrument readings. -/
def jointForecastReadings? := intervalReadings?
  "scicert-coupled-history-posterior-request/9" "joint_future_readings" 2 []

def plannedFormat := "scicert-coupled-history-posterior-request/12"
def plannedComparisonFormat := "scicert-coupled-history-posterior-request/13"

/-- Named future instrument designs, each omitted from the point likelihood. -/
def plannedReadings? (request : Value) : Option (List Value) := do
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  if fmt = plannedComparisonFormat then
    intervalReadings? plannedComparisonFormat "planned_readings" 1 ["world_comparison"] request
  else intervalReadings? plannedFormat "planned_readings" 1 [] request

/-- Registered censoring intervals for original readings omitted from the point fit. -/
def comparisonFormat := "scicert-coupled-history-posterior-request/11"

def censoredReadings? (request : Value) : Option (List Value) := do
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  if fmt = comparisonFormat then
    intervalReadings? comparisonFormat "censored_readings" 1 ["world_comparison"] request
  else intervalReadings? "scicert-coupled-history-posterior-request/10" "censored_readings" 1 [] request

def comparisonNames? (request : Value) : Option (String × String) := do
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  guard (fmt = comparisonFormat ∨ fmt = plannedComparisonFormat)
  let pair ← object? ["first","second"] (← field? fs "world_comparison")
  let a ← AffineMeasurementOriginals.label? (← field? pair "first")
  let b ← AffineMeasurementOriginals.label? (← field? pair "second")
  guard (a ≠ b)
  return (a,b)

private def registeredRequest? (request : Value) :
    Option (List (String × Value) × Option (String × String)) := do
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  let keys := ["format","model_digest","target_id","steps","law","history_priors","event","withheld_channels"]
  if fmt = "scicert-coupled-history-posterior-request/1" then
    return (← object? keys request, none)
  else if fmt = plannedFormat then
    let _ ← plannedReadings? request
    return (fs,none)
  else if fmt = plannedComparisonFormat then
    let _ ← plannedReadings? request
    let _ ← comparisonNames? request
    return (fs,none)
  else if fmt = comparisonFormat then
    let _ ← censoredReadings? request
    let _ ← comparisonNames? request
    return (fs,none)
  else if fmt = "scicert-coupled-history-posterior-request/10" then
    let _ ← censoredReadings? request
    return (fs,none)
  else if fmt = "scicert-coupled-history-posterior-request/9" then
    let _ ← jointForecastReadings? request
    return (fs,none)
  else if fmt = "scicert-coupled-history-posterior-request/5" then
    let _ ← lagWindow? request
    return (fs,none)
  else if fmt = "scicert-coupled-history-posterior-request/3" ∨ fmt = "scicert-coupled-history-posterior-request/4" then
    let q ← object? (keys ++ ["future_reading"]) request
    let f ← object? ["channel","unit","lower","upper","noise_law"] (← field? q "future_reading")
    literal? "fresh-conditionally-independent-triangular-reading/v1" (← field? f "noise_law")
    return (q,none)
  else
    guard (fmt = "scicert-coupled-history-posterior-request/2")
    let q ← object? (keys ++ ["temporal_order"]) request
    let pair ← object? ["first","second"] (← field? q "temporal_order")
    let a ← AffineMeasurementOriginals.label? (← field? pair "first")
    let b ← AffineMeasurementOriginals.label? (← field? pair "second")
    guard (a ≠ b)
    return (q,some (a,b))

def meshRequest? (request : Value) : Option Value := do
  let (q,_) ← registeredRequest? request
  literal? "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1" (← field? q "law")
  let steps ← natural? 4096 (← field? q "steps")
  guard (0 < steps)
  return .object [("format",.string "scicert-coupled-history-set-request/1"),
    ("model_digest",← field? q "model_digest"),("target_id",← field? q "target_id"),("steps",← field? q "steps")]

/-- Acquisitions with an original interval or prospective design require the
original adopted role to reconstruct the world. -/
def setRequest? (request : Value) : Option Value := do
  let mesh ← meshRequest? request
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  return if fmt = "scicert-coupled-history-posterior-request/10" ∨ fmt = comparisonFormat ∨
    fmt = plannedFormat ∨ fmt = plannedComparisonFormat then request else mesh

def comparisonRegistration (request model : Value) : Option (String × String) := do
  let _ ← meshRequest? request
  let pair ← comparisonNames? request
  let .object fs := request | none
  let .string target ← field? fs "target_id" | none
  let roster ← CalibratedPosteriorStudy.lawRoster model target
  guard (pair.1 ∈ roster.map Prod.fst ∧ pair.2 ∈ roster.map Prod.fst)
  return pair

def reconstruct {n : Nat} (request physicalModel : Value) (wrapperPin targetId : String)
    (recover : Value → String → String → Option (World n)) : Option Reconstruction := do
  guard (n = 1 ∨ n = 2)
  let selected ← setRequest? request
  let (q,order) ← registeredRequest? request
  literal? wrapperPin (← field? q "model_digest")
  literal? targetId (← field? q "target_id")
  let steps ← natural? 4096 (← field? q "steps")
  let e ← object? ["lower","upper"] (← field? q "event")
  let lo ← rational? 256 (← field? e "lower")
  let hi ← rational? 256 (← field? e "upper")
  guard (lo ≤ hi)
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  let roster ← CalibratedPosteriorStudy.lawRoster physicalModel targetId
  let worlds ← roster.mapM fun (name,lawPin) => do
    let w ← recover selected name lawPin
    guard (w.steps = steps)
    integrateWorld name lawPin w (lo,hi) withheld order
  let priors ← CalibratedPosteriorStudy.namedPriors (roster.map Prod.fst) (← field? q "history_priors")
  return ⟨worlds,priors,withheld,(lo,hi),steps,order⟩

def Reconstruction.study (s : Reconstruction) : CalibratedPosteriorStudy.Study WorldIntegrals :=
  ⟨s.worlds, WorldIntegrals.name, WorldIntegrals.integral, s.priors, s.withheld,s.order.isSome⟩

def Reconstruction.geometry (s : Reconstruction) : Bool :=
  s.worlds.all fun w => w.base.verified && w.integral.geometry

def Reconstruction.zeroRadii (s : Reconstruction) : Bool := s.worlds.all (fun w => w.integral.exact)
def Reconstruction.physicalRadiiZero (s : Reconstruction) : Bool := s.worlds.all WorldIntegrals.physicalRadiiZero
def Reconstruction.exact (s : Reconstruction) : Bool := s.worlds.all WorldIntegrals.exact

abbrev Reconstruction.scenarios (s : Reconstruction) := s.study.scenarios
abbrev Reconstruction.scenarioViews (s : Reconstruction) := s.study.scenarioViews

private def component? (j : Nat) (view : CalibratedPosteriorMixture.ScenarioView) : Option Band := do
  guard (0 < view.normalizer.1)
  let c ← view.conditional
  guard (c.orders.length = 3)
  c.orders[j]?

private def componentHull? (views : List (String × CalibratedPosteriorMixture.ScenarioView)) (j : Nat) :
    Option Band := do
  let bs ← views.mapM (fun v => component? j v.2)
  CalibratedPosteriorStudy.hull? bs

private def allHulls? (views : List (String × CalibratedPosteriorMixture.ScenarioView)) :
    Option (List Band) := do
  return [← componentHull? views 0, ← componentHull? views 1, ← componentHull? views 2]

/-- Component order is strictly before, strictly after, then equal clock time.
A missing positive lower normalizer under any named prior withholds all three hulls. -/
def Reconstruction.orderBounds (s : Reconstruction) : Option (Option (List Band)) := do
  let views ← s.scenarioViews
  if s.order.isNone then return none
  return allHulls? views

private theorem hull_of_direction {views bs h} (d : Direction) (run : allHulls? views = some bs)
    (entry : bs[d.index]? = some h) : componentHull? views d.index = some h := by
  unfold allHulls? at run
  obtain ⟨a,ha,step⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨b,hb,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨c,hc,finish⟩ := Option.bind_eq_some_iff.mp step
  have eq : [a,b,c] = bs := Option.some.inj finish
  subst bs
  cases d <;> simp only [Direction.index] at *
  · exact ha.trans entry
  · exact hb.trans entry
  · exact hc.trans entry

private theorem original_component {j : Nat} {v : CalibratedPosteriorMixture.ScenarioView} {b : Band}
    (comp : component? j v = some b) :
    0 < v.normalizer.1 ∧ ∃ c, v.conditional = some c ∧ c.orders[j]? = some b := by
  by_cases ht : 0 < v.normalizer.1
  · cases hc : v.conditional with
    | none => simp [component?,ht,hc] at comp
    | some c =>
      by_cases len : c.orders.length = 3
      · exact ⟨ht,c,rfl,by simpa [component?,ht,hc,len] using comp⟩
      · simp [component?,ht,hc,len] at comp
  · simp [component?,ht] at comp

def relationNames := ["first-before-second","second-before-first","equal"]

private def unanimous (views : List (String × CalibratedPosteriorMixture.ScenarioView)) (j : Nat) : Bool :=
  !views.isEmpty && views.all (fun v => component? j v.2 == some (1,1))

private def relationOf (views : List (String × CalibratedPosteriorMixture.ScenarioView)) : Option String :=
  if unanimous views 0 then some "first-before-second" else
  if unanimous views 1 then some "second-before-first" else
  if unanimous views 2 then some "equal" else none

def Reconstruction.relation (s : Reconstruction) : Option (Option String) := do
  let views ← s.scenarioViews
  return if s.order.isSome then relationOf views else none

private theorem selected_unanimous {views label} (h : relationOf views = some label) :
    ∃ j, relationNames[j]? = some label ∧ unanimous views j = true := by
  unfold relationOf at h
  split at h
  · rename_i yes
    cases h
    exact ⟨0,rfl,yes⟩
  · split at h
    · rename_i yes
      cases h
      exact ⟨1,rfl,yes⟩
    · split at h
      · rename_i yes
        cases h
        exact ⟨2,rfl,yes⟩
      · cases h

theorem Reconstruction.relation_sound (s : Reconstruction) (label : String)
    (reported : s.relation = some (some label)) :
    s.order.isSome = true ∧ ∃ (views : List (String × CalibratedPosteriorMixture.ScenarioView)) (j : Nat),
      s.scenarioViews = some views ∧ relationNames[j]? = some label ∧
      ∀ (name : String) (p : Prior), s.priors.lookup name = some p →
        ∃ (v : CalibratedPosteriorMixture.ScenarioView) (c : CalibratedPosteriorMixture.FlatConditional),
          views.lookup name = some v ∧ 0 < v.normalizer.1 ∧ v.conditional = some c ∧
          c.orders[j]? = some (1,1) := by
  cases computed : s.scenarioViews with
  | none => simp [Reconstruction.relation,computed] at reported
  | some views =>
    by_cases registered : s.order.isSome = true
    · have result : relationOf views = some label := by simpa [Reconstruction.relation,computed,registered] using reported
      obtain ⟨j,hj,all⟩ := selected_unanimous result
      refine ⟨registered,views,j,?_,hj,?_⟩
      · first | exact computed | rfl
      · intro name p hp
        obtain ⟨v,hv⟩ := s.study.view_of_prior hp computed
        have present : (name,v) ∈ views := by
          obtain ⟨a,b,roster,_⟩ := List.lookup_eq_some_iff.mp hv
          rw [roster]
          simp
        have check := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 (name,v) present
        have comp : component? j v = some (1,1) := beq_iff_eq.mp check
        obtain ⟨ht,c,hc,ho⟩ := original_component comp
        exact ⟨v,c,hv,ht,hc,ho⟩
    · simp [Reconstruction.relation,computed,registered] at reported
abbrev Reconstruction.kind (s : Reconstruction) := s.study.kind s.exact
abbrev Reconstruction.robust (s : Reconstruction) := s.study.robust
abbrev Reconstruction.integralRows (s : Reconstruction) := s.study.integralRows
abbrev Reconstruction.registeredWeightsOK (s : Reconstruction) := s.study.registeredWeightsOK
abbrev Reconstruction.massBounds (s : Reconstruction) := s.study.massBounds
noncomputable abbrev Reconstruction.trueMass (s : Reconstruction) := s.study.trueMass
abbrev Reconstruction.conditionalSound (s : Reconstruction) := s.study.conditionalSound
abbrev Reconstruction.robustSound (s : Reconstruction) := s.study.robustSound
abbrev Reconstruction.orderSound (s : Reconstruction) := s.study.orderSound
abbrev Reconstruction.orderMassBounds (s : Reconstruction) := s.study.orderMassBounds

theorem Reconstruction.conditional_sound (s : Reconstruction) (ok : s.registeredWeightsOK = true) :
    s.conditionalSound := s.study.conditional_sound ok

theorem Reconstruction.robust_sound (s : Reconstruction) (ok : s.registeredWeightsOK = true) :
    s.robustSound := s.study.robust_sound ok

theorem Reconstruction.order_sound (s : Reconstruction) (ok : s.registeredWeightsOK = true) :
    s.orderSound := s.study.order_sound ok

def Reconstruction.orderBoundsSound (s : Reconstruction) : Prop :=
  ∀ (d : Direction) (hulls : List Band) (bound : Band), s.orderBounds = some (some hulls) →
    hulls[d.index]? = some bound → ∀ (name : String) (p : Prior), s.priors.lookup name = some p →
    ∀ a b : String → ℝ, s.orderMassBounds d a b → 0 < s.trueMass p a + s.trueMass p b →
      Contains bound (s.trueMass p a / (s.trueMass p a + s.trueMass p b))

theorem Reconstruction.order_bounds_sound (s : Reconstruction) (ok : s.registeredWeightsOK = true) :
    s.orderBoundsSound := by
  intro d hulls bound computed entry name p selected a b bounds positive
  cases hov : s.scenarioViews with
  | none => simp [Reconstruction.orderBounds,hov] at computed
  | some views =>
    cases ho : s.order with
    | none => simp [Reconstruction.orderBounds,hov,ho] at computed
    | some pair =>
      have hullsOk : allHulls? views = some hulls := by
        simpa [Reconstruction.orderBounds,hov,ho] using computed
      have h := hull_of_direction d hullsOk entry
      obtain ⟨bands,hmap,hhull⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨v,hv⟩ := s.study.view_of_prior selected hov
      have present : (name,v) ∈ views := by
        obtain ⟨u,t,rfl,_⟩ := List.lookup_eq_some_iff.mp hv
        simp
      obtain ⟨out,hm,hcomp⟩ := CalibratedPosteriorStudy.map_some_member
        (fun e : String × CalibratedPosteriorMixture.ScenarioView => component? d.index e.2) views hmap present
      obtain ⟨_,c,hc,hb⟩ := original_component hcomp
      have ordered : s.study.ordered = true := by simp [Reconstruction.study,ho]
      exact CalibratedPosteriorStudy.hull_contains hhull hm _ (s.order_sound ok d name p views v c out ordered
        selected hov hv hc hb a b bounds positive)

private theorem direction_of_index {j : Nat} {label : String} (h : relationNames[j]? = some label) :
    ∃ d : Direction, d.index = j := by
  cases j with
  | zero => exact ⟨.before,rfl⟩
  | succ j =>
    cases j with
    | zero => exact ⟨.after,rfl⟩
    | succ j =>
      cases j with
      | zero => exact ⟨.tie,rfl⟩
      | succ j => simp [relationNames] at h

theorem Reconstruction.relation_probability_one (s : Reconstruction) (ok : s.registeredWeightsOK = true)
    (label : String) (reported : s.relation = some (some label)) :
    ∃ d : Direction, relationNames[d.index]? = some label ∧ ∀ (name : String) (p : Prior),
      s.priors.lookup name = some p → ∀ a b : String → ℝ, s.orderMassBounds d a b →
      0 < s.trueMass p a + s.trueMass p b →
      s.trueMass p a / (s.trueMass p a + s.trueMass p b) = 1 := by
  obtain ⟨enabled,views,j,checked,named,unanimity⟩ := s.relation_sound label reported
  obtain ⟨d,index⟩ := direction_of_index named
  subst j
  refine ⟨d,named,?_⟩
  intro name p hp a b bounds positive
  obtain ⟨v,c,hv,_,hc,hb⟩ := unanimity name p hp
  have enclosed := s.order_sound ok d name p views v c (1,1) enabled hp checked hv hc hb a b bounds positive
  have eq : (1 : ℝ) ≤ s.trueMass p a / (s.trueMass p a + s.trueMass p b) ∧
      s.trueMass p a / (s.trueMass p a + s.trueMass p b) ≤ 1 := by simpa [Contains] using enclosed
  exact le_antisymm eq.2 eq.1

theorem recorded_integral (s : Reconstruction) (ok : s.geometry = true)
    (w : WorldIntegrals) (hw : w ∈ s.worlds) (r : Region) (hr : r ∈ w.integral.regions)
    (factors : List Form) :
    (r.integral factors : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows, AffineTriangleFan.factorValue factors x := by
  have checked := List.all_eq_true.mp ok w hw
  exact w.integral.recorded_integral (Bool.and_eq_true_iff.mp checked).2 r hr factors

#print axioms original_sensor_error
#print axioms original_lag_value
#print axioms original_order_lag
#print axioms first_before_iff
#print axioms tie_iff
#print axioms original_strict_integral
#print axioms original_tie_integral
#print axioms reverse_lag
#print axioms Reconstruction.relation_sound
#print axioms Reconstruction.relation_probability_one
#print axioms recorded_integral
#print axioms Reconstruction.conditional_sound
#print axioms Reconstruction.robust_sound
#print axioms Reconstruction.order_sound
#print axioms Reconstruction.order_bounds_sound
end SciCert.UQ.CoupledPosteriorOriginals
