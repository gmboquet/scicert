import SciCert.UQ.PhysicalWindowCalculus
import SciCert.UQ.CalibratedHistoryOriginals

/-! A preregistered window statistic retains the original shared nuisance coordinates,
fitted proxy channels, continuous law, and physical time datum. -/
namespace SciCert.UQ.PhysicalHistoryWindow

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (label?)
open AffineFeasibility (Fits)
open ContinuousForwardOriginals (Form Response)
open CalibratedHistoryOriginals (World Channel)
open ProxyCalibration (Band)
open PhysicalWindowCalculus (Statistic Law Represents)

structure Case (n : Nat) where
  base : World n
  state : String
  support : String
  datum : String
  window : Band
  mode : Statistic
  unit : Measures.Unit
  structural : ℚ
  atLeast : Bool
  threshold : ℚ
  nonnegative : 0 ≤ structural
  admissible : (Law.mk base.targetProbe.profile.start base.targetProbe.profile.rate
    base.targetProbe.profile.curvature).valid window.1 window.2 mode

def Case.law {n} (c : Case n) : Law :=
  ⟨c.base.targetProbe.profile.start,c.base.targetProbe.profile.rate,c.base.targetProbe.profile.curvature⟩
def Case.statistic {n} (c : Case n) := c.mode.name
def Case.offset {n} (c : Case n) := c.law.offset c.window.1 c.window.2 c.mode
def Case.argTime {n} (c : Case n) := c.law.arg c.window.1 c.window.2 c.mode

def Case.candidates {n} (c : Case n) : List Band :=
  if c.mode = .mean then [] else
  let a := c.window.1
  let b := c.window.2
  let v := c.law.start - c.law.rate/(2*c.law.curvature)
  let times := if a = b then [a] else
    if c.law.curvature ≠ 0 ∧ a < v ∧ v < b then [a,v,b] else [a,b]
  times.map fun t => (t,c.law.eval t)

def Case.target {n} (c : Case n) : Response :=
  let initial := c.base.targetProbe.profile.initial
  ⟨initial.base+c.offset,initial.coefficients,c.window.1,c.window.2,0,c.structural,none⟩

def Case.exact {n} (c : Case n) : Bool :=
  (c.structural == 0) && c.base.channels.all fun ch => (ch.response.radius == 0) && (ch.calibration.discrepancy == 0)

def Case.project {n} (c : Case n) (conditioned : Bool) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n c.base.prior c.target.base c.target.coefficients c.target.radius
    (if conditioned then c.base.sensors else []) tree

private def fitRequest? (request : Value) (wrapperPin windowPin target : String) : Option Value := do
  let .object fields := request | none
  let .string format ← field? fields "format" | none
  let keys := ["format","model_digest","target_id","window_digest","trajectory_reduction"]
  let f ← match format with
    | "scicert-window-history-set-request/1" => object? keys request
    | "scicert-window-history-posterior-request/1" =>
      object? (keys ++ ["law","history_priors","withheld_channels"]) request
    | _ => none
  literal? wrapperPin (← field? f "model_digest")
  literal? windowPin (← field? f "window_digest")
  literal? target (← field? f "target_id")
  guard (Measures.digestSyntax windowPin)
  let reduction ← field? f "trajectory_reduction"
  return .object [("format",.string "scicert-calibrated-history-set-request/1"),
    ("model_digest",.string wrapperPin),("target_id",.string target),("trajectory_reduction",reduction)]

def reconstruct (wrapper model law request window : Value) (curves readings : List (String × Value))
    (wrapperPin physicalPin lawPin windowPin targetId world : String) (axes constraints channels : List String) :
    Option (Case axes.length) := do
  let req ← fitRequest? request wrapperPin windowPin targetId
  let base ← CalibratedHistoryOriginals.reconstruct wrapper model law req curves readings
    wrapperPin physicalPin lawPin targetId world axes constraints channels
  let .object m := model | none
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  let probes ← object? ["target","channels"] (← field? m "probes")
  let target ← object? ["state","support","time_datum","age","structural_error"] (← field? probes "target")
  let f ← object? ["format","target_id","state","support","time_datum","time_unit","window",
    "statistic","unit","structural_error","event"] window
  literal? "scicert-physical-history-window/1" (← field? f "format")
  literal? targetId (← field? f "target_id")
  literal? "s" (← field? f "time_unit")
  let state ← label? (← field? f "state")
  let support ← label? (← field? f "support")
  let .string datum ← field? f "time_datum" | none
  guard (Measures.digestSyntax datum)
  literal? state (← field? target "state")
  literal? support (← field? target "support")
  literal? datum (← field? target "time_datum")
  let times ← ProxyCalibrationOriginals.band? (← field? f "window")
  let output ← MeasureSource.unit? 256 (← field? f "unit")
  guard (output.type = chart.type)
  let e := output.scale * (← rational? 256 (← field? f "structural_error"))
  let .string statistic ← field? f "statistic" | none
  let mode ← match statistic with
    | "minimum" => pure Statistic.minimum | "maximum" => pure Statistic.maximum
    | "mean" => pure Statistic.mean | _ => none
  let event ← object? ["operator","threshold"] (← field? f "event")
  let .string op ← field? event "operator" | none
  guard (op = "at-least" ∨ op = "at-most")
  let threshold := output.scale * (← rational? 256 (← field? event "threshold")) + output.offset
  let profile := base.targetProbe.profile
  let quad := Law.mk profile.start profile.rate profile.curvature
  guard (profile.start ≤ times.1 ∧ times.2 ≤ base.targetProbe.finish)
  if h : 0 ≤ e ∧ quad.valid times.1 times.2 mode then
    return ⟨base,state,support,datum,times,mode,output,e,op == "at-least",threshold,h.1,h.2⟩
  else none

def Case.realizableAt {n} (c : Case n) (conditioned : Bool) (x : Fin n → ℝ) (y : ℝ) : Prop :=
  Fits n c.base.prior x ∧ (conditioned = true → ∀ ch ∈ c.base.channels, ch.compatible x) ∧
    ∃ d : ℝ → ℝ, ContinuousOn d (Set.Icc (c.window.1:ℝ) (c.window.2:ℝ)) ∧
      (∀ t ∈ Set.Icc (c.window.1:ℝ) (c.window.2:ℝ), |d t| ≤ (c.structural:ℝ)) ∧
      Represents c.window.1 c.window.2
        (fun t => (c.base.targetProbe.profile.initial.value x + c.law.path t) + d t) y c.mode

def Case.realizable {n} (c : Case n) (conditioned : Bool) (y : ℝ) := ∃ x, c.realizableAt conditioned x y

/-- The reported threshold means an inclusive existential, universal or integral condition
on precisely the continuous path whose window value is being reported. -/
theorem Case.event_iff {n} (c : Case n) (x : Fin n → ℝ) (d : ℝ → ℝ) (y : ℝ)
    (stat : Represents c.window.1 c.window.2
      (fun t => (c.base.targetProbe.profile.initial.value x+c.law.path t)+d t) y c.mode) :
    PhysicalWindowCalculus.Meets c.atLeast c.threshold y ↔
      PhysicalWindowCalculus.PathEvent c.window.1 c.window.2
        (fun t => (c.base.targetProbe.profile.initial.value x+c.law.path t)+d t)
        c.threshold c.mode c.atLeast :=
  PhysicalWindowCalculus.event_iff c.mode c.atLeast stat

theorem Case.target_value {n} (c : Case n) (x : Fin n → ℝ) :
    AffineProjection.value n c.target.base c.target.coefficients x =
      c.base.targetProbe.profile.initial.value x + (c.offset:ℝ) := by
  simp [Case.target, AffineProjection.value, Form.value] <;> ring

theorem Case.target_radius_nonneg {n} (c : Case n) : 0 ≤ c.target.radius := by
  simpa [Case.target, Response.radius] using c.nonnegative

/-- A constant path discrepancy attains every shift in the registered structural band.
The very same nuisance assignment still has to fit all original readings. -/
theorem Case.at_shift {n} (c : Case n) (conditioned : Bool) (x : Fin n → ℝ)
    (prior : Fits n c.base.prior x) (fit : conditioned = true → ∀ ch ∈ c.base.channels, ch.compatible x)
    (d : ℝ) (hd : |d| ≤ (c.structural:ℝ)) :
    c.realizableAt conditioned x (AffineProjection.value n c.target.base c.target.coefficients x + d) := by
  refine ⟨prior,fit,fun _ => d,continuousOn_const,fun _ _ => hd,?_⟩
  let v := c.base.targetProbe.profile.initial.value x
  have path : (fun t => (v+c.law.path t)+d) = (fun t => (v+d)+c.law.path t) := by
    funext t; ring
  have value : (v+(c.offset:ℝ))+d = (v+d)+(c.offset:ℝ) := by ring
  rw [c.target_value, path, value]
  exact PhysicalWindowCalculus.nominal_represents c.law c.window.1 c.window.2 c.mode c.admissible (v+d)

theorem Case.physicalAt_iff {n} (c : Case n) (conditioned : Bool) (x : Fin n → ℝ) (y : ℝ) :
    c.realizableAt conditioned x y ↔ Fits n c.base.prior x ∧
      (conditioned = true → ∀ ch ∈ c.base.channels, ch.compatible x) ∧
      |y-AffineProjection.value n c.target.base c.target.coefficients x| ≤ (c.structural:ℝ) := by
  constructor
  · rintro ⟨prior,fit,d,cont,bound,stat⟩
    refine ⟨prior,fit,?_⟩
    rw [c.target_value]
    exact PhysicalWindowCalculus.discrepancy_bound c.law c.window.1 c.window.2 c.mode
      (c.base.targetProbe.profile.initial.value x) c.structural y d c.admissible cont bound stat
  · rintro ⟨prior,fit,bound⟩
    let v := AffineProjection.value n c.target.base c.target.coefficients x
    have hit := c.at_shift conditioned x prior fit (y-v) bound
    change c.realizableAt conditioned x (v+(y-v)) at hit
    rwa [show v+(y-v) = y by ring] at hit

theorem Case.at_exact {n} (c : Case n) (conditioned : Bool) (x : Fin n → ℝ)
    (hx : CalibratedProjection.nominalFits n c.base.prior (if conditioned then c.base.sensors else []) x)
    (h : c.exact = true) :
    c.realizableAt conditioned x (AffineProjection.value n c.target.base c.target.coefficients x) := by
  have hz : c.structural = 0 ∧ ∀ ch ∈ c.base.channels, ch.response.radius = 0 ∧ ch.calibration.discrepancy = 0 := by
    simpa only [Case.exact, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using h
  apply (c.physicalAt_iff conditioned x _).mpr
  refine ⟨hx.1, ?_, by simp [hz.1]⟩
  rintro rfl ch hm
  exact ch.exact_reading x (c.base.in_box x hx.1) (hz.2 ch hm).1
    (hx.2 ch.sensor (List.mem_map.mpr ⟨ch,hm,rfl⟩))

theorem Case.enclosed {n} (c : Case n) (conditioned : Bool) (tree : CalibratedProjection.Tree)
    (ranges : List Band) (ok : c.project conditioned tree = some ranges) (y : ℝ) :
    c.realizable conditioned y → AffineProjection.covers y ranges := by
  rintro ⟨x,hx⟩
  obtain ⟨prior,measured,bound⟩ := (c.physicalAt_iff conditioned x y).mp hx
  apply (CalibratedProjection.check_iff ok c.target_radius_nonneg y).mpr
  refine ⟨x, ⟨prior, ?_⟩, ?_⟩
  · cases conditioned with
    | false => simp
    | true =>
      intro sensor member
      obtain ⟨ch,hm,rfl⟩ := List.mem_map.mp (show sensor ∈ c.base.channels.map Channel.sensor from member)
      exact ch.enclosed x (c.base.in_box x prior) (measured rfl ch hm)
  · simpa only [Case.target,Response.radius,zero_add] using bound

theorem Case.exact_range {n} (c : Case n) (conditioned : Bool) (tree : CalibratedProjection.Tree)
    (ranges : List Band) (ok : c.project conditioned tree = some ranges) (h : c.exact = true) (y : ℝ) :
    c.realizable conditioned y ↔ AffineProjection.covers y ranges := by
  refine ⟨c.enclosed conditioned tree ranges ok y, ?_⟩
  intro covered
  obtain ⟨x,hx,hy⟩ := (CalibratedProjection.check_iff ok c.target_radius_nonneg y).mp covered
  have hz : c.structural = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  have eq : y = AffineProjection.value n c.target.base c.target.coefficients x := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    simpa [Case.target,Response.radius,hz] using hy
  rw [eq]
  exact ⟨x,c.at_exact conditioned x hx h⟩

#print axioms Case.event_iff
#print axioms Case.target_value
#print axioms Case.at_shift
#print axioms Case.physicalAt_iff
#print axioms Case.at_exact
#print axioms Case.enclosed
#print axioms Case.exact_range
end SciCert.UQ.PhysicalHistoryWindow
