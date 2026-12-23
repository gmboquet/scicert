import SciCert.UQ.PhysicalHistoryWindow
import SciCert.UQ.CalibratedPosteriorSensors
import SciCert.UQ.CalibratedPosteriorStudy

/-! Original calibrated sensor likelihoods and physical window events over a bounded
one- or two-dimensional uniform nuisance prior. A one-coordinate prior is integrated
over its Cartesian product with a unit interval which occurs in no response or row. -/
namespace SciCert.UQ.WindowPosteriorOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineFeasibility (Row entry)
open AffineMeasurementOriginals (label?)
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated)
open CalibratedPosteriorSensors (sensorOf response)
open CalibratedPosteriorMixture (Prior WorldId ScenarioReport ScenarioView)
open PhysicalHistoryWindow (Case)
open MeasureTheory

private def nominal {n} (c : Case n) : ContinuousForwardOriginals.Form :=
  ⟨c.target.base, c.target.coefficients⟩

def eventBand {n} (c : Case n) : Band :=
  let extent := (nominal c).range n c.base.box
  if c.atLeast then (c.threshold, max c.threshold (extent.2 + c.target.radius))
  else (min c.threshold (extent.1 - c.target.radius), c.threshold)

/-- On any physically allowed path, clipping the unbounded half-line to the
full box plus its path-error allowance preserves the inclusive event. -/
theorem physical_event_iff {n} (c : Case n) (conditioned : Bool) (x : Fin n → ℝ) (y : ℝ)
    (actual : c.realizableAt conditioned x y) :
    ProxyCalibration.inside (eventBand c) y ↔
      (if c.atLeast then (c.threshold : ℝ) ≤ y else y ≤ (c.threshold : ℝ)) := by
  obtain ⟨prior, _, d, cont, bound, stat⟩ := actual
  have endpoints := ContinuousForwardOriginals.affine_age_bounds (nominal c) c.base.box x (c.base.in_box x prior)
  have dev : |y - (nominal c).value x| ≤ (c.target.radius : ℝ) := by
    change |y - AffineProjection.value n c.target.base c.target.coefficients x| ≤ (c.target.radius : ℝ)
    rw [c.target_value]
    simpa only [PhysicalHistoryWindow.Case.target, ContinuousForwardOriginals.Response.radius, zero_add] using
      (PhysicalWindowCalculus.discrepancy_bound c.law c.window.1 c.window.2 c.mode
        (c.base.targetProbe.profile.initial.value x) c.structural y d c.admissible cont bound stat)
  let extent := (nominal c).range n c.base.box
  have lower : (extent.1 : ℝ) - c.target.radius ≤ y := by linarith [endpoints.1, (abs_le.mp dev).1]
  have upper : y ≤ (extent.2 : ℝ) + c.target.radius := by linarith [endpoints.2, (abs_le.mp dev).2]
  cases h : c.atLeast with
  | true =>
    have eq : ((c.threshold : ℝ) ≤ y ∧ y ≤ max (c.threshold : ℝ) ((extent.2 : ℝ) + c.target.radius)) ↔
        (c.threshold : ℝ) ≤ y :=
      ⟨And.left, fun hy => ⟨hy, upper.trans (le_max_right _ _)⟩⟩
    simpa [ProxyCalibration.inside, eventBand, h, extent, Rat.cast_max, Rat.cast_add] using eq
  | false =>
    have eq : (min (c.threshold : ℝ) ((extent.1 : ℝ) - c.target.radius) ≤ y ∧ y ≤ (c.threshold : ℝ)) ↔
        y ≤ (c.threshold : ℝ) :=
      ⟨And.right, fun hy => ⟨(min_le_right _ _).trans lower, hy⟩⟩
    simpa [ProxyCalibration.inside, eventBand, h, extent, Rat.cast_min, Rat.cast_sub] using eq

def physicalDomain {n} (c : Case n) : Option Region :=
  CalibratedPosteriorStudy.physicalDomain c.base.box c.base.restrictions

set_option synthInstance.maxSize 256 in
structure WorldIntegrals where
  name : String
  lawPin : String
  eventBand : Band
  area : ℚ
  base : Region
  integral : Integrated
  target : ContinuousForwardOriginals.Response
  offset : ℚ
  argTime : Option ℚ
  candidates : List Band
  originTime : ℚ
  registration : String × String × String × String × Band × Bool × ℚ
  deriving DecidableEq

def integrateCase {n} (name lawPin : String) (c : Case n) (withheld : List String) :
    Option WorldIntegrals := do
  let base ← physicalDomain c
  let area := base.integral []
  guard (0 < area)
  let names := c.base.channels.map (fun channel => channel.name)
  guard (withheld.Nodup ∧ ∀ k ∈ withheld, k ∈ names)
  let sensors := (c.base.channels.map (fun ch => sensorOf ch (!(withheld.contains ch.name)))).mergeSort
    (fun a b => a.name ≤ b.name)
  let band := eventBand c
  let integral ← CalibratedPolygonPosterior.integrate [base] area (response c.target) band sensors none
  return ⟨name,lawPin,band,area,base,integral,c.target,c.offset,c.argTime,c.candidates,c.law.start,
    (c.state,c.support,c.datum,c.statistic,c.window,c.atLeast,c.threshold)⟩

structure Reconstruction where
  worlds : List WorldIntegrals
  priors : List (String × Prior)
  withheld : List String
  deriving DecidableEq

/-- Read the roster and dynamics pins from the original physical model. The callback
receives a set request with the identical model, target, window and numerical reduction,
and reconstructs the named case from its original dynamics, calibration and dated readings. -/
def reconstruct {n : Nat} (request physicalModel : Value) (wrapperPin targetId windowPin : String)
    (recover : Value → String → String → Option (Case n)) : Option Reconstruction := do
  guard (n = 1 ∨ n = 2)
  let q ← object? ["format","model_digest","target_id","window_digest","trajectory_reduction",
                   "law","history_priors","withheld_channels"] request
  literal? "scicert-window-history-posterior-request/1" (← field? q "format")
  literal? "uniform-on-constrained-nuisance-domain/conditionally-independent-triangular-readings/v1" (← field? q "law")
  literal? wrapperPin (← field? q "model_digest")
  literal? targetId (← field? q "target_id")
  literal? windowPin (← field? q "window_digest")
  let .string reduction ← field? q "trajectory_reduction" | none
  guard (reduction = "drop-quadratic-from-origin/v1" ∨ reduction = "centered-affine-on-age-support/v1")
  let selected : Value := .object [("format",.string "scicert-window-history-set-request/1"),
    ("model_digest",.string wrapperPin),("target_id",.string targetId),("window_digest",.string windowPin),
    ("trajectory_reduction",.string reduction)]
  let withheld ← CalibratedPosteriorStudy.withheld? (← field? q "withheld_channels")
  let roster ← CalibratedPosteriorStudy.lawRoster physicalModel targetId
  let worlds ← roster.mapM fun (name,lawPin) => do
    let c ← recover selected name lawPin
    integrateCase name lawPin c withheld
  let priors ← CalibratedPosteriorStudy.namedPriors (roster.map Prod.fst) (← field? q "history_priors")
  return ⟨worlds,priors,withheld⟩

def Reconstruction.geometry (s : Reconstruction) : Bool :=
  s.worlds.all fun w => w.base.verified && w.integral.geometry

def Reconstruction.exact (s : Reconstruction) : Bool :=
  s.worlds.all fun w => w.integral.exact

def Reconstruction.study (s : Reconstruction) : CalibratedPosteriorStudy.Study WorldIntegrals :=
  ⟨s.worlds, WorldIntegrals.name, WorldIntegrals.integral, s.priors, s.withheld, false⟩

abbrev Reconstruction.scenarios (s : Reconstruction) := s.study.scenarios
abbrev Reconstruction.scenarioViews (s : Reconstruction) := s.study.scenarioViews
abbrev Reconstruction.kind (s : Reconstruction) := s.study.kind s.exact
abbrev Reconstruction.robust (s : Reconstruction) := s.study.robust

theorem recorded_integral (s : Reconstruction) (h : s.geometry = true)
    (w : WorldIntegrals) (hw : w ∈ s.worlds) (region : Region) (hr : region ∈ w.integral.regions)
    (factors : List Form) :
    (region.integral factors : ℝ) =
      ∫ x in AffineRegionBounds.domain region.rows, AffineTriangleFan.factorValue factors x := by
  have verified := List.all_eq_true.mp h w hw
  exact w.integral.recorded_integral (Bool.and_eq_true_iff.mp verified).2 region hr factors

#print axioms physical_event_iff
#print axioms recorded_integral
end SciCert.UQ.WindowPosteriorOriginals
