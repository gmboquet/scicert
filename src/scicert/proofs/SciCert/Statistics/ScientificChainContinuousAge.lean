import SciCert.Statistics.ScientificChainObservations
import SciCert.UQ.HistoricalUQ
import SciCert.Wire.StableSort
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Original continuous age mode and posterior checks for composed replay. -/
namespace SciCert.Statistics.ScientificChainContinuousAge

open SciCert.Wire SciCert.Wire.Fields
open ScientificChainObservations
open MeasureTheory

abbrev UQComponent := SciCert.UQ.HistoricalUQ.Component
abbrev UQErrors := SciCert.UQ.HistoricalUQ.IntegrationErrors

private def affine (value : Value) : Option SciCert.UQ.HistoricalUQ.Affine := do
  let row ← object? ["slope", "intercept"] value
  return ⟨← rationalField row "slope", ← rationalField row "intercept"⟩

def interval (value : Value) : Option SciCert.UQ.HistoricalUQ.Interval := do
  let row ← object? ["lower", "upper"] value
  let lo ← rationalField row "lower"
  let hi ← rationalField row "upper"
  guard (lo ≤ hi)
  return ⟨lo, hi⟩

def asBand (value : SciCert.UQ.HistoricalUQ.Interval) : Band := (value.lower, value.upper)

private def component (value : Value) : Option UQComponent := do
  let row ← object? ["component_id", "history_id", "age_mode_id", "age_interval", "prior_density",
    "likelihood", "state"] value
  let item : UQComponent := ⟨← textField row "component_id", ← textField row "history_id",
    ← textField row "age_mode_id", ← interval (← field? row "age_interval"),
    ← affine (← field? row "prior_density"), ← affine (← field? row "likelihood"),
    ← affine (← field? row "state")⟩
  guard (SciCert.UQ.HistoricalUQ.componentWellFormed item)
  return item

private def errors (value : Value) : Option UQErrors := do
  let row ← object? ["age", "inverse", "prediction", "error_witness"] value
  let age ← rationalField row "age"
  let inverse ← rationalField row "inverse"
  let prediction ← rationalField row "prediction"
  guard (0 ≤ age ∧ 0 ≤ inverse ∧ 0 ≤ prediction)
  return ⟨age, inverse, prediction⟩

private def separated (components : List UQComponent) (history : String) : Bool :=
  let ordered := (components.filter fun c => c.historyId == history).stableSort
    (fun a b => a.ageInterval.lower ≤ b.ageInterval.lower)
  decide (2 ≤ ordered.length ∧ (ordered.map SciCert.UQ.HistoricalUQ.Component.ageModeId).Nodup) &&
    (ordered.zip (ordered.drop 1)).all (fun (a, b) => decide (a.ageInterval.upper < b.ageInterval.lower))

structure Law where
  components : List UQComponent
  integration : UQErrors
  totalMass : ℚ

def readLaw (historyIds : List String) (source : Value) : Option Law := do
  let row ← object? ["kind", "source_digest", "integration_error", "components", "claim"] source
  literal? "independently-integrable-affine-age-history/v1" (← field? row "kind")
  let components ← array? component (← field? row "components")
  let ids := components.map SciCert.UQ.HistoricalUQ.Component.componentId
  guard (ids.Nodup ∧ 2 ≤ components.length ∧ components.length ≤ 128)
  let histories := (components.map SciCert.UQ.HistoricalUQ.Component.historyId).eraseDups
  guard (List.Perm histories historyIds)
  guard (histories.all (separated components))
  let integration ← errors (← field? row "integration_error")
  let totalMass := (components.map SciCert.UQ.HistoricalUQ.unnormalizedMass).sum
  let claim ← object? ["normalizer", "retained_components", "component_weights", "age_means",
    "age_enclosures", "state_means"] (← field? row "claim")
  let claimedMass ← rationalField claim "normalizer"
  let claimedIds ← array? text? (← field? claim "retained_components")
  guard (0 < totalMass ∧ claimedMass = totalMass ∧ claimedIds = ids.stableSort (· ≤ ·))
  let weights ← object? ids (← field? claim "component_weights")
  let ages ← object? ids (← field? claim "age_means")
  let ageBounds ← object? ids (← field? claim "age_enclosures")
  let states ← object? ids (← field? claim "state_means")
  for item in components do
    let name := item.componentId
    let weight ← rationalField weights name
    let age ← rationalField ages name
    let ageBound ← interval (← field? ageBounds name)
    let state ← rationalField states name
    let mass := SciCert.UQ.HistoricalUQ.unnormalizedMass item
    let mean := SciCert.UQ.HistoricalUQ.ageNumerator item / mass
    guard (weight = mass / totalMass ∧ age = mean ∧
      ageBound = SciCert.UQ.HistoricalUQ.enclosure mean integration.age ∧
      state = SciCert.UQ.HistoricalUQ.stateNumerator item / mass)
  return ⟨components, integration, totalMass⟩

theorem affine_density_mass_integral (item : UQComponent) :
    (SciCert.UQ.HistoricalUQ.unnormalizedMass item : ℝ) =
      ∫ t in (item.ageInterval.lower : ℝ)..(item.ageInterval.upper : ℝ),
        ((item.prior.slope : ℝ) * t + item.prior.intercept) *
        ((item.likelihood.slope : ℝ) * t + item.likelihood.intercept) := by
  have expansion : (fun t : ℝ =>
      ((item.prior.slope : ℝ) * t + item.prior.intercept) *
      ((item.likelihood.slope : ℝ) * t + item.likelihood.intercept)) =
      fun t : ℝ => ((item.prior.slope : ℝ) * item.likelihood.slope) * t ^ 2 +
        (((item.prior.slope : ℝ) * item.likelihood.intercept +
          (item.prior.intercept : ℝ) * item.likelihood.slope) * t +
          (item.prior.intercept : ℝ) * item.likelihood.intercept) := by
    funext t
    ring
  rw [expansion,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_id, intervalIntegral.integral_const]
  simp only [SciCert.UQ.HistoricalUQ.unnormalizedMass, SciCert.UQ.HistoricalUQ.densityQuadratic,
    SciCert.UQ.HistoricalUQ.integrateQuadratic, smul_eq_mul]
  push_cast
  ring

#print axioms affine_density_mass_integral
end SciCert.Statistics.ScientificChainContinuousAge
