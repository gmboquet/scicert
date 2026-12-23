import SciCert.Wire.ValueEquality
import SciCert.Wire.StableSort
import SciCert.UQ.CalibrationChronologyOriginals
import SciCert.UQ.CoupledChronologyJointPredictiveOriginals

/-! Recover a joint withheld forecast from the original calibration, world and
chronology prior. Each registered calibration gets the same adopted rectangle
and clock query, resolved against its own original wrapper and reading charts. -/
namespace SciCert.UQ.CalibrationChronologyJointOriginals

open SciCert.Wire SciCert.Wire.Fields
open CalibratedSensitivityOriginals (Materials)
open CalibrationChronologyOriginals (orderedValue)

structure Registration where
  base : CalibrationChronologyOriginals.Registration
  rectangle : Value

def Registration.roster (r : Registration) : CalibrationChronologyMixture.Roster :=
  { r.base.roster with predictive := true }

private def projections? (request : Value) : Option (Value × Value) := do
  let .object wire := request | none
  let keys := ["format","protocol_digest","target_id","steps","law","joint_priors","event",
    "withheld_channels","chronology","joint_future_readings"]
  let optional := ["report_temporal_order","prior_family"].filter fun k => (field? wire k).isSome
  let fields ← object? (keys ++ optional) request
  literal? "scicert-coupled-calibration-mixture-posterior-request/6" (← field? fields "format")
  let rectangle ← field? fields "joint_future_readings"
  let fit := fields.filterMap fun (key,value) =>
    if key = "joint_future_readings" then none
    else if key = "format" then some (key,.string "scicert-coupled-calibration-mixture-posterior-request/4")
    else some (key,value)
  return (.object fit,rectangle)

def fitRequest? (request : Value) : Option Value := (projections? request).map Prod.fst

def rectangle? (request : Value) : Option Value := (projections? request).map Prod.snd

/-- Use the original world and mode roster for the auxiliary integration
measure. Object sorting follows the child wire format and preserves array order. -/
def childRequest (r : Registration) (request : Value) (label : String) : Option Value := do
  let (fit,rectangle) ← projections? request
  let _ ← sameValue 64 rectangle r.rectangle
  let .object child ← CalibrationChronologyOriginals.childRequest r.base fit label | none
  let format := ("format",Value.string "scicert-coupled-history-posterior-request/16")
  let order := if r.base.ordered then [("report_temporal_order",Value.bool true)] else []
  return orderedValue 64 (.object (format :: (child.filter fun field => field.1 != "format") ++
    [("joint_future_readings",rectangle)] ++ order))

def selectedChild (r : Registration) (request : Value) (docs : Materials) (label : String) :
    Option (Value × Materials) := do
  let wrapper ← r.base.calibrations.lookup label
  let child ← childRequest r request label
  let original ← CalibratedSensitivityOriginals.inputsForRequest docs r.base.target wrapper child (some r.base.physical)
  let materials := [(wrapper,original.wrapper),(r.base.physical,original.model)] ++
    original.curves ++ original.readings ++ original.laws
  return (child,materials.stableSort (fun a b => a.1 ≤ b.1))

def instruments (r : Registration) (request : Value) (docs : Materials) (label : String) :
    Option (List CoupledPosteriorPredictive.Registration) := do
  let pin ← r.base.calibrations.lookup label
  let (child,materials) ← selectedChild r request docs label
  let wrapper ← materials.lookup pin
  let model ← materials.lookup r.base.physical
  (CoupledChronologyJointPredictiveOriginals.registration child wrapper model pin r.base.target).map Prod.snd

def registration (request : Value) (docs : Materials) (pin target : String) : Option Registration := do
  let (fit,rectangle) ← projections? request
  let base ← CalibrationChronologyOriginals.registration fit docs pin target
  let r : Registration := ⟨base,rectangle⟩
  guard (base.calibrations.all fun c => (instruments r request docs c.1).isSome)
  return r

theorem registration_sources {request docs pin target r}
    (registered : registration request docs pin target = some r) :
    rectangle? request = some r.rectangle ∧
    (∃ fit, fitRequest? request = some fit ∧
      CalibrationChronologyOriginals.registration fit docs pin target = some r.base) ∧
    ∀ c ∈ r.base.calibrations, (instruments r request docs c.1).isSome = true := by
  unfold registration at registered
  obtain ⟨⟨fit,rectangle⟩,projected,rest⟩ := Option.bind_eq_some_iff.mp registered
  obtain ⟨base,adopted,rest⟩ := Option.bind_eq_some_iff.mp rest
  let original : Registration := ⟨base,rectangle⟩
  by_cases checked : base.calibrations.all (fun c => (instruments original request docs c.1).isSome) = true
  · have same : original = r := by simpa [original,checked] using rest
    subst r
    exact ⟨by simp [rectangle?,projected,original],⟨fit,by simp [fitRequest?,projected],adopted⟩,
      List.all_eq_true.mp checked⟩
  · simp [original,checked] at rest

#print axioms registration_sources
end SciCert.UQ.CalibrationChronologyJointOriginals
