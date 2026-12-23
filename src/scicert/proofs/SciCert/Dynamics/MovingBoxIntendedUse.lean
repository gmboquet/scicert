import SciCert.Geometry.MovingGrid

/-! Original discrepancy inputs for one registered stock observable. The two
finite-model enclosures come from separately checked moving-box histories. -/
namespace SciCert.Dynamics.MovingBoxIntendedUse

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Geometry.MovingGrid (Bytes txt wireLimits)

abbrev Band := ℚ × ℚ

def addBand (a b : Band) : Band := (a.1 + b.1, a.2 + b.2)
def subBand (a b : Band) : Band := (a.1 - b.2, a.2 - b.1)

def contains (band : Band) (value : ℝ) : Prop := (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)

theorem addBand_sound (a b : Band) (x y : ℝ) (hx : contains a x) (hy : contains b y) :
    contains (addBand a b) (x + y) := by
  simp only [contains, addBand, Rat.cast_add] at *
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem subBand_sound (a b : Band) (x y : ℝ) (hx : contains a x) (hy : contains b y) :
    contains (subBand a b) (x - y) := by
  simp only [contains, subBand, Rat.cast_sub] at *
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem transport_sound (reference observed intended shift : Band) (x m n d : ℝ)
    (hx : contains reference x) (hm : contains observed m) (hn : contains intended n) (hd : contains shift d) :
    contains (addBand (addBand intended (subBand reference observed)) shift) (n + (x - m) + d) :=
  addBand_sound _ _ _ _ (addBand_sound _ _ _ _ hn (subBand_sound _ _ _ _ hx hm)) hd

private def number := rational? 256

private def band? (v : Value) : Option Band := do
  let [lo, hi] ← array? number v | none
  guard (lo ≤ hi)
  return (lo, hi)

private def optionalBand? : Value → Option (Option Band)
  | .null => some none
  | value => some <$> band? value

structure Observable where
  receiver : String
  frame : String
  datum : String
  time : ℚ
  box : String
  deriving DecidableEq

structure Selection where
  request : String
  calibration : String
  intended : String
  reference : String
  discrepancy : String
  observable : Observable

structure Projection where
  observedDiscrepancy : Band
  structuralShift : Option Band
  prediction : Option Band
  unbounded : List String
  status : String
  deriving DecidableEq

private def observable? (expected : Observable) (v : Value) : Option Unit := do
  let f ← object? ["receiver_grid_digest", "frame", "time_datum", "time_s", "box", "unit"] v
  literal? expected.receiver (← field? f "receiver_grid_digest")
  literal? expected.frame (← field? f "frame")
  literal? expected.datum (← field? f "time_datum")
  literal? expected.box (← field? f "box")
  literal? "kg" (← field? f "unit")
  guard ((← number (← field? f "time_s")) == expected.time)

private def history? (pin : String) (v : Value) : Option Unit := do
  let f ← object? ["history_source_digest", "binding", "history_request_digest", "history_report_digest"] v
  literal? pin (← field? f "history_request_digest")

private def request? (id : Selection) (v : Value) : Option (List String × ℚ) := do
  let f ← object? ["format", "observed", "intended", "reference_digest", "discrepancy_digest",
    "required_mechanisms", "maximum_predictive_width_kg"] v
  literal? "scicert-moving-box-intended-use-request/1" (← field? f "format")
  history? id.calibration (← field? f "observed")
  history? id.intended (← field? f "intended")
  literal? id.reference (← field? f "reference_digest")
  literal? id.discrepancy (← field? f "discrepancy_digest")
  let names ← array? txt (← field? f "required_mechanisms")
  let width ← number (← field? f "maximum_predictive_width_kg")
  guard (!names.isEmpty && names.Nodup && 0 < width)
  return (names, width)

private def reference? (id : Selection) (v : Value) : Option Band := do
  let f ← object? ["format", "observed_history_request_digest", "observable", "reference_interval_kg",
    "reference_basis_digest"] v
  literal? "scicert-moving-box-observed-reference/1" (← field? f "format")
  literal? id.calibration (← field? f "observed_history_request_digest")
  observable? id.observable (← field? f "observable")
  let value ← band? (← field? f "reference_interval_kg")
  guard (0 ≤ value.1)
  return value

private def premise? (id : Selection) (name : String) (interval : Band) (v : Value) : Option Unit := do
  let f ← object? ["format", "mechanism", "observable", "observed_history_request_digest",
    "intended_history_request_digest", "interval_kg", "basis"] v
  literal? "scicert-moving-box-structural-discrepancy-premise/1" (← field? f "format")
  literal? name (← field? f "mechanism")
  literal? id.calibration (← field? f "observed_history_request_digest")
  literal? id.intended (← field? f "intended_history_request_digest")
  observable? id.observable (← field? f "observable")
  guard ((← band? (← field? f "interval_kg")) == interval)

private def channel? (id : Selection) (premises : List (String × Bytes)) (name : String)
    (v : Value) : Option (Option Band) := do
  let f ← object? ["interval_kg", "basis_digest"] v
  match (← field? f "interval_kg"), (← field? f "basis_digest") with
  | .null, .null => return none
  | interval, .string pin =>
    let value ← band? interval
    let raw ← premises.lookup pin
    decodeBytes (premise? id name value) raw wireLimits
    return some value
  | _, _ => none

private def discrepancy? (id : Selection) (names : List String) (premises : List (String × Bytes))
    (v : Value) : Option (List (String × Option Band)) := do
  let f ← object? ["format", "observed_history_request_digest", "intended_history_request_digest",
    "reference_digest", "observable", "channels"] v
  literal? "scicert-moving-box-structural-discrepancy/1" (← field? f "format")
  literal? id.calibration (← field? f "observed_history_request_digest")
  literal? id.intended (← field? f "intended_history_request_digest")
  literal? id.reference (← field? f "reference_digest")
  observable? id.observable (← field? f "observable")
  let channels ← object? names (← field? f "channels")
  names.mapM fun name => do
    let interval ← channel? id premises name (← field? channels name)
    return (name, interval)

def derive (id : Selection) (originalRequest originalReference originalDiscrepancy : Bytes)
    (premises : List (String × Bytes)) (observed intended : Band) (numericallySupported : Bool) : Option Projection := do
  let (names, maximumWidth) ← decodeBytes (request? id) originalRequest wireLimits
  let reference ← decodeBytes (reference? id) originalReference wireLimits
  let channels ← decodeBytes (discrepancy? id names premises) originalDiscrepancy wireLimits
  let observedError := subBand reference observed
  let unbounded := channels.filterMap (fun row => if row.2.isNone then some row.1 else none)
  let allShifts := (channels.filterMap Prod.snd).foldl addBand (0, 0)
  let shift := if unbounded.isEmpty then some allShifts else none
  let prediction := if numericallySupported then shift.map (addBand (addBand intended observedError)) else none
  let status := if !numericallySupported then "OPEN_NUMERICAL_SUPPORT" else match prediction with
    | none => "OPEN_STRUCTURAL_DISCREPANCY"
    | some result => if result.2 - result.1 ≤ maximumWidth then "CONDITIONAL_INTENDED_USE_BOUND" else "OPEN_PREDICTIVE_WIDTH"
  return ⟨observedError, shift, prediction, unbounded, status⟩

private def report? (id : Selection) (v : Value) : Option Projection := do
  let f ← object? ["format", "request_digest", "status", "history_selections", "observable", "originals",
    "reference_interval_kg", "observed_model_interval_kg", "observed_discrepancy_kg", "intended_model_interval_kg",
    "structural_discrepancy_shift_kg", "structural_discrepancy_channels", "unbounded_mechanisms",
    "prediction_interval_kg", "maximum_predictive_width_kg", "structural_premises_independently_justified",
    "native_correspondence_established", "empirical_qualification_established"] v
  literal? "scicert-moving-box-intended-use-report/1" (← field? f "format")
  literal? id.request (← field? f "request_digest")
  observable? id.observable (← field? f "observable")
  return ⟨← band? (← field? f "observed_discrepancy_kg"), ← optionalBand? (← field? f "structural_discrepancy_shift_kg"),
    ← optionalBand? (← field? f "prediction_interval_kg"), ← array? txt (← field? f "unbounded_mechanisms"),
    ← txt (← field? f "status")⟩

def reportProjection (id : Selection) (raw : Bytes) : Option Projection := decodeBytes (report? id) raw wireLimits

end SciCert.Dynamics.MovingBoxIntendedUse
