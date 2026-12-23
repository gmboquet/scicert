import SciCert.UQ.CoupledGuardedObservations
import SciCert.UQ.CoupledGuardedOriginals

/-! Original registrations for bounded measurements made at the terminal time of a guarded history. -/
namespace SciCert.UQ.CoupledGuardedObservationOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics SciCert.Scientific
open CoupledGuardedObservations (Sensor)
open DissipativeWindowOriginals (Window)
open AffineProjection (Interval)

abbrev Materials := List (String × Value)

private def datedEpoch (format : Value) : Bool :=
  (literal? "scicert-coupled-guarded-epoch-request/2" format).isSome ||
    (literal? "scicert-coupled-guarded-epoch-request/3" format).isSome

private def packet (epoch : Bool) (req : Value) := do
  let f ← object? ["format","model_digest","target_id","steps","window","guard","response","observations_digest"] req
  let format ← field? f "format"
  if epoch then
    guard ((literal? "scicert-coupled-guarded-epoch-request/1" format).isSome || datedEpoch format)
  else
    literal? "scicert-coupled-guarded-observations-request/1" format
  return f

private def orderedObject (keys : List String) (v : Value) : Option Value := do
  let fs ← object? keys v
  let items ← keys.mapM fun k => do return (k, ← field? fs k)
  return .object items

private def guarded (epoch : Bool) (req : Value) : Option Value := do
  let f ← packet epoch req
  let g ← orderedObject ["direction","threshold","unit"] (← field? f "guard")
  let r ← orderedObject ["rate_per_second","reset_offset","reset_scale","time_unit","unit"] (← field? f "response")
  let win ← orderedObject ["lower","time_datum","time_unit","upper"] (← field? f "window")
  return .object [("format",.string "scicert-coupled-guarded-response-request/1"),("guard",g),
    ("model_digest",← field? f "model_digest"),("response",r),("steps",← field? f "steps"),
    ("target_id",← field? f "target_id"),("window",win)]

def guardedRequest := guarded false
def epochGuardedRequest := guarded true

/-- Equality of registered JSON contents up to object order. Exhausting the comparison
depth fails registration instead of declaring distinct acquisitions. -/
private def sameJson : Nat → Value → Value → Option Bool
  | 0, _, _ => none
  | _+1, .null,.null => some true
  | _+1, .bool x,.bool y => some (x == y)
  | _+1, .integer x,.integer y => some (x == y)
  | _+1, .string x,.string y => some (x == y)
  | n+1, .array xs,.array ys => do
    if xs.length != ys.length then return false
    (xs.zip ys).allM fun p => sameJson n p.1 p.2
  | n+1, .object xs,.object ys => do
    if xs.length != ys.length then return false
    xs.allM fun p => match ys.lookup p.1 with
      | none => some false
      | some y => sameJson n p.2 y
  | _+1, _, _ => some false

structure Entry where
  sensor : Sensor
  quantity : String
  support : String
  datum : String
  date : Interval
  unit : Measures.Unit
  rawError : ℚ
  width : ℚ

structure View where
  name : String
  reading : String
  calibration : String
  quantity : String
  support : String
  datum : String
  date : Interval
  unit : Measures.Unit
  rawError : ℚ
  width : ℚ
  measured : Interval
  discrepancy : ℚ
  domain : Option Interval
  preimage : List Interval
  deriving DecidableEq

def view (scale offset : ℚ) (e : Entry) : View :=
  let s := e.sensor
  ⟨s.name,s.readingPin,s.calibrationPin,e.quantity,e.support,e.datum,e.date,e.unit,e.rawError,
    e.width,s.readingBand,s.transfer.discrepancy,CoupledGuardedObservations.domain scale offset s,
    CoupledGuardedObservations.inverse scale offset s⟩

private def pin? : Value → Option String
  | .string p => if Measures.digestSyntax p then some p else none
  | _ => none

private def readEntry (docs : Materials) (state support : String) (win : Window) (epoch : Option Interval)
    (restrictDate : Bool)
    (unit : Measures.Unit) (baseChannels : Materials) (name : String) (spec : Value) : Option Entry := do
  let roles ← object? ["reading","calibration"] spec
  let readPin ← pin? (← field? roles "reading")
  let curvePin ← pin? (← field? roles "calibration")
  let reading ← docs.lookup readPin
  let old? := baseChannels.lookup name
  if let some (.object old) := old? then
    let prefitPin ← pin? (← field? old "source")
    guard (prefitPin != readPin)
    let duplicate ← sameJson 128 reading (← docs.lookup prefitPin)
    guard (!duplicate)
  let observed ← ProxyCalibrationOriginals.readDatedObservation reading
  literal? "scicert-bounded-channel-observation/4" (← field? observed.fields "format")
  literal? name (← field? observed.fields "channel")
  literal? support (← field? observed.fields "support")
  literal? win.datum (← field? observed.fields "time_datum")
  literal? "s" (← field? observed.fields "time_unit")
  let date ← ProxyCalibrationOriginals.band? (← field? observed.fields "age")
  match epoch with
  | none => guard (date = (win.upper,win.upper))
  | some a => if !restrictDate then guard (date.1 ≤ a.1 ∧ a.2 ≤ date.2) else pure ()
  let quantity ← AffineMeasurementOriginals.label? (← field? observed.fields "quantity")
  let rawError ← rational? 256 (← field? observed.fields "absolute_error")
  let transfer ← ProxyCalibrationOriginals.readTransfer (← docs.lookup curvePin) state quantity support win.datum observed.unit.type
  guard (transfer.inputType = unit.type)
  if h : observed.support.1 ≤ observed.support.2 then
    return ⟨⟨name,readPin,curvePin,transfer,observed.support,h⟩,quantity,support,win.datum,date,
      observed.unit,rawError,observed.width⟩
  else none

private def registerAt (epoch : Option Interval) (req : Value) (docs : Materials) (modelPin physicalPin target ensemblePin : String)
    (win : Window) (chart : String × ℚ × ℚ) : Option (List Entry) := do
  let r ← packet epoch.isSome req
  let restrictDate := datedEpoch (← field? r "format")
  literal? modelPin (← field? r "model_digest")
  literal? target (← field? r "target_id")
  literal? ensemblePin (← field? r "observations_digest")
  guard (Measures.digestSyntax ensemblePin)
  let .object wrapper ← docs.lookup modelPin | none
  literal? physicalPin (← field? wrapper "physical_model")
  let .object model ← docs.lookup physicalPin | none
  literal? target (← field? model "target_id")
  let .object ps ← field? model "probes" | none
  let .object probe ← field? ps "target" | none
  let state ← AffineMeasurementOriginals.label? (← field? probe "state")
  let support ← AffineMeasurementOriginals.label? (← field? probe "support")
  literal? win.datum (← field? probe "time_datum")
  let .object coord ← field? model "target_coordinate" | none
  literal? chart.1 (← field? coord "display_unit")
  let unit ← MeasureSource.unit? 256 (← field? coord "chart")
  guard (chart.2 = (unit.scale,unit.offset) ∧ 0 < unit.scale)
  let .object fitted ← field? model "channels" | none
  let keys := ["format","model_digest","target_id","observations"]
  let ensemble ← object? (if epoch.isSome then "epoch" :: keys else keys) (← docs.lookup ensemblePin)
  match epoch with
  | none => literal? "scicert-guarded-terminal-observation-set/1" (← field? ensemble "format")
  | some a =>
    literal? (if restrictDate then "scicert-guarded-epoch-observation-set/2" else
      "scicert-guarded-epoch-observation-set/1") (← field? ensemble "format")
    literal? "original-target-probe-age" (← field? ensemble "epoch")
    guard (win.lower ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ win.upper)
  literal? modelPin (← field? ensemble "model_digest")
  literal? target (← field? ensemble "target_id")
  let .object raw ← field? ensemble "observations" | none
  let names := (raw.map Prod.fst).mergeSort (· ≤ ·)
  let specs ← AffineMeasurementOriginals.inventory (.object raw) names 1
  let rows ← names.mapM fun name => do
    readEntry docs state support win epoch restrictDate unit fitted name (← field? specs name)
  guard ((rows.map (fun e => e.sensor.readingPin)).Nodup)
  let pins := (rows.map fun e => e.sensor.calibrationPin).eraseDups
  for pin in pins do
    let curve ← docs.lookup pin
    for other in pins do
      if pin < other then
        let duplicate ← sameJson 128 curve (← docs.lookup other)
        guard (!duplicate)
  return rows

def register := registerAt none

def registerEpoch (req : Value) (docs : Materials) (modelPin physicalPin target ensemblePin : String)
    (win : Window) (chart : String × ℚ × ℚ) (age : Interval) :=
  registerAt (some age) req docs modelPin physicalPin target ensemblePin win chart

/-- The literal age profile and its affine form in the original nuisance order. -/
def registeredAge (docs : Materials) (physicalPin : String) (published : Value) :
    Option ContinuousForwardOriginals.Form := do
  let .object model ← docs.lookup physicalPin | none
  let .object bounds ← field? model "nuisance_bounds" | none
  let .object probes ← field? model "probes" | none
  let .object target ← field? probes "target" | none
  let age ← field? target "age"
  guard (← sameJson 128 age published)
  ContinuousForwardOriginals.form? ((bounds.map Prod.fst).mergeSort (· ≤ ·)) age

theorem reading_dates {n} (w : CoupledHistoryOriginals.World n) (age : Interval) (es : List Entry)
    (contained : ∀ z, AffineFeasibility.Fits n w.prior z → ProxyCalibration.inside age (w.targetProbe.age.value z))
    (bounds : es.all (fun e => decide (e.date.1 ≤ age.1 ∧ age.2 ≤ e.date.2)) = true)
    (z : Fin n → ℝ) (prior : AffineFeasibility.Fits n w.prior z) (e : Entry) (mem : e ∈ es) :
    ProxyCalibration.inside e.date (w.targetProbe.age.value z) := by
  have h := contained z prior
  have d := of_decide_eq_true ((List.all_eq_true.mp bounds) e mem)
  exact ⟨(by exact_mod_cast d.1 : (e.date.1 : ℝ) ≤ (age.1 : ℝ)).trans h.1,
    h.2.trans (by exact_mod_cast d.2)⟩

#print axioms reading_dates

end SciCert.UQ.CoupledGuardedObservationOriginals
