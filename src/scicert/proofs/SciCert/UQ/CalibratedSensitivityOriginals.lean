import SciCert.Wire.StableSort
import SciCert.UQ.ProxyCalibrationOriginals
import SciCert.UQ.CalibratedSensitivity

/-! A registered alternative selects one calibrated study and reduction. Comparisons use
one physical target, including its affine clock, and the very same original measurements.
Bounds on the clock variables and the forward and calibration laws can vary by alternative. -/
namespace SciCert.UQ.CalibratedSensitivityOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open SciCert.Statistics.AffineMeasurementOriginals (Fields label? inventory)
open ProxyCalibration (Band)

abbrev Materials := List (String × Value)

structure Choice where
  name : String
  wrapper : String
  reduction : String
  deriving DecidableEq

def choices (request protocol : Value) (protocolPin target : String) (names : List String) : Option (List Choice) := do
  let q ← object? ["format","protocol_digest","target_id"] request
  literal? "scicert-calibrated-history-sensitivity-request/1" (← field? q "format")
  literal? protocolPin (← field? q "protocol_digest")
  literal? target (← field? q "target_id")
  let p ← object? ["format","target_id","alternatives"] protocol
  literal? "scicert-calibrated-history-alternatives/1" (← field? p "format")
  literal? target (← field? p "target_id")
  guard (2 ≤ names.length ∧ names.Pairwise (· < ·) ∧ names.all SciCert.Statistics.AffineMeasurementOriginals.named)
  let roster ← object? names (← field? p "alternatives")
  names.mapM fun name => do
    let a ← object? ["model_digest","trajectory_reduction"] (← field? roster name)
    let .string wrapper ← field? a "model_digest" | none
    guard (Measures.digestSyntax wrapper)
    let .string reduction ← field? a "trajectory_reduction" | none
    guard (["drop-quadratic-from-origin/v1", "centered-affine-on-age-support/v1"].contains reduction)
    return ⟨name,wrapper,reduction⟩

def Choice.request (c : Choice) (target : String) : Value :=
  .object [("format", .string "scicert-calibrated-history-set-request/1"), ("model_digest", .string c.wrapper),
    ("target_id", .string target), ("trajectory_reduction", .string c.reduction)]

structure Age where
  offset : ℚ
  coefficients : List (String × ℚ)
  deriving DecidableEq

private def age? (v : Value) : Option Age := do
  let f ← object? ["constant","coefficients"] v
  let offset ← rational? 256 (← field? f "constant")
  let .object terms ← field? f "coefficients" | none
  let coefficients ← terms.mapM fun (name,value) => do return (name, ← rational? 256 value)
  return ⟨offset, (coefficients.filter (fun t => t.2 != 0)).stableSort (fun a b => a.1 ≤ b.1)⟩

private def Age.range? (age : Age) (bounds : Fields) : Option Band := do
  let extrema ← age.coefficients.mapM fun (name,a) => do
    let (lo,hi) ← ProxyCalibrationOriginals.band? (← field? bounds name)
    return (min (a*lo) (a*hi), max (a*lo) (a*hi))
  return (age.offset + (extrema.map Prod.fst).sum, age.offset + (extrema.map Prod.snd).sum)

structure Target where
  id : String
  meaning : String
  type : Measures.Ty
  state : String
  support : String
  datum : String
  timeUnit : String
  age : Age
  deriving DecidableEq

structure Measurement where
  name : String
  source : String
  quantity : String
  support : String
  type : Measures.Ty
  datum : String
  timeUnit : String
  deriving DecidableEq

structure Context where
  target : Target
  readings : List Measurement
  deriving DecidableEq

private def measurement? (materials : Materials) (name : String) (v : Value) : Option Measurement := do
  let f ← object? ["quantity","support","unit","source"] v
  let .string pin ← field? f "source" | none
  let reading ← materials.lookup pin
  let r ← object? ["format","channel","quantity","support","unit","time_unit","time_datum","age","value","absolute_error"] reading
  literal? "scicert-bounded-channel-observation/4" (← field? r "format")
  literal? name (← field? r "channel")
  let qty ← label? (← field? f "quantity")
  let support ← label? (← field? f "support")
  literal? qty (← field? r "quantity")
  literal? support (← field? r "support")
  let u ← MeasureSource.unit? 256 (← field? f "unit")
  let observed ← MeasureSource.unit? 256 (← field? r "unit")
  guard (observed.type = u.type)
  let .string datum ← field? r "time_datum" | none
  literal? "s" (← field? r "time_unit")
  return ⟨name,pin,qty,support,u.type,datum,"s"⟩

def context (model : Value) (materials : Materials) (channels : List String) : Option (Context × Band) := do
  let .object fs := model | none
  literal? "scicert-finite-world-measurement-model/4" (← field? fs "format")
  let id ← label? (← field? fs "target_id")
  let coordinate ← object? ["canonical_meaning","display_unit","chart"] (← field? fs "target_coordinate")
  let meaning ← label? (← field? coordinate "canonical_meaning")
  let chart ← MeasureSource.unit? 256 (← field? coordinate "chart")
  let probes ← object? ["channels","target"] (← field? fs "probes")
  let target ← object? ["state","support","time_datum","age","structural_error"] (← field? probes "target")
  let state ← label? (← field? target "state")
  let support ← label? (← field? target "support")
  let .string datum ← field? target "time_datum" | none
  let age ← age? (← field? target "age")
  let .object bounds ← field? fs "nuisance_bounds" | none
  let ageRange ← age.range? bounds
  let roster ← inventory (← field? fs "channels") channels 1
  let readings ← channels.mapM fun name => do measurement? materials name (← field? roster name)
  return (⟨⟨id,meaning,chart.type,state,support,datum,"s",age⟩,readings⟩,ageRange)

/-- Compare the reported common physical coordinate and original reading roster with each
alternative's decoded model. Unit chart scale/offset may differ in equivalent encodings. -/
def reportedContext (target measurements : Value) (channels : List String) : Option Context := do
  let t ← object? ["target_id","canonical_meaning","unit_type","state","support","time_datum","time_unit","age"] target
  let roster ← inventory measurements channels 1
  let readings ← channels.mapM fun name => do
    let f ← object? ["source","quantity","support","unit_type","time_datum","time_unit"] (← field? roster name)
    return (⟨name, ← label? (← field? f "source"), ← label? (← field? f "quantity"), ← label? (← field? f "support"),
      ← MeasureSource.type? (← field? f "unit_type"), ← label? (← field? f "time_datum"),
      ← label? (← field? f "time_unit")⟩ : Measurement)
  return ⟨⟨← label? (← field? t "target_id"), ← label? (← field? t "canonical_meaning"),
    ← MeasureSource.type? (← field? t "unit_type"), ← label? (← field? t "state"), ← label? (← field? t "support"),
    ← label? (← field? t "time_datum"), ← label? (← field? t "time_unit"), ← age? (← field? t "age")⟩,readings⟩

structure Inputs where
  wrapper : Value
  model : Value
  request : Value
  curves : Materials
  readings : Materials
  laws : Materials

private def loadPins (docs : Materials) (pins : List String) : Option Materials :=
  ((pins.stableSort (fun a b => a ≤ b)).eraseDups).mapM fun pin => do return (pin, ← docs.lookup pin)

private def links (fields : Fields) (key : String) : Option (List String) :=
  fields.mapM fun (_,v) => do
    let .object f := v | none
    let .string pin ← field? f key | none
    pure pin

/-- Follow the selected wrapper's own pointers to all quantitative originals.
A protocol that registers one common physical model also checks its pin here. -/
def inputsForRequest (docs : Materials) (target wrapperPin : String) (request : Value)
    (physicalPin : Option String := none) : Option Inputs := do
  let wrapper ← docs.lookup wrapperPin
  let f ← object? ["format","physical_model","calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? f "format")
  let .string pin ← field? f "physical_model" | none
  if let some required := physicalPin then guard (pin = required)
  let model ← docs.lookup pin
  let .object m := model | none
  literal? target (← field? m "target_id")
  let .object cs ← field? f "calibrations" | none
  let curvePins ← cs.mapM fun (_,v) => do
    let .string p := v | none
    pure p
  let .object channels ← field? m "channels" | none
  let .object worlds ← field? m "worlds" | none
  return ⟨wrapper,model,request, ← loadPins docs curvePins,
    ← loadPins docs (← links channels "source"), ← loadPins docs (← links worlds "dynamics")⟩

def inputs (docs : Materials) (target : String) (c : Choice) : Option Inputs :=
  inputsForRequest docs target c.wrapper (c.request target)

def selectInputs (req protocol : Value) (docs : Materials) (pin target : String) (names : List String)
    (index : Nat) : Option Inputs := do
  let roster ← choices req protocol pin target names
  let c ← roster[index]?
  inputs docs target c

def sharedContext (req protocol : Value) (docs : Materials) (pin target : String)
    (names channels : List String) (quantity readings : Value) : Option (List Band) := do
  let roster ← choices req protocol pin target names
  let expected ← reportedContext quantity readings channels
  roster.mapM fun c => do
    let original ← inputs docs target c
    let (found,age) ← context original.model original.readings channels
    guard (found = expected)
    return age

private theorem any_cons (a : ℝ → Prop) (ps : List (ℝ → Prop)) (y : ℝ) :
    CalibratedWorldUnion.anyPhysical (a :: ps) y ↔ a y ∨ CalibratedWorldUnion.anyPhysical ps y := by
  constructor
  · rintro ⟨p,hp,h⟩
    rcases List.mem_cons.mp hp with rfl | ht
    · exact Or.inl h
    · exact Or.inr ⟨p,ht,h⟩
  · rintro (h | ⟨p,hp,h⟩)
    · exact ⟨a,by simp,h⟩
    · exact ⟨p,List.mem_cons_of_mem _ hp,h⟩

theorem align {ps qs : List (ℝ → Prop)}
    (linked : List.Forall₂ (fun p q : ℝ → Prop => ∀ y, p y ↔ q y) ps qs) (y : ℝ) :
    (CalibratedWorldUnion.anyPhysical ps y ↔ CalibratedWorldUnion.anyPhysical qs y) ∧
    (CalibratedSensitivity.allPhysical ps y ↔ CalibratedSensitivity.allPhysical qs y) := by
  induction linked with
  | nil => exact ⟨Iff.rfl,Iff.rfl⟩
  | cons head _ ih =>
    constructor
    · rw [any_cons, any_cons]
      exact or_congr (head y) ih.1
    · simpa only [CalibratedSensitivity.allPhysical, List.forall_mem_cons] using and_congr (head y) ih.2

#print axioms align

end SciCert.UQ.CalibratedSensitivityOriginals
