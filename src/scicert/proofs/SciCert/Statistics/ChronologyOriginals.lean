import SciCert.Statistics.ChronologyAffineCells

/-! Original chronology input for the version 2 stratigraphic projection.
The host binds SHA-256 identities to the byte documents. The decoder recovers
calendar coordinates, the complete cell roster, and the labelled constraints. -/
namespace SciCert.Statistics.ChronologyOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineMeasurementOriginals (Fields Document read readFiles readFiles_sound)
open ChronologyAffineCells (DateBand Plane rectangle)

private def alnum (c : Char) : Bool :=
  decide (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ ('0' ≤ c ∧ c ≤ '9'))

private def id? (v : Value) : Option String := do
  let .string name := v | none
  let head :: tail := name.toList | none
  guard (alnum head && name.length ≤ 128 &&
    tail.all (fun c => alnum c || ['_', '.', ':', '/', '-'].contains c))
  return name

private def pin? (v : Value) : Option String := do
  let .string pin := v | none
  guard (Measures.digestSyntax pin)
  return pin

private def entries? (v : Value) (minimum maximum : Nat) : Option (List Value) := do
  let .array entries := v | none
  guard (minimum ≤ entries.length ∧ entries.length ≤ maximum)
  return entries

private def dictionary? (v : Value) : Option Fields := do
  let .object fields := v | none
  let keys := fields.map Prod.fst
  guard (!keys.isEmpty && keys.length ≤ 32 && keys.all (fun k => (id? (.string k)).isSome))
  guard keys.Nodup
  return fields

private def pair? (v : Value) : Option (ℚ × ℚ) := do
  let .array [a,b] := v | none
  return (← rational? 96 a, ← rational? 96 b)

private def interval? (v : Value) : Option (ℚ × ℚ) := do
  let (lower, upper) ← pair? v
  guard (lower ≤ upper)
  return (lower, upper)

private def axis? : Value → Option (ℚ × ℚ)
  | .string "calendar-year-BP1950" => some (0, 1)
  | .string "calendar-kyr-BP1950" => some (0, 1000)
  | .string "calendar-Myr-BP1950" => some (0, 1000000)
  | .string "year-CE" => some (1950, -1)
  | _ => none

private def pointInAxis (axis : ℚ × ℚ) (x : ℚ) : ℚ := axis.1 + axis.2 * x

private def affineInAxis (axis shape : ℚ × ℚ) : ℚ × ℚ :=
  (pointInAxis axis shape.1, axis.2 * shape.2)

private def atParameter (affine : ℚ × ℚ) (y : ℚ) : ℚ := affine.1 + affine.2 * y

structure Location where
  name : String
  «section» : String
  depth : ℚ
  side : String
  family : String
  deriving DecidableEq

private def location? (v : Value) : Option Location := do
  let f ← object? ["id","section","depth","side","family"] v
  let name ← id? (← field? f "id")
  let «section» ← id? (← field? f "section")
  let depth ← rational? 96 (← field? f "depth")
  let .string side ← field? f "side" | none
  guard (["unique","shallower","deeper"].contains side)
  let family ← id? (← field? f "family")
  return ⟨name, «section», depth, side, family⟩

private structure Segment where
  depth : ℚ × ℚ
  startAge : ℚ × ℚ
  endAge : ℚ × ℚ
  contact : String

private def segment? (axis domain : ℚ × ℚ) (v : Value) : Option Segment := do
  let f ← object? ["depth","start_age","end_age","contact"] v
  let depth ← interval? (← field? f "depth")
  guard (depth.1 < depth.2)
  let startAge := affineInAxis axis (← pair? (← field? f "start_age"))
  let endAge := affineInAxis axis (← pair? (← field? f "end_age"))
  guard (atParameter startAge domain.1 ≤ atParameter endAge domain.1 ∧
         atParameter startAge domain.2 ≤ atParameter endAge domain.2)
  let .string contact ← field? f "contact" | none
  return ⟨depth, startAge, endAge, contact⟩

private def connected (domain : ℚ × ℚ) (a b : Segment) : Bool :=
  decide (a.depth.2 = b.depth.1 ∧
    ((b.contact = "continuous" ∧ a.endAge = b.startAge) ∨
     (b.contact = "hiatus" ∧ atParameter a.endAge domain.1 < atParameter b.startAge domain.1 ∧
      atParameter a.endAge domain.2 < atParameter b.startAge domain.2)))

private def profile? (axis domain : ℚ × ℚ) (v : Value) : Option (List Segment) := do
  let profile ← (← entries? v 1 64).mapM (segment? axis domain)
  let head :: rest := profile | none
  guard (head.contact = "top" ∧ (profile.zip rest).all (fun (a,b) => connected domain a b))
  return profile

private abbrev Sections := List (String × List Segment)

private structure Archive where
  parameter : String
  domain : ℚ × ℚ
  histories : List (String × Sections)

private def archive? (v : Value) : Option Archive := do
  let f ← object? ["format","time_axis","depth_axis","deposition_parameter","parameter_range","histories"] v
  literal? "scicert-joint-age-depth-histories/1" (← field? f "format")
  literal? "metre-positive-down" (← field? f "depth_axis")
  let axis ← axis? (← field? f "time_axis")
  let parameter ← id? (← field? f "deposition_parameter")
  let domain ← interval? (← field? f "parameter_range")
  let histories ← (← entries? (← field? f "histories") 1 16).mapM fun item => do
    let row ← object? ["id","sections"] item
    let name ← id? (← field? row "id")
    let sections ← (← dictionary? (← field? row "sections")).mapM fun (s, raw) => do
      return (s, ← profile? axis domain raw)
    return (name, sections)
  guard (histories.map Prod.fst).Nodup
  return ⟨parameter, domain, histories⟩

private def sampleAge (segments : Sections) (loc : Location) : Option (ℚ × ℚ) := do
  let profile ← segments.lookup loc.section
  let covering := profile.filter (fun p => decide (p.depth.1 ≤ loc.depth ∧ loc.depth ≤ p.depth.2))
  if let [_, downstream] := covering then
    guard (downstream.contact != "hiatus" || loc.side != "unique")
  let chosen ← (covering.filter fun p =>
    if loc.side = "shallower" then decide (p.depth.1 < loc.depth)
    else if loc.side = "deeper" then decide (loc.depth < p.depth.2) else true).head?
  let t := (loc.depth - chosen.depth.1) / (chosen.depth.2 - chosen.depth.1)
  let (a,c) := chosen.startAge
  let (b,d) := chosen.endAge
  return (a + t * (b - a), c + t * (d - c))

private structure Calibration where
  parameter : String
  knots : List ℚ
  groups : List (String × List ℚ)

private def calibration? (v : Value) : Option Calibration := do
  let f ← object? ["format","axis","calibration_parameter","knots","groups"] v
  literal? "scicert-shared-calibration-curve/1" (← field? f "format")
  literal? "calendar-year-BP1950" (← field? f "axis")
  let parameter ← id? (← field? f "calibration_parameter")
  let knots ← (← entries? (← field? f "knots") 2 32).mapM (rational? 96)
  guard (knots.Pairwise (· < ·))
  let groups ← (← dictionary? (← field? f "groups")).mapM fun (name, raw) => do
    let offsets ← array? (rational? 96) raw
    guard (offsets.length = knots.length)
    return (name, offsets)
  return ⟨parameter, knots, groups⟩

private structure Control where
  pin : String
  role : String
  location : Location
  group : String
  observed : ℚ × ℚ

private def control? (files : Fields) (curve : Calibration) (v : Value) : Option Control := do
  let f ← object? ["id","source","role"] v
  let name ← id? (← field? f "id")
  let pin ← pin? (← field? f "source")
  let .string role ← field? f "role" | none
  guard (["fit","withheld","tuned"].contains role)
  let raw ← object? ["format","location","axis","observation","group"] (← files.lookup pin)
  literal? "scicert-joint-dated-control/1" (← field? raw "format")
  let location ← location? (← field? raw "location")
  guard (location.name = name)
  let group ← id? (← field? raw "group")
  guard (curve.groups.lookup group).isSome
  let axis ← axis? (← field? raw "axis")
  let (lower, upper) ← interval? (← field? raw "observation")
  let a := pointInAxis axis lower
  let b := pointInAxis axis upper
  return ⟨pin, role, location, group, (min a b, max a b)⟩

private def selectWithheld (controls : List Control) (events : List Location)
    (selected : List String) : Option (List Control) := do
  guard (selected.length ≤ 64 ∧ selected.Nodup)
  let excluded := ((controls.filter fun c => c.role != "withheld").map fun c => c.location.family) ++
    events.map Location.family
  let result ← selected.mapM fun name =>
    controls.find? (fun c => c.location.name == name && c.role == "withheld" && !excluded.contains c.location.family)
  guard (result.map (fun c => c.location.family)).Nodup
  return result

abbrev LabelledPlane := List String × Plane

structure Cell where
  index : Nat
  fitRows : List LabelledPlane
  withheldRows : List LabelledPlane
  deriving DecidableEq

structure EventAge where
  location : Location
  yearsBP : ℚ × ℚ
  deriving DecidableEq

structure History where
  name : String
  events : List EventAge
  cells : List Cell
  deriving DecidableEq

structure Reconstruction where
  calibration : String
  deposition : String
  histories : List History
  deriving DecidableEq

private def band? (curve : Calibration) (ages : List (String × (ℚ × ℚ))) (i : Nat) (x0 x1 : ℚ)
    (c : Control) : Option (List LabelledPlane) := do
  let offsets ← curve.groups.lookup c.group
  let left ← offsets[i]?
  let right ← offsets[i+1]?
  let slope := (right - left) / (x1 - x0)
  let (ageBase, ageSlope) ← ages.lookup c.location.name
  let band : DateBand := ⟨ageBase, ageSlope, left - slope * x0, slope, c.observed.1, c.observed.2⟩
  return List.zipWith (fun side row => (["dated-control", c.location.name, side], row))
    ["lower","upper"] band.rows

private def cells? (curve : Calibration) (domain : ℚ × ℚ) (ages : List (String × (ℚ × ℚ)))
    (fitted withheld : List Control) : Option (List Cell) :=
  (List.range (curve.knots.length - 1)).mapM fun i => do
    let x0 ← curve.knots[i]?
    let x1 ← curve.knots[i+1]?
    let bounds := [
      ["chronology-bound","calibration","upper"], ["chronology-bound","calibration","lower"],
      ["chronology-bound","deposition","upper"], ["chronology-bound","deposition","lower"]]
    let fit ← fitted.mapM (band? curve ages i x0 x1)
    let held ← withheld.mapM (band? curve ages i x0 x1)
    return ⟨i, bounds.zip (rectangle x0 x1 domain.1 domain.2) ++ fit.flatten, held.flatten⟩

private def contrast? (names : List String) (v : Value) : Option String := do
  let row ← object? ["id","left","right"] v
  let name ← id? (← field? row "id")
  let left ← id? (← field? row "left")
  let right ← id? (← field? row "right")
  guard (names.contains left && names.contains right && left != right)
  return name

/-- The request and its entire original attachment inventory determine the
chronological affine rows and event curves. The selected withheld names come
from the separate composed study request. An empty selection emits fit rows. -/
def reconstructValues (request : Value) (files : Fields) (selected : List String)
    (released : Option (String × String)) : Option Reconstruction := do
  let q ← object? ["format","request_id","model","calibration","controls","events","contrasts"] request
  literal? "scicert-joint-chronology-request/1" (← field? q "format")
  let _ ← id? (← field? q "request_id")
  let modelPin ← pin? (← field? q "model")
  let curvePin ← pin? (← field? q "calibration")
  let model ← archive? (← files.lookup modelPin)
  let curve ← calibration? (← files.lookup curvePin)
  guard (model.parameter != curve.parameter)
  let events ← (← entries? (← field? q "events") 1 32).mapM location?
  let names := events.map Location.name
  guard names.Nodup
  let contrasts ← (← entries? (← field? q "contrasts") 1 32).mapM (contrast? names)
  guard contrasts.Nodup
  let registered ← entries? (← field? q "controls") 1 64
  let (roster, selected) ← match released with
    | none => some (registered, selected)
    | some (name, pin) => do
      guard (selected.isEmpty && registered.length < 64)
      let entry := Value.object [("id", .string name), ("source", .string pin), ("role", .string "withheld")]
      pure (registered ++ [entry], [name])
  let controls ← roster.mapM (control? files curve)
  guard (controls.map (fun c => c.location.name)).Nodup
  let pins := modelPin :: curvePin :: controls.map Control.pin
  guard (pins.Nodup ∧ (files.map Prod.fst).Perm pins)
  let fitted := controls.filter (fun c => c.role == "fit")
  guard (!fitted.isEmpty)
  let withheld ← selectWithheld controls events selected
  guard (model.histories.length * (curve.knots.length - 1) *
      (controls.length + events.length + contrasts.length) ≤ 32768)
  let histories ← model.histories.mapM fun (name, sections) => do
    let controlAges ← controls.mapM fun c => do
      return (c.location.name, ← sampleAge sections c.location)
    let eventAges ← events.mapM fun e => do
      return EventAge.mk e (← sampleAge sections e)
    let cells ← cells? curve model.domain controlAges fitted withheld
    return History.mk name eventAges cells
  return ⟨curve.parameter, model.parameter, histories⟩

def reconstruct (request : List UInt8) (files : List (String × List UInt8)) (selected : List String)
    (released : Option (String × String)) : Option Reconstruction := do
  reconstructValues (← read request) (← readFiles files) selected released

private theorem document_of_read {bytes value} (h : read bytes = some value) : Document bytes value := by
  obtain ⟨parsed, doc, adm, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc, adm⟩

theorem reconstruct_sound {request files selected released result}
    (h : reconstruct request files selected released = some result) :
    ∃ r originals, Document request r ∧
      List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) => b.1 = v.1 ∧ Document b.2 v.2)
        files originals ∧ reconstructValues r originals selected released = some result := by
  cases hr : read request <;> simp [reconstruct, hr] at h
  rename_i r
  cases hf : readFiles files <;> simp [hf] at h
  rename_i originals
  exact ⟨r, originals, document_of_read hr, readFiles_sound hf, h⟩

#print axioms reconstruct_sound
end SciCert.Statistics.ChronologyOriginals
