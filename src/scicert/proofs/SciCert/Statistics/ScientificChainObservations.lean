import SciCert.Scientific.MeasureSource
import SciCert.Wire.Fields
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith

namespace SciCert.Statistics.ScientificChainObservations

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Scientific

abbrev Fields := List (String × Value)
abbrev Materials := List (String × List UInt8)

structure Link where
  role : String
  recordId : String
  partition : String
  pin : String
  deriving DecidableEq, Repr

def fields? : Value → Option Fields
  | .object fields => some fields
  | _ => none

def text? : Value → Option String
  | .string text => some text
  | _ => none

def textField (fields : Fields) (key : String) : Option String :=
  (field? fields key).bind text?

def objectField (fields : Fields) (key : String) : Option Fields :=
  (field? fields key).bind fields?

def rationalField (fields : Fields) (key : String) : Option ℚ :=
  (field? fields key).bind (rational? 4096)

def sharedForcingMethod : String := "verified-stage-error-through-joint-affine-history/v2"
def continuousForcingMethod : String := "verified-stage-error-through-continuous-joint-history/v3"

def forcingMethod (value : Value) : Option String := do
  let name ← text? value
  guard (name = "verified-stage-error-through-affine-history/v1" ∨ name = sharedForcingMethod ∨
    name = continuousForcingMethod)
  return name

-- Original documents are duplicate-free. Compare objects by key, independent
-- of their wire order, while keeping list order and every scalar value.
private def equalValue : Nat → Value → Value → Bool
  | 0, _, _ => false
  | _ + 1, .null, .null => true
  | _ + 1, .bool a, .bool b => a == b
  | _ + 1, .integer a, .integer b => a == b
  | _ + 1, .string a, .string b => a == b
  | fuel + 1, .array a, .array b =>
    a.length == b.length && (a.zip b).all (fun row => equalValue fuel row.1 row.2)
  | fuel + 1, .object a, .object b =>
    a.length == b.length && a.all (fun row =>
      match b.lookup row.1 with
      | some value => equalValue fuel row.2 value
      | none => false)
  | _ + 1, _, _ => false

private def fieldAgreement (left right : Fields) (key : String) : Option Unit := do
  let a ← field? left key
  let b ← field? right key
  guard (equalValue 128 a b = true)

private def original (row : Fields) (materials : Materials) (limits : Limits)
    (format : String) (keys : List String) : Option (String × Fields) := do
  let ref ← object? ["format","sha256","bytes","representation"] (← field? row "acquisition_attachment")
  literal? "scicert-bounded-acquisition-content/0.1" (← field? ref "format")
  literal? "measurement-record-json/v1" (← field? ref "representation")
  let pin ← textField ref "sha256"
  guard (Measures.digestSyntax pin = true)
  let size ← natural? limits.bytes (← field? ref "bytes")
  let bytes ← materials.lookup pin
  guard (bytes.length = size)
  let doc ← decodeBytes (object? ("format" :: keys)) bytes limits
  literal? format (← field? doc "format")
  return (pin, doc)

private def partition (row : Fields) : Option String := do
  let part ← textField row "partition"
  guard (part = "calibration" ∨ part = "withheld")
  return part

private def dateLink (chronology : Fields) (materials : Materials) (limits : Limits)
    (value : Value) : Option Link := do
  let row ← fields? value
  let keys := ["control_id","depth","age_interval","calibration_group"]
  let (pin, doc) ← original row materials limits "scicert-dated-control-measurement/1" ("time_axis" :: keys)
  fieldAgreement chronology doc "time_axis"
  for key in keys do
    fieldAgreement row doc key
  return ⟨"dated-chronology", ← textField row "control_id", ← partition row, pin⟩

private def fossilLink (materials : Materials) (limits : Limits) (value : Value) : Option Link := do
  let row ← fields? value
  let keys := ["observation_id","process_id","specimen_group","site_group","deposit","laboratory",
    "instrument","preservation_regime","recovered","observed_count_interval",
    "observed_class_distribution","source_family"]
  let (pin, doc) ← original row materials limits "scicert-fossil-observation-measurement/1" keys
  for key in keys do
    fieldAgreement row doc key
  return ⟨"fossil-observations", ← textField row "observation_id", ← partition row, pin⟩

private def selectedTime (source : Fields) : Option ℚ := do
  let physics ← objectField source "coupled_physics"
  let maps ← objectField source "scale_maps"
  let forcing ← objectField maps "forcing"
  let state ← objectField forcing "held_out_state"
  let stageIndex ← natural? 512 (← field? state "stage_index")
  let microIndex ← natural? 64 (← field? state "micro_state_index")
  let stages ← array? fields? (← field? physics "stages")
  let stage ← stages[stageIndex]?
  let steps ← natural? 64 (← field? stage "micro_steps")
  let start ← rationalField stage "start"
  let finish ← rationalField stage "end"
  guard (0 < steps ∧ microIndex ≤ steps ∧ start < finish)
  return start + (finish - start) * (microIndex : ℚ) / (steps : ℚ)

private def proxyLink (source : Fields) (materials : Materials) (limits : Limits) : Option Link := do
  let proxy ← objectField source "climate_proxy"
  let request ← objectField source "request"
  let horizon ← objectField request "target_horizon"
  let identification ← objectField source "historical_identification"
  let uq ← objectField identification "historical_uq"
  let held ← objectField uq "held_out"
  let (pin, doc) ← original proxy materials limits "scicert-bounded-channel-observation/4"
    ["channel","quantity","support","time_unit","time_datum","age","unit","value","absolute_error"]
  let name ← textField held "observation_id"
  literal? name (← field? doc "channel")
  literal? (← textField held "proxy_type") (← field? doc "quantity")
  literal? (← textField horizon "source_digest") (← field? doc "time_datum")
  literal? "s" (← field? proxy "time_unit")
  literal? "s" (← field? doc "time_unit")
  fieldAgreement proxy doc "support"
  let readingUnit ← MeasureSource.unit? 4096 (← field? proxy "reading_unit")
  let originalUnit ← MeasureSource.unit? 4096 (← field? doc "unit")
  let modelUnit ← MeasureSource.unit? 4096 (← field? proxy "model_unit")
  guard (readingUnit = originalUnit ∧ readingUnit.type = modelUnit.type)
  let center ← rationalField doc "value"
  let radius ← rationalField doc "absolute_error"
  let modelCenter ← rationalField held "observed_value"
  let modelRadius ← rationalField held "observation_error"
  guard (0 ≤ radius ∧
    center * readingUnit.scale + readingUnit.offset = modelCenter * modelUnit.scale + modelUnit.offset ∧
    radius * readingUnit.scale = modelRadius * modelUnit.scale)
  let age ← array? (rational? 4096) (← field? doc "age")
  let [lower, upper] := age | none
  let start ← rationalField horizon "start"
  let finish ← rationalField horizon "end"
  guard (start ≤ lower ∧ lower ≤ upper ∧ upper ≤ finish)
  match field? proxy "age_window" with
  | some window =>
    let _ ← forcingMethod (← field? request "forcing_propagation")
    guard ((← array? (rational? 4096) window) = age)
  | none =>
    let anchor ← selectedTime source
    guard (lower = anchor ∧ upper = anchor)
  return ⟨"climate-proxy", name, "withheld", pin⟩

def reconstruct (value : Value) (materials : Materials) (limits : Limits) : Option (List Link) := do
  let source ← fields? value
  literal? "scicert-scientific-chain/0.1" (← field? source "format")
  guard (List.Nodup (materials.map Prod.fst))
  let chronology ← objectField source "chronology_observations"
  let fossil ← objectField source "fossil_observations"
  let dates ← array? (dateLink chronology materials limits) (← field? chronology "dated_controls")
  let fossils ← array? (fossilLink materials limits) (← field? fossil "observations")
  let climate ← proxyLink source materials limits
  let links := dates ++ fossils ++ [climate]
  guard (List.Perm (materials.map Prod.fst) ((links.map Link.pin).eraseDups))
  return links

def replay (source : List UInt8) (materials : Materials) (limits : Limits) : Option (List Link) :=
  decodeBytes (fun value => reconstruct value materials limits) source limits

theorem source_decoded {source materials limits links} (checked : replay source materials limits = some links) :
    ∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
      reconstruct value materials limits = some links := by
  change decodeBytes (fun value => reconstruct value materials limits) source limits = some links at checked
  exact decodeBytes_sound checked

theorem mapM_contains {α β : Type} {f : α → Option β} {inputs : List α} {outputs : List β}
    (run : inputs.mapM f = some outputs) {x : α} (member : x ∈ inputs) :
    ∃ y ∈ outputs, f x = some y := by
  induction inputs generalizing outputs with
  | nil => simp at member
  | cons head tail ih =>
    rw [List.mapM_cons] at run
    obtain ⟨value, computed, rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨values, mapped, eq⟩ := Option.bind_eq_some_iff.mp rest
    have identified : value :: values = outputs := Option.some.inj eq
    subst outputs
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨value, by simp, computed⟩
    · obtain ⟨y, present, result⟩ := ih mapped later
      exact ⟨y, List.mem_cons_of_mem _ present, result⟩

abbrev Band := ℚ × ℚ

def inBand (band : Band) (x : ℚ) : Prop := band.1 ≤ x ∧ x ≤ band.2

def realBand (band : Band) : Set ℝ := Set.Icc (band.1 : ℝ) (band.2 : ℝ)

def allowedShift (model observed : Band) : Band :=
  (observed.1 - model.2, observed.2 - model.1)

theorem allowedShift_iff (model observed : Band) (shift : ℚ) :
    inBand (allowedShift model observed) shift ↔
      model.1 + shift ≤ observed.2 ∧ observed.1 ≤ model.2 + shift := by
  unfold inBand allowedShift
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

def commonBand (prior : Band) : List Band → Band
  | [] => prior
  | band :: rest =>
    let other := commonBand prior rest
    (max other.1 band.1, min other.2 band.2)

theorem commonBand_iff (prior : Band) (bands : List Band) (shift : ℚ) :
    inBand (commonBand prior bands) shift ↔ inBand prior shift ∧ ∀ b ∈ bands, inBand b shift := by
  induction bands with
  | nil => simp [commonBand]
  | cons band rest ih =>
    have step : inBand (commonBand prior (band :: rest)) shift ↔
        inBand (commonBand prior rest) shift ∧ inBand band shift := by
      simp only [commonBand, inBand, max_le_iff, le_min_iff]
      exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨a,c⟩,⟨b,d⟩⟩,
        fun ⟨⟨a,c⟩,⟨b,d⟩⟩ => ⟨⟨a,b⟩,⟨c,d⟩⟩⟩
    rw [step, ih]
    simp only [List.forall_mem_cons]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,c,b⟩, fun ⟨a,c,b⟩ => ⟨⟨a,b⟩,c⟩⟩

theorem commonBand_real_contains (prior : Band) (bands : List Band) {value : ℝ}
    (inside : value ∈ realBand prior) (all : ∀ band ∈ bands, value ∈ realBand band) :
    value ∈ realBand (commonBand prior bands) := by
  induction bands with
  | nil => exact inside
  | cons first rest ih =>
    have head := all first List.mem_cons_self
    have tail := ih (fun band member => all band (List.mem_cons_of_mem _ member))
    change ((max (commonBand prior rest).1 first.1 : ℚ) : ℝ) ≤ value ∧
      value ≤ ((min (commonBand prior rest).2 first.2 : ℚ) : ℝ)
    simp only [Rat.cast_max, Rat.cast_min]
    exact ⟨max_le tail.1 head.1, le_min tail.2 head.2⟩

theorem commonBand_feasible_iff (prior : Band) (bands : List Band) :
    (commonBand prior bands).1 ≤ (commonBand prior bands).2 ↔
      ∃ shift, inBand prior shift ∧ ∀ b ∈ bands, inBand b shift := by
  constructor
  · intro nonempty
    refine ⟨(commonBand prior bands).1, (commonBand_iff prior bands _).mp ?_⟩
    exact ⟨le_rfl, nonempty⟩
  · rintro ⟨shift, valid⟩
    obtain ⟨lower, upper⟩ := (commonBand_iff prior bands shift).mpr valid
    exact lower.trans upper

structure CalibrationReport where
  prior : Band
  calibrationOnly : Option Band
  allControls : Option Band
  deriving DecidableEq

private def nonemptyBand (band : Band) : Option Band :=
  if band.1 ≤ band.2 then some band else none

private structure AgeAxis where
  scale : ℚ
  direction : ℚ
  epoch : ℚ

private def ageAxis (chronology : Fields) : Option AgeAxis := do
  let axis ← objectField chronology "time_axis"
  literal? "years-CE/v1" (← field? axis "canonical_meaning")
  let scale ← match ← textField axis "unit" with
    | "year" => some (1 : ℚ)
    | "kiloyear" => some 1000
    | _ => none
  let direction ← match ← textField axis "direction" with
    | "forward" => some (1 : ℚ)
    | "reverse" => some (-1)
    | _ => none
  return ⟨scale, direction, ← rationalField axis "epoch_offset"⟩

private def toCanonical (axis : AgeAxis) (time : ℚ) : ℚ :=
  axis.scale * axis.direction * time + axis.epoch

private def bandField (row : Fields) (key : String) : Option Band := do
  let range ← objectField row key
  let lower ← rationalField range "lower"
  let upper ← rationalField range "upper"
  guard (lower ≤ upper)
  return (lower, upper)

private structure Segment where
  depths : Band
  times : Band
  error : ℚ

private def segmentAt (axis : AgeAxis) (group : String) (row : Fields) : Option Segment := do
  literal? group (← field? row "calibration_group")
  let lo ← rationalField row "depth_lower"
  let hi ← rationalField row "depth_upper"
  let start := toCanonical axis (← rationalField row "time_at_lower")
  let finish := toCanonical axis (← rationalField row "time_at_upper")
  let error := axis.scale * (← rationalField row "interpolation_error")
  guard (lo < hi ∧ finish < start ∧ 0 ≤ error)
  return ⟨(lo, hi), (start, finish), error⟩

private def localBand (segments : List Segment) (depth : ℚ) : Option Band := do
  let covering := segments.filter (fun segment => decide (segment.depths.1 ≤ depth ∧ depth ≤ segment.depths.2))
  let predictions := covering.map fun segment =>
    let fraction := (depth - segment.depths.1) / (segment.depths.2 - segment.depths.1)
    (segment.times.1 + fraction * (segment.times.2 - segment.times.1), segment.error)
  let (center, firstError) :: rest := predictions | none
  guard (rest.all (fun prediction => prediction.1 == center))
  let error := rest.foldl (fun bound prediction => max bound prediction.2) firstError
  return (center - error, center + error)

private structure DatedControl where
  name : String
  role : String
  dependence : String
  depth : ℚ
  observed : Band

private def datedControl (axis : AgeAxis) (group : String) (row : Fields) : Option DatedControl := do
  literal? group (← field? row "calibration_group")
  let (lower, upper) ← bandField row "age_interval"
  let first := toCanonical axis lower
  let last := toCanonical axis upper
  return ⟨← textField row "control_id", ← partition row, ← textField row "dependence",
    ← rationalField row "depth", (min first last, max first last)⟩

private def commonCalibration (chronology : Fields) (axis : AgeAxis) (group : String)
    (error : ℚ) (controls : List DatedControl) (selected : DatedControl) :
    Option (CalibrationReport × Option Band) := do
  let segments ← array? (fun entry => (fields? entry).bind (segmentAt axis group))
    (← field? chronology "segments")
  let shifts ← controls.mapM fun control => do
    let model ← localBand segments control.depth
    return (control.role, allowedShift model control.observed)
  let fitted := shifts.filter (fun row => row.1 == "calibration")
  guard (0 < fitted.length ∧ fitted.length < controls.length)
  let prior := (-error, error)
  let calibrationOnly := nonemptyBand (commonBand prior (fitted.map Prod.snd))
  let allControls := nonemptyBand (commonBand prior (shifts.map Prod.snd))
  let model ← localBand segments selected.depth
  let predicted := calibrationOnly.map fun offset => (model.1 + offset.1, model.2 + offset.2)
  return (⟨prior, calibrationOnly, allControls⟩, predicted)

private def declaredDate (value : Value) : Option (String × String) := do
  let row ← object? ["date_id", "shared_group"] value
  return (← textField row "date_id", ← textField row "shared_group")

private def modeAge (dates : List String) (dateId : String) (value : Value) : Option (String × ℚ × ℚ) := do
  let mode ← object? ["mode_id", "prior_weight", "likelihood_weight", "ages", "state"] value
  let name ← textField mode "mode_id"
  let prior ← rationalField mode "prior_weight"
  let likelihood ← rationalField mode "likelihood_weight"
  guard (0 < prior ∧ 0 < likelihood)
  let ages ← object? dates (← field? mode "ages")
  return (name, prior * likelihood, ← rationalField ages dateId)

-- The selected date comes from each complete joint mode. The enclosure
-- concerns its weighted mean and the submitted integration error.
private def inferenceMeanBand (source : Fields) (dateId : String) : Option Band := do
  let identification ← objectField source "historical_identification"
  let historical ← objectField identification "historical_uq"
  let inference ← objectField historical "chronology"
  literal? "scicert-chronology-inference/0.1" (← field? inference "format")
  let model ← objectField inference "model"
  literal? "joint-within-mode/v1" (← field? model "date_sampling")
  let dates ← array? declaredDate (← field? inference "dates")
  let (_, group) :: _ := dates | none
  let names := dates.map Prod.fst
  guard (names.Nodup ∧ names.length ≥ 2 ∧ dateId ∈ names)
  guard (dates.all (fun date => date.2 == group))
  let modes ← array? (modeAge names dateId) (← field? inference "modes")
  guard ((modes.map Prod.fst).Nodup ∧ modes.length ≥ 2)
  let normalizer := (modes.map (fun row => row.2.1)).sum
  let numerator := (modes.map (fun row => row.2.1 * row.2.2)).sum
  guard (0 < normalizer)
  let mean := numerator / normalizer
  let error ← rationalField (← objectField inference "integration_error") "age"
  guard (0 ≤ error)
  let enclosure := (mean - error, mean + error)
  let claim ← objectField inference "claim"
  let claimedNormalizer ← rationalField claim "normalizer"
  let claimedMean ← rationalField (← objectField claim "age_means") dateId
  let claimedBand ← bandField (← objectField claim "age_enclosures") dateId
  guard (claimedNormalizer = normalizer ∧ claimedMean = mean ∧ claimedBand = enclosure)
  return enclosure

def mapBand (scale offset : ℚ) (band : Band) : Band :=
  (scale * band.1 + offset, scale * band.2 + offset)

theorem mapBand_contains_iff (scale offset : ℚ) (h : 0 < scale) (band : Band) (age : ℚ) :
    inBand (mapBand scale offset band) (scale * age + offset) ↔ inBand band age := by
  unfold mapBand inBand
  simp only [add_le_add_iff_right, mul_le_mul_iff_right₀ h]

structure MappedCalibrationReport where
  support : CalibrationReport
  mappedPrediction : Option Band
  ageMeanSupported : Bool
  deriving DecidableEq

structure ChronologyReport where
  datedControlId : String
  inferenceDateId : String
  mappedObserved : Band
  ageMeanEnclosure : Band
  calibration : Option MappedCalibrationReport
  deriving DecidableEq

private def reconstructChronology (source : Fields) : Option ChronologyReport := do
  let chronology ← objectField source "chronology_observations"
  literal? "scicert-chronology-observations/0.1" (← field? chronology "format")
  let axis ← ageAxis chronology
  let calibration ← objectField chronology "calibration"
  let group ← textField calibration "group"
  let controls ← array? (fun entry => (fields? entry).bind (datedControl axis group))
    (← field? chronology "dated_controls")
  guard ((controls.map DatedControl.name).Nodup)
  let remap ← objectField (← objectField source "scale_maps") "chronology"
  let controlId ← textField remap "dated_control_id"
  let dateId ← textField remap "inference_date_id"
  let control ← controls.find? (fun row => row.name == controlId)
  guard (control.role = "withheld" ∧ control.dependence = "independent-of-candidate/v1")
  let scale ← rationalField remap "scale"
  let offset ← rationalField remap "offset"
  guard (0 < scale)
  let observed := mapBand scale offset control.observed
  let age ← inferenceMeanBand source dateId
  guard (observed.1 ≤ age.1 ∧ age.2 ≤ observed.2)
  let mappedCalibration : Option MappedCalibrationReport ← match field? calibration "offset_model" with
    | none => some none
    | some profile => do
      literal? "common-additive/v1" profile
      let error := axis.scale * (← rationalField calibration "shared_error")
      guard (0 ≤ error)
      let (support, prediction) ← commonCalibration chronology axis group error controls control
      let mapped := prediction.map (mapBand scale offset)
      let contains := match mapped with
        | some band => decide (band.1 ≤ age.1 ∧ age.2 ≤ band.2)
        | none => false
      pure (some ⟨support, mapped, contains⟩)
  return ⟨controlId, dateId, observed, age, mappedCalibration⟩

def reconstructLinkedChronology (value : Value) (materials : Materials) (limits : Limits) :
    Option (List Link × ChronologyReport) := do
  let links ← reconstruct value materials limits
  let chronology ← reconstructChronology (← fields? value)
  return (links, chronology)

def replayLinkedChronology (source : List UInt8) (materials : Materials) (limits : Limits) :
    Option (List Link × ChronologyReport) :=
  decodeBytes (fun value => reconstructLinkedChronology value materials limits) source limits

theorem linked_chronology_source_decoded {source materials limits links chronology}
    (checked : replayLinkedChronology source materials limits = some (links, chronology)) :
    ∃ value, Grammar.ByteDocument source value ∧ Grammar.Admissible limits source value ∧
      reconstructLinkedChronology value materials limits = some (links, chronology) :=
  decodeBytes_sound checked

#print axioms source_decoded
#print axioms allowedShift_iff
#print axioms commonBand_iff
#print axioms commonBand_feasible_iff
#print axioms mapBand_contains_iff
#print axioms linked_chronology_source_decoded
end SciCert.Statistics.ScientificChainObservations
