import SciCert.Wire.Fields
import SciCert.Scientific.MeasureSource
import SciCert.Statistics.AffineFeasibility

/-! Reconstruction of finite-world affine measurement constraints from the original
JSON documents. Attachment identities are supplied by the host's content store. -/
namespace SciCert.Statistics.AffineMeasurementOriginals

open SciCert.Wire SciCert.Wire.Fields
open SciCert.Scientific
open AffineFeasibility (Row)

abbrev Fields := List (String × Value)
abbrev Projection := List Row × List (ℚ × List Row)

def named (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 160 && s.toList.head? != some ' ' && s.toList.getLast? != some ' '

def label? : Value → Option String
  | .string s => if named s then some s else none
  | _ => none

def inventory (v : Value) (names : List String) (lo : Nat) : Option Fields := do
  guard (lo ≤ names.length ∧ names.length ≤ 64 ∧ names.Pairwise (· < ·))
  guard (names.all named)
  object? names v

private def interval (v : Value) : Option (ℚ × ℚ) := do
  let .array [a,b] := v | none
  let l ← rational? 256 a
  let u ← rational? 256 b
  guard (l ≤ u)
  return (l,u)

private def coefficients (axes : List String) (v : Value) : Option (List ℚ) := do
  let .object f := v | none
  guard (f.all fun p => axes.contains p.1)
  axes.mapM fun a => match f.lookup a with
    | none => some 0
    | some q => rational? 256 q

def priorRows (axes constraints : List String) (bounds prior : Fields) : Option (List Row) := do
  let pairs ← axes.mapM fun a => do
    let (lo, hi) ← interval (← field? bounds a)
    let e : List ℚ := axes.map fun j => if j = a then 1 else 0
    return [Row.mk e hi, Row.mk (e.map Neg.neg) (-lo)]
  let extra ← constraints.mapM fun name => do
    let f ← object? ["coefficients","upper"] (← field? prior name)
    return Row.mk (← coefficients axes (← field? f "coefficients")) (← rational? 256 (← field? f "upper"))
  return pairs.flatten ++ extra

def checkContext (v : Value) : Option Unit := do
  let .object f := v | none
  guard (!f.isEmpty && f.length ≤ 32)
  for (key, val) in f do
    guard (named key)
    match val with
    | .string s => guard (named s)
    | value =>
      let values ← object? ["value","absolute_error","unit"] value
      let _ ← MeasureSource.unit? 256 (← field? values "unit")
      let _ ← rational? 256 (← field? values "value")
      guard (0 ≤ (← rational? 256 (← field? values "absolute_error")))

private structure Channel where
  name : String
  source : String
  chart : Measures.Unit
  lower : ℚ
  upper : ℚ

private def channel (measurements : List (String × Value)) (channels : Fields) (name : String) :
    Option Channel := do
  let f ← object? ["quantity","support","unit","source"] (← field? channels name)
  let quantity ← label? (← field? f "quantity")
  let support ← label? (← field? f "support")
  let chart ← MeasureSource.unit? 256 (← field? f "unit")
  let .string pin ← field? f "source" | none
  guard (Measures.digestSyntax pin)
  let v ← measurements.lookup pin
  let .object fields := v | none
  let .string fmt ← field? fields "format" | none
  let keys := ["format","channel","quantity","support","unit","value","absolute_error"]
  let obs ← if fmt = "scicert-bounded-channel-observation/2" then do
    let obs ← object? ("context" :: keys) v
    checkContext (← field? obs "context")
    pure obs
  else do
    guard (fmt = "scicert-bounded-channel-observation/1")
    object? keys v
  literal? name (← field? obs "channel")
  literal? quantity (← field? obs "quantity")
  literal? support (← field? obs "support")
  let unit ← MeasureSource.unit? 256 (← field? obs "unit")
  guard (chart.type = unit.type)
  let center ← rational? 256 (← field? obs "value")
  let error ← rational? 256 (← field? obs "absolute_error")
  guard (0 ≤ error)
  return ⟨name, pin, chart, (center-error)*unit.scale+unit.offset, (center+error)*unit.scale+unit.offset⟩

private def world (axes : List String) (target : Measures.Unit) (prior : List Row)
    (channels : List Channel) (v : Value) : Option (ℚ × List Row) := do
  let f ← object? ["target_value","predictions"] v
  let t ← rational? 256 (← field? f "target_value")
  let predictions ← object? (channels.map Channel.name) (← field? f "predictions")
  let rows ← channels.mapM fun c => do
    let p ← object? ["interval","sensitivities"] (← field? predictions c.name)
    let (lo,hi) ← interval (← field? p "interval")
    let ks ← coefficients axes (← field? p "sensitivities")
    let a := ks.map (· * c.chart.scale)
    return [Row.mk a (c.upper - (c.chart.scale*lo+c.chart.offset)),
            Row.mk (a.map Neg.neg) (c.chart.scale*hi+c.chart.offset - c.lower)]
  return (t*target.scale+target.offset, prior ++ rows.flatten)

def reconstructValues (model : Value) (measurements : List (String × Value)) (request : Value)
    (modelDigest target : String) (axes constraintNames channelNames worldNames : List String) :
    Option Projection := do
  let r ← object? ["format","model_digest","target_id"] request
  literal? "scicert-joint-identification-request/1" (← field? r "format")
  guard (Measures.digestSyntax modelDigest && named target)
  literal? modelDigest (← field? r "model_digest")
  literal? target (← field? r "target_id")
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
                   "nuisance_constraints","channels","worlds"] model
  literal? "scicert-finite-world-measurement-model/2" (← field? m "format")
  let _ ← label? (← field? m "model_id")
  literal? target (← field? m "target_id")
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let _ ← label? (← field? coord "canonical_meaning")
  let _ ← label? (← field? coord "display_unit")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  let bounds ← inventory (← field? m "nuisance_bounds") axes 1
  let constraints ← inventory (← field? m "nuisance_constraints") constraintNames 0
  let prior ← priorRows axes constraintNames bounds constraints
  let roster ← inventory (← field? m "channels") channelNames 1
  let observations ← channelNames.mapM (channel measurements roster)
  let pins := observations.map Channel.source
  guard (pins.Nodup ∧ (measurements.map Prod.fst).Perm pins)
  let worlds ← inventory (← field? m "worlds") worldNames 2
  let results ← worldNames.mapM fun name => do
    world axes chart prior observations (← field? worlds name)
  return (prior, results)

def read (raw : List UInt8) : Option Value := decodeBytes some raw {}

def readFiles : List (String × List UInt8) → Option (List (String × Value))
  | [] => some []
  | (pin,raw) :: rest => do return (pin, ← read raw) :: (← readFiles rest)

def reconstruct (model : List UInt8) (measurements : List (String × List UInt8)) (request : List UInt8)
    (modelDigest target : String) (axes constraintNames channelNames worldNames : List String) :
    Option Projection := do
  reconstructValues (← read model) (← readFiles measurements) (← read request)
    modelDigest target axes constraintNames channelNames worldNames

def Document (raw : List UInt8) (v : Value) :=
  Grammar.ByteDocument raw v ∧ Grammar.Admissible {} raw v

private theorem read_sound {raw v} (h : read raw = some v) : Document raw v := by
  obtain ⟨parsed, doc, adm, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc,adm⟩

theorem readFiles_sound {files parsed} (h : readFiles files = some parsed) :
    List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
      files parsed := by
  induction files generalizing parsed with
  | nil => simp [readFiles] at h; subst parsed; exact .nil
  | cons f rest ih =>
    rcases f with ⟨pin,raw⟩
    cases hp : read raw with
    | none => simp [readFiles, hp] at h
    | some v =>
      cases hr : readFiles rest with
      | none => simp [readFiles, hp, hr] at h
      | some vs =>
        simp [readFiles, hp, hr] at h
        subst parsed
        exact .cons ⟨rfl,read_sound hp⟩ (ih hr)

theorem reconstruct_sound {model measurements request pin target axes constraints channels worlds result}
    (h : reconstruct model measurements request pin target axes constraints channels worlds = some result) :
    ∃ m os r, Document model m ∧ Document request r ∧
      List.Forall₂ (fun (f : String × List UInt8) (v : String × Value) => f.1 = v.1 ∧ Document f.2 v.2)
        measurements os ∧
      reconstructValues m os r pin target axes constraints channels worlds = some result := by
  cases hm : read model <;> simp [reconstruct,hm] at h
  rename_i m
  cases hf : readFiles measurements <;> simp [hf] at h
  rename_i os
  cases hr : read request <;> simp [hr] at h
  rename_i r
  exact ⟨m,os,r,read_sound hm,read_sound hr,readFiles_sound hf,h⟩

/-- The exact two inequalities emitted for each channel characterize intersection
of its predicted and measured intervals, including exact endpoint contact. -/
theorem interval_overlap_iff (lo hi measuredLo measuredHi shift : ℝ)
    (hp : lo ≤ hi) (hm : measuredLo ≤ measuredHi) :
    (shift ≤ measuredHi - lo ∧ -shift ≤ hi - measuredLo) ↔
    ∃ y, lo + shift ≤ y ∧ y ≤ hi + shift ∧ measuredLo ≤ y ∧ y ≤ measuredHi := by
  constructor
  · intro ⟨upper, lower⟩
    refine ⟨max (lo + shift) measuredLo, le_max_left _ _, max_le ?_ ?_,
      le_max_right _ _, max_le ?_ hm⟩ <;> linarith
  · rintro ⟨y, l, h, m, n⟩
    constructor <;> linarith

#print axioms interval_overlap_iff
#print axioms reconstruct_sound
end SciCert.Statistics.AffineMeasurementOriginals
