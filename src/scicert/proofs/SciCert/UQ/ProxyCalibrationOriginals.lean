import SciCert.UQ.ProxyCalibrationComposition
import SciCert.Statistics.AffineProjection
import SciCert.Statistics.AffineMeasurementOriginals

/-! Recover one instrument's calibration inverse from the field values of
the original adopted set request, model wrapper, physical model, sensor
calibration and dated measurement. A separate check binds each instrument's
input chart to the original dynamics for a named world. Attachment digests
are supplied by the host. -/

namespace SciCert.UQ.ProxyCalibrationOriginals
open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open SciCert.Statistics
open SciCert.Statistics.AffineMeasurementOriginals (Fields label? named)
open ProxyCalibration (Band Segment)

private def rq := rational? 256

private def pair? (v : Value) : Option Band := do
  let .array [a, b] := v | none
  return (← rq a, ← rq b)

def band? (v : Value) : Option Band := do
  let p ← pair? v
  guard (p.1 ≤ p.2)
  return p

private def roster? (v : Value) (minimum : Nat) : Option Fields := do
  let .object fs := v | none
  let names := fs.map Prod.fst
  guard (minimum ≤ fs.length ∧ fs.length ≤ 64 ∧ names.Nodup ∧ names.all named)
  return fs

private def affineRange (bounds : List (String × Band)) (v : Value) : Option Band := do
  let form ← object? ["constant", "coefficients"] v
  let offset ← rq (← field? form "constant")
  let terms ← roster? (← field? form "coefficients") 0
  let axes := bounds.map Prod.fst
  guard (terms.all fun t => axes.contains t.1)
  let extrema ← bounds.mapM fun (k, l, u) => do
    let a ← match terms.lookup k with
      | none => pure 0
      | some val => rq val
    return (min (a*l) (a*u), max (a*l) (a*u))
  return (offset + (extrema.map Prod.fst).sum, offset + (extrema.map Prod.snd).sum)

def segmentsOf (knots : List Band) : List Segment :=
  knots.zipWith (fun a b => ⟨a.1, b.1, a.2, b.2⟩) knots.tail

/-- Original stage tables in canonical coordinates, with their shared intermediate chart. -/
structure Stages (knots : List Band) where
  intermediateUnit : Measures.Unit
  first : List Band
  second : List Band
  checked : ProxyCalibrationComposition.checked (segmentsOf first) (segmentsOf second)
    (segmentsOf knots) = true

theorem Stages.graph_iff {knots : List Band} (p : Stages knots) (x y : ℝ) :
    ProxyCalibrationComposition.graph (segmentsOf knots) x y ↔ ∃ z : ℝ,
      ProxyCalibrationComposition.graph (segmentsOf p.first) x z ∧
      ProxyCalibrationComposition.graph (segmentsOf p.second) z y :=
  ProxyCalibrationComposition.checked_graph_iff p.checked x y

/-- Each original stage consumes the preceding output in its registered chart.
The stored knot pairs are expressed in canonical input and output coordinates. -/
structure ChainStage where
  inputUnit : Measures.Unit
  outputUnit : Measures.Unit
  knots : List Band
  deriving DecidableEq

/-- Every stage consumes the same real signal produced by its predecessor. -/
def chainGraph : List ChainStage → ℝ → ℝ → Prop
  | [], x, y => x = y
  | s :: tail, x, y => ∃ z : ℝ, ProxyCalibrationComposition.graph (segmentsOf s.knots) x z ∧
      chainGraph tail z y

private theorem chainGraph_append (ss : List ChainStage) (s : ChainStage) (x y : ℝ) :
    chainGraph (ss ++ [s]) x y ↔
      ∃ z : ℝ, chainGraph ss x z ∧ ProxyCalibrationComposition.graph (segmentsOf s.knots) z y := by
  induction ss generalizing x with
  | nil => simp [chainGraph]
  | cons a tail ih =>
    constructor
    · rintro ⟨u,atA,later⟩
      obtain ⟨z,atTail,atS⟩ := (ih u).mp later
      exact ⟨z,⟨u,atA,atTail⟩,atS⟩
    · rintro ⟨z,⟨u,atA,atTail⟩,atS⟩
      exact ⟨u,atA,(ih u).mpr ⟨z,atTail,atS⟩⟩

/-- A certificate is constructed at every prefix, keeping the closed support
of the first input table throughout the entire serial calibration. -/
inductive Compilation (first : ChainStage) : List ChainStage → List Band → Prop where
  | start (valid : ProxyCalibrationComposition.ordered (segmentsOf first.knots) = true) :
      Compilation first [] first.knots
  | step {tail accumulated} (before : Compilation first tail accumulated) (s : ChainStage) (flat : List Band)
      (pass : ProxyCalibrationComposition.checked (segmentsOf accumulated) (segmentsOf s.knots) (segmentsOf flat) = true) :
      Compilation first (tail ++ [s]) flat

private theorem Compilation.graph {first tail flat} (c : Compilation first tail flat) : ∀ x y : ℝ,
    ProxyCalibrationComposition.graph (segmentsOf flat) x y ↔ chainGraph (first :: tail) x y := by
  induction c with
  | start _ => intro x y; simp [chainGraph]
  | @step tail accumulated before s flat pass ih =>
    intro x y
    change _ ↔ chainGraph ((first :: tail) ++ [s]) x y
    rw [ProxyCalibrationComposition.checked_graph_iff pass,chainGraph_append]
    simp only [ih]

private theorem Compilation.chart {first tail flat} (c : Compilation first tail flat) :
    ProxyCalibrationComposition.ordered (segmentsOf flat) = true ∧
      ProxyCalibrationComposition.support? (segmentsOf flat) = ProxyCalibrationComposition.support? (segmentsOf first.knots) := by
  induction c with
  | start h => exact ⟨h,rfl⟩
  | step _ _ _ pass ih =>
    have h := ProxyCalibrationComposition.checked_chart pass
    exact ⟨h.1,h.2.trans ih.2⟩

structure Chain (knots : List Band) where
  first : ChainStage
  rest : List ChainStage
  compiled : Compilation first rest knots

def Chain.stages {knots} (c : Chain knots) : List ChainStage := c.first :: c.rest

theorem Chain.graph_iff {knots} (c : Chain knots) (x y : ℝ) :
    ProxyCalibrationComposition.graph (segmentsOf knots) x y ↔ chainGraph c.stages x y := c.compiled.graph x y

/-- No originally admitted input is lost to a gap or extrapolation at any
prefix. For each such input the original stages yield one terminal signal. -/
theorem Chain.total {knots} (c : Chain knots) {domain : Band}
    (registered : ProxyCalibrationComposition.support? (segmentsOf c.first.knots) = some domain)
    {x : ℝ} (input : ProxyCalibration.inside domain x) : ∃! y : ℝ, chainGraph c.stages x y := by
  obtain ⟨ordered,same⟩ := c.compiled.chart
  obtain ⟨y,hy,unique⟩ := ProxyCalibrationComposition.ordered_total ordered (same.trans registered) input
  exact ⟨y,(c.graph_iff x y).mp hy,fun z hz => unique z ((c.graph_iff x z).mpr hz)⟩

private def sourceGraph (knots : List Band) (stages : Option (Stages knots)) (chain : Option (Chain knots))
    (x y : ℝ) : Prop :=
  match chain, stages with
  | some c, _ => chainGraph c.stages x y
  | none, none => ProxyCalibrationComposition.graph (segmentsOf knots) x y
  | none, some p => ∃ z : ℝ, ProxyCalibrationComposition.graph (segmentsOf p.first) x z ∧
      ProxyCalibrationComposition.graph (segmentsOf p.second) z y

private theorem graph_iff_source (knots : List Band) (stages : Option (Stages knots)) (chain : Option (Chain knots))
    (x y : ℝ) : ProxyCalibrationComposition.graph (segmentsOf knots) x y ↔ sourceGraph knots stages chain x y := by
  cases chain with
  | some c => exact c.graph_iff x y
  | none =>
    cases stages with
    | none => exact Iff.rfl
    | some p => exact p.graph_iff x y

structure Transfer where
  knots : List Band
  inputType : Measures.Ty
  discrepancy : ℚ
  validSegments : ∀ s ∈ segmentsOf knots, s.x0 < s.x1
  nonnegative : 0 ≤ discrepancy
  stages : Option (Stages knots) := none
  chain : Option (Chain knots) := none

def Transfer.originalGraph (t : Transfer) (x y : ℝ) : Prop := sourceGraph t.knots t.stages t.chain x y

theorem Transfer.graph_iff_original (t : Transfer) (x y : ℝ) :
    ProxyCalibrationComposition.graph (segmentsOf t.knots) x y ↔ t.originalGraph x y :=
  graph_iff_source t.knots t.stages t.chain x y

def Transfer.chainStages (t : Transfer) : Option (List ChainStage) := t.chain.map Chain.stages

private theorem map_chain_graph {knots : List Band} (chain : Option (Chain knots)) (ss : List ChainStage)
    (registration : chain.map Chain.stages = some ss) (x y : ℝ) :
    ProxyCalibrationComposition.graph (segmentsOf knots) x y ↔ chainGraph ss x y := by
  cases chain with
  | none => simp at registration
  | some c =>
    have equal : c.stages = ss := Option.some.inj registration
    exact equal ▸ c.graph_iff x y

theorem Transfer.chain_graph_iff (t : Transfer) (ss : List ChainStage) (registration : t.chainStages = some ss)
    (x y : ℝ) : ProxyCalibrationComposition.graph (segmentsOf t.knots) x y ↔ chainGraph ss x y :=
  map_chain_graph t.chain ss registration x y

private def chartKnots? (fields : Fields) (key : String) (u v : Measures.Unit) :
    Option (List Band) := do
  let .array rows ← field? fields key | none
  guard (2 ≤ rows.length ∧ rows.length ≤ 256)
  let raw ← rows.mapM pair?
  return raw.map (fun (x, y) => (x * u.scale + u.offset, y * v.scale + v.offset))

private def outputAt? (segments : List Segment) (x : ℚ) : Option ℚ := do
  let s ← segments.find? (fun s => decide (s.x0 ≤ x ∧ x ≤ s.x1))
  return s.y0 + s.slope * (x - s.x0)

/-- Each first-stage segment contributes its right endpoint and every strictly
crossed second-stage knot. Reversing the crossings on a decreasing segment keeps
the emitted physical-input coordinates in ascending order. -/
private def compose? (first second : List Band) : Option (List Band) := do
  let start ← first.head?
  let left ← second.head?
  let reverse := second.reverse
  let right ← reverse.head?
  guard (first.all fun k => decide (left.1 ≤ k.2 ∧ k.2 ≤ right.1))
  let output := segmentsOf second
  let startValue ← outputAt? output start.2
  let mut result : Array Band := #[(start.1, startValue)]
  for s in segmentsOf first do
    if s.y0 ≠ s.y1 then
      let knots := if s.y0 < s.y1 then second else reverse
      for k in knots do
        if min s.y0 s.y1 < k.1 ∧ k.1 < max s.y0 s.y1 then
          guard (result.size < 256)
          result := result.push (s.inverseAt k.1, k.2)
    guard (result.size < 256)
    let rightValue ← outputAt? output s.y1
    result := result.push (s.x1, rightValue)
  return result.toList

private def transfer? (knots : List Band) (inputType : Measures.Ty) (discrepancy : ℚ)
    (stages : Option (Stages knots)) (chain : Option (Chain knots) := none) : Option Transfer :=
  if h : (∀ s ∈ segmentsOf knots, s.x0 < s.x1) ∧ 0 ≤ discrepancy then
    some ⟨knots, inputType, discrepancy, h.1, h.2, stages, chain⟩
  else none

private def readStage (unit : Measures.Unit) (row : Value) : Option ChainStage := do
  let stage ← object? ["output_unit","knots"] row
  let output ← MeasureSource.unit? 256 (← field? stage "output_unit")
  return ⟨unit,output,← chartKnots? stage "knots" unit output⟩

private structure Prefix where
  output : Measures.Unit
  flat : List Band
  chain : Chain flat

private def appendStage (current : Prefix) (row : Value) : Option Prefix := do
  let s ← readStage current.output row
  guard (ProxyCalibrationComposition.ordered (segmentsOf s.knots))
  let flat ← compose? current.flat s.knots
  if ok : ProxyCalibrationComposition.checked (segmentsOf current.flat) (segmentsOf s.knots) (segmentsOf flat) = true then
    return ⟨s.outputUnit,flat,⟨current.chain.first,current.chain.rest ++ [s],.step current.chain.compiled s flat ok⟩⟩
  else none

private def readChain (stages : Value) (input output : Measures.Unit) (discrepancy : ℚ) : Option Transfer := do
  let .array (head :: tail) := stages | none
  guard (tail.length < 32)
  let first ← readStage input head
  if valid : ProxyCalibrationComposition.ordered (segmentsOf first.knots) = true then
    let initial : Prefix := ⟨first.outputUnit,first.knots,⟨first,[],.start valid⟩⟩
    let final ← tail.foldlM appendStage initial
    guard (final.output = output)
    transfer? final.flat input.type discrepancy none (some final.chain)
  else none

/-- Decode a registered transfer in its physical and instrument charts,
including for a future observation whose value has yet to be acquired. -/
def readTransfer (curve : Value) (state quantity support datum : String) (outputType : Measures.Ty) :
    Option Transfer := do
  let .object fields := curve | none
  let .string format ← field? fields "format" | none
  let pair := format == "scicert-two-stage-proxy-calibration/1"
  let chain := format == "scicert-proxy-calibration-chain/1"
  guard (chain || pair || format == "scicert-piecewise-linear-proxy-calibration/1")
  let tables := if chain then ["stages"] else if pair then ["intermediate_unit", "first_knots", "second_knots"] else ["knots"]
  let c ← object? (["format", "input_state", "quantity", "support", "time_datum", "input_unit",
    "output_unit", "output_discrepancy"] ++ tables) curve
  literal? state (← field? c "input_state")
  literal? quantity (← field? c "quantity")
  literal? support (← field? c "support")
  literal? datum (← field? c "time_datum")
  let u ← MeasureSource.unit? 256 (← field? c "input_unit")
  let v ← MeasureSource.unit? 256 (← field? c "output_unit")
  guard (u.type = Measures.Ty.difference u.type.dimension ∧ v.type = outputType)
  let discrepancy := v.scale * (← rq (← field? c "output_discrepancy"))
  if chain then
    readChain (← field? c "stages") u v discrepancy
  else if pair then
    let mid ← MeasureSource.unit? 256 (← field? c "intermediate_unit")
    let first ← chartKnots? c "first_knots" u mid
    let second ← chartKnots? c "second_knots" mid v
    guard ((∀ s ∈ segmentsOf first, s.x0 < s.x1) ∧ (∀ s ∈ segmentsOf second, s.x0 < s.x1))
    let flat ← compose? first second
    if h : ProxyCalibrationComposition.checked (segmentsOf first) (segmentsOf second) (segmentsOf flat) = true then
      transfer? flat u.type discrepancy (some ⟨mid, first, second, h⟩)
    else none
  else
    transfer? (← chartKnots? c "knots" u v) u.type discrepancy none

inductive ObservationValue where
  | point (center : ℚ)
  | interval (reported : Band)
  deriving DecidableEq

structure DatedObservation where
  fields : Fields
  unit : Measures.Unit
  observed : ObservationValue
  width : ℚ

def intervalObservationFormat := "scicert-interval-channel-observation/1"

/-- Decode the reported quantity and instrument error in the original chart.
An interval-only report has no measured center. -/
def readDatedObservation (reading : Value) : Option DatedObservation := do
  let .object raw := reading | none
  let .string fmt ← field? raw "format" | none
  let isBin := fmt == intervalObservationFormat
  guard (isBin || fmt == "scicert-bounded-channel-observation/4")
  let payload := if isBin then "reported_interval" else "value"
  let obs ← object? ["format","channel","quantity","support","unit",payload,"absolute_error","time_unit","time_datum","age"] reading
  let u ← MeasureSource.unit? 256 (← field? obs "unit")
  let rawError ← rq (← field? obs "absolute_error")
  guard (0 ≤ rawError)
  let width := u.scale * rawError
  let canonical (x : ℚ) := u.scale*x + u.offset
  if isBin then
    guard (0 < width)
    let b ← band? (← field? obs payload)
    return ⟨obs,u,.interval (canonical b.1,canonical b.2),width⟩
  else
    return ⟨obs,u,.point (canonical (← rq (← field? obs payload))),width⟩

def DatedObservation.support (d : DatedObservation) : Band :=
  match d.observed with
  | .point x => (x-d.width,x+d.width)
  | .interval b => (b.1-d.width,b.2+d.width)

structure PlannedInstrument where
  fields : Fields
  unit : Measures.Unit
  width : ℚ
  positive : 0 < width

/-- An original design registers a dated instrument and its noise scale. -/
def readPlannedInstrument (doc : Value) : Option PlannedInstrument := do
  let f ← object? ["format","channel","quantity","support","unit","absolute_error",
    "time_unit","time_datum","age"] doc
  literal? "scicert-planned-channel-instrument/1" (← field? f "format")
  let _ ← label? (← field? f "channel")
  let _ ← label? (← field? f "quantity")
  let _ ← label? (← field? f "support")
  let .string datum ← field? f "time_datum" | none
  guard (Measures.digestSyntax datum)
  literal? "s" (← field? f "time_unit")
  let _ ← band? (← field? f "age")
  let u ← MeasureSource.unit? 256 (← field? f "unit")
  let width := u.scale * (← rq (← field? f "absolute_error"))
  if h : 0 < width then return ⟨f,u,width,h⟩ else none

private def designBand (t : Transfer) (width : ℚ) : Option Band := do
  let first :: rest := t.knots | none
  let span := rest.foldl (fun (b : Band) k => (min b.1 k.2,max b.2 k.2)) (first.2,first.2)
  return (span.1-t.discrepancy-width,span.2+t.discrepancy+width)

private structure Acquisition where
  fields : Fields
  unit : Measures.Unit
  band : Band
  interval : Option (Band × ℚ)
  planned : Option ℚ

private def acquisition? (design : Bool) (allowed : Option Band) (doc : Value)
    (t : Transfer) : Option Acquisition := do
  if design then
    let instrument ← readPlannedInstrument doc
    return ⟨instrument.fields,instrument.unit,← designBand t instrument.width,none,some instrument.width⟩
  else
    let d ← readDatedObservation doc
    let interval ← match d.observed with
      | .point _ => pure none
      | .interval b => do
        guard (allowed = some b)
        pure (some (b,d.width))
    return ⟨d.fields,d.unit,d.support,interval,none⟩

structure Result where
  knots : List Band
  readingBand : Band
  discrepancy : ℚ
  ageBand : Band
  inputType : Measures.Ty
  reduction : String
  channel : String
  state : String
  support : String
  timeDatum : String
  probeAgeRange : Band
  validSegments : ∀ s ∈ segmentsOf knots, s.x0 < s.x1
  orderedReading : readingBand.1 ≤ readingBand.2
  nonnegative : 0 ≤ discrepancy
  stages : Option (Stages knots) := none
  chain : Option (Chain knots) := none
  /-- Canonical reported endpoints and the separate original instrument half-width. -/
  intervalObservation : Option (Band × ℚ) := none
  /-- Width from a prospective instrument whose sampled value is still unknown. -/
  plannedWidth : Option ℚ := none

def Result.instrumentWidth (r : Result) : ℚ :=
  r.plannedWidth.getD (match r.intervalObservation with
    | none => (r.readingBand.2-r.readingBand.1)/2
    | some (_,width) => width)

def Result.isPlanned (r : Result) : Bool := r.plannedWidth.isSome

def Result.reportedInterval (r : Result) : Option Band := r.intervalObservation.map Prod.fst

def Result.outputBand (r : Result) : Band := ProxyCalibration.widen r.readingBand r.discrepancy
def Result.segments (r : Result) : List Segment := segmentsOf r.knots
def Result.designSupportOK (r : Result) : Bool :=
  match r.plannedWidth with
  | none => false
  | some width => (decide (0 < width) && r.intervalObservation.isNone) && r.segments.all fun s =>
      decide (r.readingBand.1 ≤ min s.y0 s.y1-r.discrepancy-width ∧
        max s.y0 s.y1+r.discrepancy+width ≤ r.readingBand.2)
def Result.originalGraph (r : Result) (x y : ℝ) : Prop := sourceGraph r.knots r.stages r.chain x y

theorem Result.graph_iff_original (r : Result) (x y : ℝ) :
    ProxyCalibrationComposition.graph r.segments x y ↔ r.originalGraph x y :=
  graph_iff_source r.knots r.stages r.chain x y

def Result.chainStages (r : Result) : Option (List ChainStage) := r.chain.map Chain.stages

theorem Result.chain_graph_iff (r : Result) (ss : List ChainStage) (registration : r.chainStages = some ss)
    (x y : ℝ) : ProxyCalibrationComposition.graph r.segments x y ↔ chainGraph ss x y :=
  map_chain_graph r.chain ss registration x y

def Result.components (r : Result) : List Band :=
  AffineProjection.normalize (ProxyCalibration.inverseCurve r.segments r.outputBand)

private def physicalModel? (model : Value) : Option Fields := do
  let m ← object? ["format", "model_id", "target_id", "target_coordinate", "nuisance_bounds",
    "nuisance_constraints", "channels", "worlds", "probes"] model
  literal? "scicert-finite-world-measurement-model/4" (← field? m "format")
  return m

private def channelProbe? (m : Fields) (names : List String) (channel : String) : Option Fields := do
  let probes ← object? ["target", "channels"] (← field? m "probes")
  let allProbes ← object? names (← field? probes "channels")
  object? ["state", "support", "time_datum", "age", "calibration", "structural_error"]
    (← field? allProbes channel)

private def nuisanceBounds? (m : Fields) : Option (List (String × Band)) := do
  let axes ← roster? (← field? m "nuisance_bounds") 1
  guard (!(axes.map Prod.fst).contains "~target-remainder")
  axes.mapM fun (k, v) => do return (k, ← band? v)

/-- Read the physical sensor, original calibration and dated observation. The caller
validates its own adopted method before attaching that name to the result. -/
def reconstructChannelFor (design : Bool) (allowed : Option Band) (wrapper model curve reading : Value)
    (modelPin physicalPin curvePin readingPin targetId channel reduction : String) : Option Result := do
  guard ([modelPin, physicalPin, curvePin, readingPin].all Measures.digestSyntax)
  guard (named channel && named targetId)
  let w ← object? ["format", "physical_model", "calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? w "format")
  literal? physicalPin (← field? w "physical_model")
  let m ← physicalModel? model
  let _ ← label? (← field? m "model_id")
  literal? targetId (← field? m "target_id")
  let coord ← object? ["canonical_meaning", "display_unit", "chart"] (← field? m "target_coordinate")
  let _ ← label? (← field? coord "canonical_meaning")
  let _ ← label? (← field? coord "display_unit")
  let _ ← MeasureSource.unit? 256 (← field? coord "chart")
  let bounds ← nuisanceBounds? m

  let channels ← roster? (← field? m "channels") 1
  let names := channels.map Prod.fst
  let curves ← object? names (← field? w "calibrations")
  literal? curvePin (← field? curves channel)
  let curvePins ← curves.mapM fun (_, v) => do
    let .string pin := v | none
    guard (Measures.digestSyntax pin)
    return pin
  let readingPins ← channels.mapM fun (_, v) => do
    let ch ← object? ["quantity", "unit", "support", "source"] v
    let .string pin ← field? ch "source" | none
    guard (Measures.digestSyntax pin && !curvePins.contains pin)
    return pin
  guard readingPins.Nodup
  let worlds ← roster? (← field? m "worlds") 2
  for (_, v) in worlds do
    let spec ← object? ["dynamics"] v
    let .string pin ← field? spec "dynamics" | none
    guard (Measures.digestSyntax pin && pin != physicalPin && !curvePins.contains pin && !readingPins.contains pin)

  let entry ← object? ["quantity", "unit", "support", "source"] (← field? channels channel)
  literal? readingPin (← field? entry "source")
  let quantity ← label? (← field? entry "quantity")
  let support ← label? (← field? entry "support")
  let channelUnit ← MeasureSource.unit? 256 (← field? entry "unit")
  let p ← channelProbe? m names channel
  let state ← label? (← field? p "state")
  literal? support (← field? p "support")
  let .string datum ← field? p "time_datum" | none
  guard (Measures.digestSyntax datum)
  let ageRange ← affineRange bounds (← field? p "age")
  let _ ← affineRange bounds (← field? p "calibration")
  guard (0 ≤ (← rq (← field? p "structural_error")))

  let t ← readTransfer curve state quantity support datum channelUnit.type
  let acquisition ← acquisition? design allowed reading t
  let obs := acquisition.fields
  literal? channel (← field? obs "channel")
  literal? quantity (← field? obs "quantity")
  literal? support (← field? obs "support")
  literal? datum (← field? obs "time_datum")
  literal? "s" (← field? obs "time_unit")
  let age ← band? (← field? obs "age")
  guard (age.1 ≤ ageRange.1 ∧ ageRange.2 ≤ age.2)
  guard (acquisition.unit.type = channelUnit.type)
  let band := acquisition.band
  if hr : band.1 ≤ band.2 then
    return ⟨t.knots, band, t.discrepancy, age, t.inputType, reduction, channel, state, support, datum,
            ageRange, t.validSegments, hr, t.nonnegative, t.stages, t.chain,
            acquisition.interval, acquisition.planned⟩
  else none

def reconstructChannelWithInterval := reconstructChannelFor false

/-- Ordinary calibration recovery admits dated point measurements. -/
def reconstructChannel := reconstructChannelWithInterval none

def reconstruct (wrapper model curve reading request : Value)
    (modelPin physicalPin curvePin readingPin targetId channel : String) : Option Result := do
  let req ← object? ["format", "model_digest", "target_id", "trajectory_reduction"] request
  literal? "scicert-calibrated-history-set-request/1" (← field? req "format")
  literal? modelPin (← field? req "model_digest")
  literal? targetId (← field? req "target_id")
  let .string reduction ← field? req "trajectory_reduction" | none
  guard (reduction = "drop-quadratic-from-origin/v1" ∨ reduction = "centered-affine-on-age-support/v1")
  reconstructChannel wrapper model curve reading modelPin physicalPin curvePin readingPin targetId channel reduction

/-- Retrieve the named world's state chart. The world selects the original
dynamics digest. The model's channel and that dynamics law agree on the
probed state, support and clock and the law covers the entire probe age range. -/
def originalInputUnit? (model law : Value) (r : Result) (world lawPin : String) : Option Measures.Unit := do
  guard (named world && Measures.digestSyntax lawPin)
  let m ← physicalModel? model
  let worlds ← roster? (← field? m "worlds") 2
  let spec ← object? ["dynamics"] (← field? worlds world)
  literal? lawPin (← field? spec "dynamics")
  let channels ← roster? (← field? m "channels") 1
  let p ← channelProbe? m (channels.map Prod.fst) r.channel
  literal? r.state (← field? p "state")
  literal? r.support (← field? p "support")
  literal? r.timeDatum (← field? p "time_datum")
  let age ← affineRange (← nuisanceBounds? m) (← field? p "age")
  guard (age = r.probeAgeRange)
  let lawFields ← object? ["format", "states", "supports", "time_unit", "time_datum",
    "start", "end", "initial", "rate", "curvature"] law
  literal? "scicert-continuous-affine-dynamics/1" (← field? lawFields "format")
  literal? "s" (← field? lawFields "time_unit")
  literal? r.timeDatum (← field? lawFields "time_datum")
  let start ← rq (← field? lawFields "start")
  let finish ← rq (← field? lawFields "end")
  guard (start < finish ∧ start ≤ age.1 ∧ age.2 ≤ finish)
  let states ← roster? (← field? lawFields "states") 1
  let supports ← object? (states.map Prod.fst) (← field? lawFields "supports")
  literal? r.support (← field? supports r.state)
  MeasureSource.unit? 256 (← field? states r.state)

def admitInputChart (model law : Value) (r : Result) (world lawPin : String) : Bool :=
  match originalInputUnit? model law r world lawPin with
  | none => false
  | some u => decide (u.type = r.inputType ∧ u.type = Measures.Ty.difference u.type.dimension ∧
      u.scale = 1 ∧ u.offset = 0)

theorem admitInputChart_iff (model law : Value) (r : Result) (world lawPin : String) :
    admitInputChart model law r world lawPin = true ↔ ∃ u,
      originalInputUnit? model law r world lawPin = some u ∧ u.type = r.inputType ∧
      u.type = Measures.Ty.difference u.type.dimension ∧ u.scale = 1 ∧ u.offset = 0 := by
  cases h : originalInputUnit? model law r world lawPin <;> simp [admitInputChart, h]

private theorem covers_iff (x : ℝ) (ps : List Band) :
    AffineProjection.covers x ps ↔ ProxyCalibration.covers ps x := by
  induction ps with
  | nil => simp [AffineProjection.covers, ProxyCalibration.covers]
  | cons p ps ih =>
    rw [AffineProjection.covers, ih]
    constructor
    · rintro (hx | ⟨q, hq, hx⟩)
      · exact ⟨p, by simp, hx⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hx⟩
    · rintro ⟨q, hq, hx⟩
      rcases List.mem_cons.mp hq with eq | tail
      · subst q
        exact Or.inl hx
      · exact Or.inr ⟨q, tail, hx⟩

/-- The merged components denote exactly the inverse of the widened reading
on the reconstructed calibration. This claim covers inversion at the actual
input, before any separately justified physical trajectory error. -/
theorem components_iff (r : Result) (x : ℝ) :
    AffineProjection.covers x r.components ↔ ProxyCalibration.fits r.segments r.outputBand x := by
  rw [Result.components, AffineProjection.covers_normalize, covers_iff]
  exact ProxyCalibration.curve_inverse_iff r.validSegments r.outputBand x

private theorem output_iff (r : Result) (z : ℝ) :
    ProxyCalibration.inside r.outputBand z ↔
      ∃ v : ℝ, ProxyCalibration.inside r.readingBand v ∧ |v-z| ≤ (r.discrepancy : ℝ) := by
  have ordered : (r.readingBand.1 : ℝ) ≤ r.readingBand.2 := by exact_mod_cast r.orderedReading
  have positive : (0 : ℝ) ≤ r.discrepancy := by exact_mod_cast r.nonnegative
  simp only [Result.outputBand, ProxyCalibration.widen, ProxyCalibration.inside, Rat.cast_add, Rat.cast_sub]
  constructor
  · rintro ⟨left, right⟩
    by_cases hl : z < (r.readingBand.1 : ℝ)
    · exact ⟨r.readingBand.1, ⟨le_rfl, ordered⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    by_cases hu : (r.readingBand.2 : ℝ) < z
    · exact ⟨r.readingBand.2, ⟨ordered, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨z, ⟨le_of_not_gt hl, le_of_not_gt hu⟩, by simpa using positive⟩
  · rintro ⟨v, ⟨l,u⟩, err⟩
    obtain ⟨a,b⟩ := abs_le.mp err
    exact ⟨by linarith, by linarith⟩

theorem components_reading_iff (r : Result) (x : ℝ) :
    AffineProjection.covers x r.components ↔ ∃ s ∈ r.segments,
      ProxyCalibration.inside (s.x0,s.x1) x ∧ ∃ v : ℝ,
        ProxyCalibration.inside r.readingBand v ∧ |v - s.value x| ≤ (r.discrepancy : ℝ) := by
  rw [components_iff]
  simp only [ProxyCalibration.fits, output_iff]

/-- Inverse membership uses the original instrument graph and one terminal output discrepancy. -/
theorem components_original_reading_iff (r : Result) (x : ℝ) :
    AffineProjection.covers x r.components ↔ ∃ y : ℝ, r.originalGraph x y ∧
      ∃ v : ℝ, ProxyCalibration.inside r.readingBand v ∧ |v - y| ≤ (r.discrepancy : ℝ) := by
  rw [components_reading_iff]
  constructor
  · rintro ⟨s, hs, hx, v, hv, err⟩
    exact ⟨s.value x, (r.graph_iff_original x _).mp ⟨s, hs, hx, rfl⟩, v, hv, err⟩
  · rintro ⟨y, hy, v, hv, err⟩
    obtain ⟨s, hs, hx, hsy⟩ := (r.graph_iff_original x y).mpr hy
    exact ⟨s, hs, hx, v, hv, by simpa only [hsy] using err⟩

/-- Every possible future reading, including the registered noise and terminal
calibration error, belongs to the design's unconditional instrument support. -/
theorem Result.planned_reading_supported (r : Result) {width : ℚ}
    (design : r.plannedWidth = some width) (support : r.designSupportOK = true)
    {x nominal latent reading : ℝ} (graph : r.originalGraph x nominal)
    (modelError : |latent - nominal| ≤ (r.discrepancy : ℝ))
    (noise : |reading - latent| ≤ (width : ℝ)) : ProxyCalibration.inside r.readingBand reading := by
  obtain ⟨s,member,hx,hval⟩ := (r.graph_iff_original x nominal).mpr graph
  have atPoint := s.value_inside_endpoints (r.validSegments s member) hx
  rw [hval] at atPoint
  simp only [designSupportOK, design, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at support
  obtain ⟨low,high⟩ := support.2 s member
  have lo : (r.readingBand.1 : ℝ) ≤ (min s.y0 s.y1 : ℚ) - (r.discrepancy : ℝ) - width := by
    exact_mod_cast low
  have hi : ((max s.y0 s.y1 : ℚ) : ℝ) + r.discrepancy + width ≤ r.readingBand.2 := by
    exact_mod_cast high
  obtain ⟨lower,upper⟩ := atPoint
  obtain ⟨em,ep⟩ := abs_le.mp modelError
  obtain ⟨nm,np⟩ := abs_le.mp noise
  constructor <;> linarith

/-- A design's compatibility region admits every input on the original
calibration graph before any future reading is made. -/
theorem Result.planned_preimage_iff (r : Result) {width : ℚ}
    (design : r.plannedWidth = some width) (support : r.designSupportOK = true) (x : ℝ) :
    AffineProjection.covers x r.components ↔ ∃ y, r.originalGraph x y := by
  rw [components_original_reading_iff]
  constructor
  · rintro ⟨y,g,_⟩
    exact ⟨y,g⟩
  · rintro ⟨y,g⟩
    have positive := support
    simp only [designSupportOK,design,Bool.and_eq_true,decide_eq_true_eq] at positive
    have err : |y-y| ≤ (r.discrepancy : ℝ) := by simpa using (show (0:ℝ) ≤ r.discrepancy by exact_mod_cast r.nonnegative)
    have noise : |y-y| ≤ (width : ℝ) := by
      simpa using (show (0:ℝ) ≤ width by exact_mod_cast positive.1.1.le)
    exact ⟨y,g,y,r.planned_reading_supported design support g err noise,err⟩

theorem components_chain_reading_iff (r : Result) (ss : List ChainStage) (registration : r.chainStages = some ss)
    (x : ℝ) : AffineProjection.covers x r.components ↔ ∃ y : ℝ, chainGraph ss x y ∧
      ∃ v : ℝ, ProxyCalibration.inside r.readingBand v ∧ |v-y| ≤ (r.discrepancy : ℝ) := by
  rw [components_original_reading_iff]
  have graph (y : ℝ) : r.originalGraph x y ↔ chainGraph ss x y :=
    (r.graph_iff_original x y).symm.trans (r.chain_graph_iff ss registration x y)
  simp only [graph]

#print axioms Stages.graph_iff
#print axioms Chain.graph_iff
#print axioms Chain.total
#print axioms Transfer.chain_graph_iff
#print axioms Result.chain_graph_iff
#print axioms components_chain_reading_iff
#print axioms Transfer.graph_iff_original
#print axioms Result.graph_iff_original
#print axioms components_original_reading_iff
#print axioms Result.planned_reading_supported
#print axioms Result.planned_preimage_iff
#print axioms components_iff
#print axioms components_reading_iff
#print axioms admitInputChart_iff
end SciCert.UQ.ProxyCalibrationOriginals
