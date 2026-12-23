import SciCert.UQ.CalibratedSensitivityOriginals
import SciCert.UQ.CoupledHistoryOriginals
import SciCert.UQ.CoupledHistoryEquation

/-! Registered alternatives for a common coupled physical history. Alternative
instrument curves can differ. Multiple meshes for the same original registration
constrain the same continuum set of trajectories. -/
namespace SciCert.UQ.CoupledCalibrationSensitivity

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (inventory named)
open AffineFeasibility (Row Fits)
open CoupledHistoryFlow (Law Probe Input)
open CoupledHistoryOriginals (World Channel)
open ProxyCalibration (Band Segment inside)

abbrev Materials := CalibratedSensitivityOriginals.Materials
abbrev Inputs := CalibratedSensitivityOriginals.Inputs

structure Choice where
  name : String
  wrapper : String
  steps : Nat
  physical : String
  deriving DecidableEq

def choices (request protocol : Value) (protocolPin target : String) (names : List String) :
    Option (List Choice) := do
  let q ← object? ["format","protocol_digest","target_id"] request
  literal? "scicert-calibrated-history-sensitivity-request/2" (← field? q "format")
  guard (Measures.digestSyntax protocolPin && named target)
  literal? protocolPin (← field? q "protocol_digest")
  literal? target (← field? q "target_id")
  let p ← object? ["format","target_id","physical_model","alternatives"] protocol
  literal? "scicert-calibrated-history-alternatives/2" (← field? p "format")
  literal? target (← field? p "target_id")
  let .string physical ← field? p "physical_model" | none
  guard (Measures.digestSyntax physical)
  let roster ← inventory (← field? p "alternatives") names 2
  names.mapM fun name => do
    let a ← object? ["model_digest","steps"] (← field? roster name)
    let .string wrapper ← field? a "model_digest" | none
    guard (Measures.digestSyntax wrapper)
    let steps ← natural? 4096 (← field? a "steps")
    guard (0 < steps)
    return ⟨name,wrapper,steps,physical⟩

/-- Field order agrees with the canonical bytes of the independently adopted child request. -/
def Choice.request (c : Choice) (target : String) : Value :=
  .object [("format",.string "scicert-coupled-history-set-request/2"),("model_digest",.string c.wrapper),
    ("steps",.integer (Int.ofNat c.steps)),("target_id",.string target)]

def inputs (docs : Materials) (target : String) (c : Choice) : Option Inputs :=
  CalibratedSensitivityOriginals.inputsForRequest docs target c.wrapper (c.request target) (some c.physical)

def selectInputs (req protocol : Value) (docs : Materials) (pin target : String) (names : List String)
    (index : Nat) : Option Inputs := do
  let roster ← choices req protocol pin target names
  inputs docs target (← roster[index]?)

def sharedContext (req protocol : Value) (docs : Materials) (pin target : String)
    (names channels : List String) (quantity readings : Value) : Option (List Band) := do
  let roster ← choices req protocol pin target names
  let expected ← CalibratedSensitivityOriginals.reportedContext quantity readings channels
  roster.mapM fun c => do
    let original ← inputs docs target c
    let (found,age) ← CalibratedSensitivityOriginals.context original.model original.readings channels
    guard (found = expected)
    return age

/-- When a registered mesh fails its numerical obligations, its original physical
set can still be evaluated on a registered sibling mesh for the same instrument
wrapper. Only the step count is taken from the sibling. -/
def Choice.evaluationRequest (c evaluator : Choice) (target : String) : Option Value :=
  if c.wrapper = evaluator.wrapper ∧ c.physical = evaluator.physical then
    some (Choice.request {c with steps := evaluator.steps} target)
  else none

def evaluationInputs (docs : Materials) (target : String) (c evaluator : Choice) : Option Inputs := do
  let request ← c.evaluationRequest evaluator target
  CalibratedSensitivityOriginals.inputsForRequest docs target c.wrapper request (some c.physical)

theorem evaluationRequest_iff (c evaluator : Choice) (target : String) (request : Value) :
    c.evaluationRequest evaluator target = some request ↔
      c.wrapper = evaluator.wrapper ∧ c.physical = evaluator.physical ∧
      request = Choice.request {c with steps := evaluator.steps} target := by
  unfold Choice.evaluationRequest
  split
  next h =>
    constructor
    · intro accepted
      exact ⟨h.1,h.2,(Option.some.inj accepted).symm⟩
    · rintro ⟨_,_,rfl⟩
      rfl
  next h =>
    constructor
    · intro impossible
      cases impossible
    · intro facts
      exact False.elim (h ⟨facts.1,facts.2.1⟩)

theorem evaluationInputs_eq (docs : Materials) (target : String) (c evaluator : Choice)
    (wrapper : c.wrapper = evaluator.wrapper) (physical : c.physical = evaluator.physical) :
    evaluationInputs docs target c evaluator = inputs docs target evaluator := by
  simp [evaluationInputs,inputs,Choice.evaluationRequest,Choice.request,wrapper,physical]

private def channelTransfer (original : Inputs) (channel pin : String) :
    Option ProxyCalibrationOriginals.Transfer := do
  let .object wrapper := original.wrapper | none
  let .object links ← field? wrapper "calibrations" | none
  literal? pin (← field? links channel)
  let curve ← original.curves.lookup pin
  let .object model := original.model | none
  let .object channels ← field? model "channels" | none
  let info ← object? ["quantity","support","unit","source"] (← field? channels channel)
  let probes ← object? ["target","channels"] (← field? model "probes")
  let .object channelProbes ← field? probes "channels" | none
  let probe ← object? ["state","support","time_datum","age","structural_error","calibration"]
    (← field? channelProbes channel)
  let .string state ← field? probe "state" | none
  let .string quantity ← field? info "quantity" | none
  let .string support ← field? info "support" | none
  let .string datum ← field? probe "time_datum" | none
  let chart ← MeasureSource.unit? 256 (← field? info "unit")
  ProxyCalibrationOriginals.readTransfer curve state quantity support datum chart.type

/-- Resolve both instrument pins through the two adopted alternatives of one
physical model, with the channel binding taken from that same original model. -/
def calibrationPair (docs : Materials) (target : String) (a b : Choice)
    (channel leftPin rightPin : String) :
    Option (ProxyCalibrationOriginals.Transfer × ProxyCalibrationOriginals.Transfer) := do
  guard (a.physical = b.physical ∧ a.wrapper ≠ b.wrapper)
  let aInputs ← inputs docs target a
  let bInputs ← inputs docs target b
  return (← channelTransfer aInputs channel leftPin, ← channelTransfer bInputs channel rightPin)

abbrev TransferPair := ProxyCalibrationOriginals.Transfer × ProxyCalibrationOriginals.Transfer

def checkRepresentation (original : Option TransferPair) (knots : List Band) (radius : ℚ) : Bool :=
  match original with
  | none => false
  | some (a,b) =>
    let base := ProxyCalibrationOriginals.segmentsOf knots
    decide (a.inputType = b.inputType ∧ a.discrepancy = radius ∧ b.discrepancy = radius) &&
      (ProxyCalibrationComposition.refines base (ProxyCalibrationOriginals.segmentsOf a.knots) &&
       ProxyCalibrationComposition.refines base (ProxyCalibrationOriginals.segmentsOf b.knots))

/-- The two adopted registrations have the same graph, including their full
domain, and use the same canonical output discrepancy. -/
def RepresentationInvariant (original : Option TransferPair) (knots : List Band) (radius : ℚ) : Prop :=
  ∃ a b, original = some (a,b) ∧ a.inputType = b.inputType ∧
    a.discrepancy = radius ∧ b.discrepancy = radius ∧
    ∀ x y, let graph := ProxyCalibrationComposition.graph (ProxyCalibrationOriginals.segmentsOf knots) x y
      (a.originalGraph x y ↔ graph) ∧ (b.originalGraph x y ↔ graph)

theorem checkedRepresentation_sound {original : Option TransferPair} {knots : List Band} {radius : ℚ}
    (ok : checkRepresentation original knots radius = true) :
    RepresentationInvariant original knots radius := by
  cases original with
  | none => simp [checkRepresentation] at ok
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [checkRepresentation,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨a,b,rfl,ok.1.1,ok.1.2.1,ok.1.2.2,?_⟩
    intro x y
    exact ⟨(a.graph_iff_original x y).symm.trans
        (ProxyCalibrationComposition.refinement_graph_iff ok.2.1 x y),
      (b.graph_iff_original x y).symm.trans
        (ProxyCalibrationComposition.refinement_graph_iff ok.2.2 x y)⟩

#print axioms checkedRepresentation_sound

deriving instance DecidableEq for CoupledHistoryFlow.Input
deriving instance DecidableEq for CoupledHistoryFlow.Law

/-- All input coordinates, calibration, dated reading and error facts on which
one original observation depends. Stage order, charts and knots distinguish
registered instruments that have the same flattened response. -/
structure Observation (d : Nat) where
  name : String
  stateName : String
  support : String
  datum : String
  inputType : Measures.Ty
  probe : Input d
  ageBand : Band
  readingBand : Band
  discrepancy : ℚ
  segments : List Segment
  stages : Option (Measures.Unit × List Band × List Band)
  chain : Option (List ProxyCalibrationOriginals.ChainStage)
  deriving DecidableEq

def observation {n d law box start h steps} (c : @Channel n d law box start h steps) : Observation d :=
  ⟨c.name,c.calibration.state,c.calibration.support,c.calibration.timeDatum,c.calibration.inputType,
   c.probe.input,c.calibration.ageBand,c.calibration.readingBand,c.calibration.discrepancy,
   c.calibration.segments,c.calibration.stages.map (fun s => (s.intermediateUnit,s.first,s.second)),
   c.calibration.chainStages⟩

noncomputable def signal {n d} (p : Input d) (start : ℚ) (z : Fin n → ℝ)
    (Y : ℝ → Fin d → ℝ) (e : ℝ) : ℝ :=
  Y (p.age.value z - (start : ℝ)) p.state + p.calibration.value z + e

def Observation.compatible {n d} (c : Observation d) (start : ℚ) (z : Fin n → ℝ)
    (Y : ℝ → Fin d → ℝ) : Prop :=
  inside c.ageBand (c.probe.age.value z) ∧ ∃ e : ℝ, |e| ≤ (c.probe.structural : ℝ) ∧
    ∃ s ∈ c.segments, inside (s.x0,s.x1) (signal c.probe start z Y e) ∧
      ∃ v : ℝ, inside c.readingBand v ∧ |v - s.value (signal c.probe start z Y e)| ≤ (c.discrepancy : ℝ)

/-- The state dimension is existential in an original world, and every sensor and
the target refer to coordinates of that very same state vector. Mesh-dependent
solver radii, enclosures, and search order do not enter this continuum problem. -/
structure Problem (n d : Nat) where
  names : List String
  physicalNames : List String
  format : String
  datum : String
  start : ℚ
  finish : ℚ
  duration : ℚ
  law : Law n d
  prior : List Row
  target : Input d
  channels : Finset (Observation d)
  deriving DecidableEq

abbrev Signature (n : Nat) := Σ d : Nat, Problem n d

def signature {n} (w : World n) : Signature n :=
  ⟨w.states.length,⟨w.stateNames,w.originalStateNames,w.dynamicsFormat,w.datum,w.start,w.finish,
    (w.steps : ℚ)*w.h,w.law,w.prior,w.targetProbe.input,(w.channels.map observation).toFinset⟩⟩

def Problem.realizable {n d} (s : Problem n d) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ), Fits n s.prior z ∧ s.law.Equation (s.duration : ℝ) z Y ∧
    (conditioned = true → ∀ c ∈ s.channels, c.compatible s.start z Y) ∧
    ∃ e : ℝ, |e| ≤ (s.target.structural : ℝ) ∧ y = signal s.target s.start z Y e

private theorem original_equation {n} (w : World n) (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) :
    w.law.Physical w.h w.steps z Y ↔ w.law.Equation (((w.steps : ℚ)*w.h : ℚ) : ℝ) z Y := by
  let full := (w.steps : ℚ)*w.h
  have positive : 0 < full := mul_pos (Nat.cast_pos.mpr w.targetProbe.horizon) w.positiveStep
  have same := w.law.physical_mesh_invariant w.h full w.steps 1 z Y w.positiveStep positive (by simp [full])
  exact same.trans (by simpa only [Nat.cast_one,one_mul] using w.law.physical_iff_equation full 1 z Y positive)

theorem realizable_iff {n} (w : World n) (conditioned : Bool) (y : ℝ) :
    w.realizable conditioned y ↔ (signature w).2.realizable conditioned y := by
  constructor
  · rintro ⟨z,Y,prior,physical,observed,target⟩
    refine ⟨z,Y,prior,(original_equation w z Y).mp physical,?_,target⟩
    intro fit c hc
    change c ∈ (w.channels.map observation).toFinset at hc
    obtain ⟨registered,member,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact observed fit registered member
  · rintro ⟨z,Y,prior,physical,observed,target⟩
    refine ⟨z,Y,prior,(original_equation w z Y).mpr physical,?_,target⟩
    intro fit c hc
    exact observed fit (observation c) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,hc,rfl⟩))

/-- Both originals must successfully reconstruct before a physical equality is
inferred. A pair of missing worlds never establishes compatibility. -/
def aligned {n} (a b : Option (World n)) : Bool :=
  match a, b with
  | some u, some v => decide (signature u = signature v)
  | _, _ => false

theorem aligned_realizable {n} {a b : Option (World n)} (ok : aligned a b = true)
    (conditioned : Bool) (y : ℝ) :
    (∃ w, a = some w ∧ w.realizable conditioned y) ↔
    (∃ w, b = some w ∧ w.realizable conditioned y) := by
  cases a with
  | none => simp [aligned] at ok
  | some u =>
    cases b with
    | none => simp [aligned] at ok
    | some v =>
      have h : signature u = signature v := of_decide_eq_true ok
      have same : u.realizable conditioned y ↔ v.realizable conditioned y := by
        rw [realizable_iff u, realizable_iff v, h]
      constructor
      · rintro ⟨w,derived,hy⟩
        have hw : u = w := Option.some.inj derived
        subst w
        exact ⟨v,rfl,same.mp hy⟩
      · rintro ⟨w,derived,hy⟩
        have hw : v = w := Option.some.inj derived
        subst w
        exact ⟨u,rfl,same.mpr hy⟩

abbrev NamedWorld (n : Nat) := String × Option (World n)

def namedPossible {n} (name : String) (conditioned : Bool) (y : ℝ) : List (NamedWorld n) → Prop
  | [] => False
  | a :: rest => (a.1 = name ∧ ∃ w, a.2 = some w ∧ w.realizable conditioned y) ∨
      namedPossible name conditioned y rest

/-- The same named physical world can witness either mesh. Taking the existential
over names preserves this equivalence for the entire registered study. -/
theorem aligned_roster {n} {left right : List (NamedWorld n)}
    (checked : List.Forall₂ (fun a b : NamedWorld n => a.1 = b.1 ∧ aligned a.2 b.2 = true) left right)
    (name : String) (conditioned : Bool) (y : ℝ) :
    namedPossible name conditioned y left ↔ namedPossible name conditioned y right := by
  induction checked with
  | nil => exact Iff.rfl
  | cons head _ tail =>
    exact or_congr (and_congr (by rw [head.1]) (aligned_realizable head.2 conditioned y)) tail

theorem aligned_group {n} {left right : List (NamedWorld n)}
    (checked : List.Forall₂ (fun a b : NamedWorld n => a.1 = b.1 ∧ aligned a.2 b.2 = true) left right)
    (conditioned : Bool) (y : ℝ) :
    (∃ name, namedPossible name conditioned y left) ↔ (∃ name, namedPossible name conditioned y right) :=
  exists_congr (fun name => aligned_roster checked name conditioned y)

#print axioms evaluationRequest_iff
#print axioms evaluationInputs_eq
#print axioms realizable_iff
#print axioms aligned_realizable
#print axioms aligned_roster
#print axioms aligned_group

end SciCert.UQ.CoupledCalibrationSensitivity
