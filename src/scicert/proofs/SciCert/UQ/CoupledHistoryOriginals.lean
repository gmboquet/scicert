import SciCert.Wire.StableSort
import SciCert.UQ.CoupledHistoryProbe
import SciCert.UQ.CalibratedHistoryOriginals
import SciCert.UQ.CoupledHistoryForcingTrend
import SciCert.UQ.CoupledHistoryBilinear

/-! The original coupled generator, initial conditions and forcing determine one vector
solution. Every target and sensor samples this same solution and nuisance vector. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific SciCert.Statistics
open AffineMeasurementOriginals (Fields inventory named label? priorRows)
open ContinuousForwardOriginals (Form Response InBox form?)
open AffineFeasibility (Row Fits entry)
open ProxyCalibration (Band)
open CoupledHistoryFlow (Law Probe)

private def rq := rational? 256

structure State where
  name : String
  support : String
  type : Measures.Ty
  initial : Form
  forcing : Form
  row : List ℚ
  scale : ℚ
  positive : 0 < scale
  trend : Form := ⟨0,[]⟩

def dissipativeFormat := "scicert-coupled-affine-ode/2"
def trendFormat := "scicert-coupled-affine-ode/3"
def nonexpansiveFormat := "scicert-coupled-affine-ode/4"
def bilinearFormat := "scicert-coupled-bilinear-ode/1"

/-- The two physical driver indices retain the source order even when their names
occur in the opposite order in the canonical state roster. -/
structure Interaction (physical : List State) where
  left : Fin physical.length
  right : Fin physical.length
  gains : List ℚ

def Interaction.source {physical : List State} (p : Interaction physical) : CoupledHistoryBilinear.Source physical.length where
  initial := fun i => (physical.get i).initial
  forcing := fun i => (physical.get i).forcing
  matrix := fun i j => entry (physical.get i).row j
  gain := fun i => entry p.gains i
  left := p.left
  right := p.right

/-- The original generator rows refer only to the physical coordinates. -/
def sourceOf (physical : List State) : CoupledHistoryForcingTrend.Source physical.length where
  initial := fun i => (physical.get i).initial
  forcing := fun i => (physical.get i).forcing
  trend := fun i => (physical.get i).trend
  matrix := fun i j => entry (physical.get i).row j

private structure Dynamics where
  states : List State
  physical : List State
  format : String
  start : ℚ
  finish : ℚ
  datum : String
  dissipative : Bool
  interaction : Option (Interaction physical)

private def stateUnit (v : Value) : Option Measures.Unit := do
  let u ← MeasureSource.unit? 256 v
  guard (u.type = Measures.Ty.difference u.type.dimension ∧ u.scale = 1 ∧ u.offset = 0)
  return u

private def liftStates (physical : List State) (duration : ℚ) : Option (List State) :=
  if positive : 0 < duration then
    let main := physical.map fun s =>
      {s with row := s.row ++ physical.map (fun t => if s.name = t.name then 1 else 0)}
    let aux : List State := physical.map fun s =>
      {name := "@forcing/" ++ s.name, support := s.support,
       type := Measures.Ty.difference (s.type.dimension.product {time := -1}),
       initial := ⟨0,[]⟩, forcing := s.trend, row := [], scale := s.scale/duration,
       positive := div_pos s.positive positive}
    let retained := main ++ aux
    let names : List String := retained.map State.name
    match Nat.beq names.length names.eraseDups.length with
    | true => some retained
    | false => none
  else none

private def stateIndex? (physical : List State) (name : String) : Option (Fin physical.length) :=
  let i := (physical.map State.name).idxOf name
  if h : i < physical.length then
    let j : Fin physical.length := ⟨i,h⟩
    if (physical.get j).name = name then some j else none
  else none

private def interaction? (physical : List State) (v : Value) : Option (Interaction physical) := do
  let f ← object? ["left","right","terms"] v
  let left ← stateIndex? physical (← label? (← field? f "left"))
  let right ← stateIndex? physical (← label? (← field? f "right"))
  let a := physical.get left
  let b := physical.get right
  let names := physical.map State.name
  guard (left ≠ right ∧ "@product" ∉ names ∧ a.support = b.support)
  let dim := a.type.dimension.product b.type.dimension
  guard ([dim.length,dim.mass,dim.time,dim.current,dim.temperature,dim.amount,dim.luminousIntensity].all
    (fun e => decide (-127 ≤ e ∧ e ≤ 127)))
  let .object terms ← field? f "terms" | none
  let termNames := terms.map Prod.fst
  guard (!terms.isEmpty)
  guard (termNames.length = termNames.eraseDups.length)
  guard (termNames.all names.contains)
  let gains ← physical.mapM fun dest => do
    match terms.lookup dest.name with
    | none => return 0
    | some t =>
      guard (dest.name ≠ a.name ∧ dest.name ≠ b.name ∧ dest.support = a.support)
      let term ← object? ["coefficient","dimension"] t
      let g ← rq (← field? term "coefficient")
      let coeffDim ← MeasureSource.dimension? (← field? term "dimension")
      guard (g ≠ 0 ∧ (coeffDim.product dim).product {time := 1} = dest.type.dimension)
      return g
  return ⟨left,right,gains⟩

private abbrev ConstantAt (n : Nat) (f : Form) := ∀ i : Fin n, entry f.coefficients i = 0

private theorem constant_value {n : Nat} {f : Form} (h : ConstantAt n f) (z : Fin n → ℝ) :
    f.value z = (f.base : ℝ) := by simp [Form.value,h]

/-- An exact affine initial product when either source factor is constant on
the registered nuisance coordinates. Explicit zero slopes are accepted. -/
private def initialProduct (n : Nat) (a b : Form) :
    Option {f : Form // ∀ z : Fin n → ℝ, f.value z = a.value z * b.value z} := do
  let zero : Form := ⟨0,[]⟩
  if left : ConstantAt n a then
    return ⟨CoupledHistoryFlow.addScaled n zero a.base b,fun z => by
      rw [CoupledHistoryFlow.addScaled_value,constant_value left]
      simp [zero,Form.value,entry]⟩
  else if right : ConstantAt n b then
    return ⟨CoupledHistoryFlow.addScaled n zero b.base a,fun z => by
      rw [CoupledHistoryFlow.addScaled_value,constant_value right]
      simp [zero,Form.value,entry,mul_comm]⟩
  else none

private def productStates {physical : List State} (n : Nat) (p : Interaction physical) : Option (List State) := do
  let a := physical.get p.left
  let b := physical.get p.right
  let initial ← initialProduct n a.initial b.initial
  let main := List.ofFn fun i : Fin physical.length =>
    let state := physical.get i
    {state with row := state.row ++ [p.source.gain i]}
  let driverRow := List.ofFn fun j : Fin physical.length =>
    (if j = p.left then b.forcing.base else 0) + (if j = p.right then a.forcing.base else 0)
  let aux : State := {
    name := "@product", support := a.support, type := Measures.Ty.difference (a.type.dimension.product b.type.dimension),
    initial := initial.val, forcing := ⟨0,[]⟩, row := driverRow ++ [p.source.matrix p.left p.left + p.source.matrix p.right p.right],
    scale := a.scale*b.scale, positive := mul_pos a.positive b.positive }
  return main ++ [aux]

private def dynamics? (axes : List String) (v : Value) : Option Dynamics := do
  let .object fields := v | none
  let .string format ← field? fields "format" | none
  guard (format = "scicert-coupled-affine-ode/1" ∨ format = dissipativeFormat ∨
    format = trendFormat ∨ format = nonexpansiveFormat ∨ format = bilinearFormat)
  let dissipative := format == dissipativeFormat || format == nonexpansiveFormat
  let trending := format == trendFormat
  let keys := ["format","states","supports","time_unit","time_datum","start","end",
    "scales","initial","generator","forcing"]
  let f ← object? (if dissipative then keys ++ ["error_control"] else if trending then keys ++ ["forcing_trend"]
                   else if format = bilinearFormat then keys ++ ["interaction"] else keys) v
  if dissipative then
    let control := if format = nonexpansiveFormat then "scaled-diagonal-nonexpansion/v1" else "scaled-diagonal-dissipation/v1"
    literal? control (← field? f "error_control")
  literal? "s" (← field? f "time_unit")
  let .string datum ← field? f "time_datum" | none
  guard (Measures.digestSyntax datum)
  let start ← rq (← field? f "start")
  let finish ← rq (← field? f "end")
  guard (start < finish)
  let .object units ← field? f "states" | none
  let names := (units.map Prod.fst).stableSort (fun a b => decide (a ≤ b))
  guard (1 ≤ names.length ∧ names.length ≤ 64 ∧ names.Nodup ∧ names.all named)
  let charts ← names.mapM fun name => do return (name, ← stateUnit (← field? units name))
  let supports ← object? names (← field? f "supports")
  let init ← object? names (← field? f "initial")
  let scales ← object? names (← field? f "scales")
  let forcing ← object? names (← field? f "forcing")
  let trends ← if trending then do object? names (← field? f "forcing_trend") else pure []
  let matrix ← object? names (← field? f "generator")
  let states ← names.mapM fun name => do
    let u ← charts.lookup name
    let support ← label? (← field? supports name)
    let x ← form? axes (← field? init name)
    let b ← object? ["dimension","form"] (← field? forcing name)
    let dim ← MeasureSource.dimension? (← field? b "dimension")
    guard (dim.product { time := 1 } = u.type.dimension)
    let force ← form? axes (← field? b "form")
    let trend ← if trending then do
      let g ← object? ["dimension","form"] (← field? trends name)
      let d ← MeasureSource.dimension? (← field? g "dimension")
      guard (d.product {time := 2} = u.type.dimension)
      form? axes (← field? g "form")
    else pure (⟨0,[]⟩ : Form)
    let .object coefficients ← field? matrix name | none
    guard ((coefficients.map Prod.fst).Nodup ∧ coefficients.all (fun kv => names.contains kv.1))
    let row ← charts.mapM fun (source, v) => do
      match coefficients.lookup source with
      | none => pure 0
      | some val =>
        let weight ← object? ["dimension","value"] val
        let d ← MeasureSource.dimension? (← field? weight "dimension")
        guard ((d.product v.type.dimension).product { time := 1 } = u.type.dimension)
        rq (← field? weight "value")
    let scale ← rq (← field? scales name)
    if h : 0 < scale then return (⟨name,support,u.type,x,force,row,scale,h,trend⟩ : State) else none
  let interaction : Option (Interaction states) ←
    if format = bilinearFormat then
      (field? f "interaction").bind fun value => (interaction? states value).map some
    else pure none
  let retained ← match interaction with
    | some p => productStates axes.length p
    | none => if trending then liftStates states (finish-start) else pure states
  return ⟨retained,states,format,start,finish,datum,dissipative,interaction⟩

private def lawOf (n : Nat) (states : List State) (dissipative : Bool) : Law n states.length :=
  ⟨fun i => (states.get i).initial, fun i => (states.get i).forcing,
   fun i j => entry (states.get i).row j, fun i => (states.get i).scale, fun i => (states.get i).positive,
   dissipative⟩

structure RegisteredLift {n} (physical retained : List State) (l : Law n retained.length) (duration : ℚ) where
  lift : CoupledHistoryForcingTrend.Lift l (sourceOf physical)
  physicalName : ∀ i, (retained.get (lift.indices (.inl i))).name = (physical.get i).name
  auxiliaryName : ∀ i, (retained.get (lift.indices (.inr i))).name = "@forcing/" ++ (physical.get i).name
  physicalScale : ∀ i, l.scale (lift.indices (.inl i)) = (physical.get i).scale
  auxiliaryScale : ∀ i, l.scale (lift.indices (.inr i)) = (physical.get i).scale / duration

/-- Check the initial conditions and all four generator blocks against the
original physical rows. This supplies the correspondence used by the
continuous-time forcing theorem independently of the Euler mesh. -/
private def liftOf? {n} (physical retained : List State) (format : String) (duration : ℚ) (l : Law n retained.length) :
    Option (format = trendFormat → RegisteredLift physical retained l duration) := do
  if mode : format = trendFormat then
    if count : physical.length + physical.length = retained.length then
      let indices : (Fin physical.length ⊕ Fin physical.length) ≃ Fin retained.length :=
        finSumFinEquiv.trans (finCongr count)
      let main := fun (i : Fin physical.length) => indices (.inl i)
      let aux := fun (i : Fin physical.length) => indices (.inr i)
      let s := sourceOf physical
      if ok : (∀ i, l.initial (main i) = s.initial i) ∧ (∀ i, l.initial (aux i) = (⟨0,[]⟩ : Form)) ∧
          (∀ i, l.forcing (main i) = s.forcing i) ∧ (∀ i, l.forcing (aux i) = s.trend i) ∧
          (∀ i j, l.matrix (main i) (main j) = s.matrix i j) ∧
          (∀ i j, l.matrix (main i) (aux j) = if i = j then 1 else 0) ∧
          (∀ i j, l.matrix (aux i) (main j) = 0) ∧ (∀ i j, l.matrix (aux i) (aux j) = 0) then
        let lift : CoupledHistoryForcingTrend.Lift l s :=
          {indices := indices, initialPhysical := ok.1, initialAux := ok.2.1, forcingPhysical := ok.2.2.1,
           forcingAux := ok.2.2.2.1, matrixPP := ok.2.2.2.2.1, matrixPA := ok.2.2.2.2.2.1,
           matrixAP := ok.2.2.2.2.2.2.1, matrixAA := ok.2.2.2.2.2.2.2}
        if binding : (∀ i, (retained.get (main i)).name = (physical.get i).name) ∧
            (∀ i, (retained.get (aux i)).name = "@forcing/" ++ (physical.get i).name) ∧
            (∀ i, l.scale (main i) = (physical.get i).scale) ∧
            (∀ i, l.scale (aux i) = (physical.get i).scale / duration) then
          return fun _ => ⟨lift,binding.1,binding.2.1,binding.2.2.1,binding.2.2.2⟩
        else none
      else none
    else none
  else return fun h => False.elim (mode h)

structure RegisteredProduct {n} (physical retained : List State) (l : Law n retained.length) where
  interaction : Interaction physical
  lift : CoupledHistoryBilinear.Lift l interaction.source
  physicalName : ∀ i, (retained.get (lift.indices (.inl i))).name = (physical.get i).name
  physicalScale : ∀ i, l.scale (lift.indices (.inl i)) = (physical.get i).scale
  productName : (retained.get (lift.indices (.inr ()))).name = "@product"
  productScale : l.scale (lift.indices (.inr ())) =
    (physical.get interaction.left).scale * (physical.get interaction.right).scale
  productType : (retained.get (lift.indices (.inr ()))).type = Measures.Ty.difference
    ((physical.get interaction.left).type.dimension.product (physical.get interaction.right).type.dimension)
  productSupport : (retained.get (lift.indices (.inr ()))).support = (physical.get interaction.left).support
  sharedSupport : (physical.get interaction.left).support = (physical.get interaction.right).support
  affectedSupport : ∀ i, interaction.source.gain i ≠ 0 → (physical.get i).support = (physical.get interaction.left).support

def RegisteredProduct.source {n} {physical retained : List State} {l : Law n retained.length}
    (c : RegisteredProduct physical retained l) := c.interaction.source

private def productOf? {n} (d : Dynamics) (law : Law n d.states.length) :
    Option (d.format = bilinearFormat → RegisteredProduct d.physical d.states law) := do
  if mode : d.format = bilinearFormat then
    let some p := d.interaction | none
    let s := p.source
    if length : d.physical.length + 1 = d.states.length then
      let one : Unit ≃ Fin 1 :=
        ⟨fun _ => 0,fun _ => (),by intro u; cases u; rfl,fun _ => Subsingleton.elim _ _⟩
      let indices := ((Equiv.sumCongr (Equiv.refl (Fin d.physical.length)) one).trans finSumFinEquiv).trans (finCongr length)
      let main := fun i : Fin d.physical.length => indices (.inl i)
      let aux := indices (.inr ())
      let initial ← initialProduct n (s.initial s.left) (s.initial s.right)
      if original : s.left ≠ s.right ∧ s.gain s.left = 0 ∧ s.gain s.right = 0 ∧
          (∀ j, j ≠ s.left → s.matrix s.left j = 0) ∧ (∀ j, j ≠ s.right → s.matrix s.right j = 0) ∧
          ConstantAt n (s.forcing s.left) ∧ ConstantAt n (s.forcing s.right) then
        if blocks : (∀ i, law.initial (main i) = s.initial i) ∧ (∀ i, law.forcing (main i) = s.forcing i) ∧
            (∀ i j, law.matrix (main i) (main j) = s.matrix i j) ∧ (∀ i, law.matrix (main i) aux = s.gain i) ∧
            law.initial aux = initial.val ∧ law.forcing aux = (⟨0,[]⟩ : Form) ∧
            (∀ j, law.matrix aux (main j) = (if j = s.left then (s.forcing s.right).base else 0) +
              (if j = s.right then (s.forcing s.left).base else 0)) ∧
            law.matrix aux aux = s.matrix s.left s.left + s.matrix s.right s.right then
          let lift : CoupledHistoryBilinear.Lift law s :=
            {indices := indices, distinct := original.1, leftGain := original.2.1, rightGain := original.2.2.1,
             leftRow := original.2.2.2.1, rightRow := original.2.2.2.2.1,
             leftForcing := constant_value original.2.2.2.2.2.1, rightForcing := constant_value original.2.2.2.2.2.2,
             initialPhysical := blocks.1, forcingPhysical := blocks.2.1, matrixPP := blocks.2.2.1,
             matrixPA := blocks.2.2.2.1, initialAux := fun z => by
               change (law.initial aux).value z = _
               rw [blocks.2.2.2.2.1]
               exact initial.property z,
             forcingAux := blocks.2.2.2.2.2.1, matrixAP := blocks.2.2.2.2.2.2.1,
             matrixAA := blocks.2.2.2.2.2.2.2}
          let a := d.physical.get p.left
          let b := d.physical.get p.right
          if names : (∀ i, (d.states.get (main i)).name = (d.physical.get i).name) ∧
              (∀ i, law.scale (main i) = (d.physical.get i).scale) ∧ (d.states.get aux).name = "@product" ∧
              law.scale aux = a.scale*b.scale ∧
              (d.states.get aux).type = Measures.Ty.difference (a.type.dimension.product b.type.dimension) ∧
              (d.states.get aux).support = a.support ∧ a.support = b.support ∧
              (∀ i, p.source.gain i ≠ 0 → (d.physical.get i).support = a.support) then
            return fun _ => ⟨p,lift,names.1,names.2.1,names.2.2.1,names.2.2.2.1,names.2.2.2.2.1,
              names.2.2.2.2.2.1,names.2.2.2.2.2.2.1,names.2.2.2.2.2.2.2⟩
          else none
        else none
      else none
    else none
  else return fun h => False.elim (mode h)

structure Channel {n m : Nat} (law : Law n m) (box : Fin n → Band) (start h : ℚ) (steps : Nat) where
  probe : Probe law box start h steps
  calibration : ProxyCalibrationOriginals.Result
  structuralNonnegative : 0 ≤ probe.structural
  radiusNonnegative : 0 ≤ probe.response.radius
  ageLo : calibration.ageBand.1 ≤ (probe.age.range n box).1
  ageHi : (probe.age.range n box).2 ≤ calibration.ageBand.2

def Channel.name {n m law box start h steps} (c : @Channel n m law box start h steps) := c.calibration.channel
def Channel.response {n m law box start h steps} (c : @Channel n m law box start h steps) := c.probe.response
def Channel.sensor {n m law box start h steps} (c : @Channel n m law box start h steps) :
    CalibratedProjection.Sensor :=
  ⟨c.response.base, c.response.coefficients, AffineProjection.normalize
    (c.calibration.components.map fun b => ProxyCalibration.widen b c.response.radius)⟩

structure World (n : Nat) where
  states : List State
  law : Law n states.length
  box : Fin n → Band
  restrictions : List Row
  start : ℚ
  finish : ℚ
  datum : String
  steps : Nat
  h : ℚ
  positiveStep : 0 < h
  targetProbe : Probe law box start h steps
  targetStructuralNonnegative : 0 ≤ targetProbe.structural
  targetRadiusNonnegative : 0 ≤ targetProbe.response.radius
  channels : List (Channel law box start h steps)
  physicalStates : List State
  originalFormat : String
  trendCertificate : originalFormat = trendFormat → RegisteredLift physicalStates states law (finish-start)
  productCertificate : originalFormat = bilinearFormat → RegisteredProduct physicalStates states law

def World.stateNames {n} (w : World n) := w.states.map State.name
def World.originalStateNames {n} (w : World n) := w.physicalStates.map State.name
def World.dynamicsFormat {n} (w : World n) := w.originalFormat
def World.trendSource {n} (w : World n) := sourceOf w.physicalStates
def World.trendLift {n} (w : World n) (mode : w.originalFormat = trendFormat) :
    CoupledHistoryForcingTrend.Lift w.law w.trendSource := (w.trendCertificate mode).lift
def World.interactionDrivers {n} (w : World n) (mode : w.dynamicsFormat = bilinearFormat) : List String :=
  let p := (w.productCertificate mode).interaction
  [(w.physicalStates.get p.left).name,(w.physicalStates.get p.right).name]
def World.stateScales {n} (w : World n) := List.ofFn w.law.scale
def World.target {n} (w : World n) := w.targetProbe.response
def World.prior {n} (w : World n) := CalibratedHistoryOriginals.boxPrior w.box w.restrictions
def World.sensors {n} (w : World n) := w.channels.map Channel.sensor
def World.zeroDefect {n} (w : World n) : Bool :=
  (List.range w.steps).all fun k => w.law.defect w.box w.h k == 0
def World.exact {n} (w : World n) : Bool :=
  (w.zeroDefect && (w.target.radius == 0)) &&
    w.channels.all fun c => (c.response.radius == 0) && (c.calibration.discrepancy == 0)

def World.mesh {n} (w : World n) : List (ℚ × ℚ × ℚ × ℚ × ℚ) :=
  (List.range w.steps).map fun (k : Nat) =>
    (w.start + (k:ℚ)*w.h, w.start + ((k:ℚ)+1)*w.h, w.law.defect w.box w.h k,
     w.law.errors w.box w.h k, w.law.errors w.box w.h (k+1))

structure ProbeTrace where
  state : String
  age : Band
  midpoint : ℚ
  step : Nat
  slope : ℚ
  solver : ℚ
  chronology : ℚ
  reduction : ℚ
  structural : ℚ
  base : ℚ
  coefficients : List ℚ
  deriving DecidableEq

def World.probeTrace {n} (w : World n) (p : Probe w.law w.box w.start w.h w.steps) : ProbeTrace :=
  ⟨(w.states.get p.state).name, (p.response.ageLower,p.response.ageUpper), p.ageMidpoint,p.midpointStep,
   p.centerSlope,p.solverError,p.chronologyError,p.response.reduction,p.response.structural,
   p.response.base,p.response.coefficients⟩

def World.project {n} (w : World n) (conditioned : Bool) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n w.prior w.target.base w.target.coefficients w.target.radius
    (if conditioned then w.sensors else []) tree

private def readProbe {n} (axes originalNames : List String) (states : List State) (law : Law n states.length)
    (box : Fin n → Band) (datum : String) (start finish h : ℚ) (steps : Nat)
    (v : Value) (kind : Measures.Ty) (sensor : Bool) : Option (Probe law box start h steps) := do
  let keys := ["state","support","time_datum","age","structural_error"]
  let p ← object? (if sensor then keys ++ ["calibration"] else keys) v
  let state ← label? (← field? p "state")
  guard (originalNames.contains state)
  let k := (states.map State.name).idxOf state
  if hk : k < states.length then
    let i : Fin states.length := ⟨k,hk⟩
    let definition := states.get i
    guard (definition.name = state ∧ definition.type = kind)
    literal? definition.support (← field? p "support")
    literal? datum (← field? p "time_datum")
    let age ← form? axes (← field? p "age")
    let a := age.range n box
    guard (start ≤ a.1 ∧ a.1 ≤ a.2 ∧ a.2 ≤ finish)
    let calibration ← if sensor then form? axes (← field? p "calibration")
                      else pure (⟨0,List.replicate n 0⟩ : Form)
    let structural ← rq (← field? p "structural_error")
    guard (0 ≤ structural)
    law.reduceProbe? box start h steps i age calibration structural
  else none

/-- A selected world and a set of original measurement names. The canonical
order is shared by the adopted request and its deletion certificates. -/
def readingSelection? (value : Value) : Option (String × List String) := do
  let fields ← object? ["world","readings"] value
  let world ← label? (← field? fields "world")
  let readings ← array? label? (← field? fields "readings")
  guard (0 < readings.length ∧ readings.length ≤ 64 ∧ readings.Nodup)
  return (world,readings.stableSort (fun a b => a ≤ b))

def reconstructWithInstrumentRoles (planned : List String) (intervals : List (String × Band))
    (wrapper model law request : Value) (curves readings : List (String × Value))
    (wrapperPin physicalPin lawPin targetId world : String) (axes constraints channels : List String) :
    Option (World axes.length) := do
  let .object requestFields := request | none
  let citation := field? requestFields "reading_conflict"
  let keys := ["format","model_digest","target_id","steps"]
  let req ← object? (if citation.isSome then "reading_conflict" :: keys else keys) request
  let .string format ← field? req "format" | none
  guard (format = "scicert-coupled-history-set-request/1" ∨ format = "scicert-coupled-history-set-request/2")
  literal? wrapperPin (← field? req "model_digest")
  literal? targetId (← field? req "target_id")
  let steps ← natural? 4096 (← field? req "steps")
  guard (0 < steps)
  let w ← object? ["format","physical_model","calibrations"] wrapper
  literal? "scicert-calibrated-physical-history-model/1" (← field? w "format")
  literal? physicalPin (← field? w "physical_model")
  let curveIds ← inventory (← field? w "calibrations") channels 1
  let m ← object? ["format","model_id","target_id","target_coordinate","nuisance_bounds",
                   "nuisance_constraints","channels","worlds","probes"] model
  literal? "scicert-finite-world-measurement-model/4" (← field? m "format")
  literal? targetId (← field? m "target_id")
  let .object worlds ← field? m "worlds" | none
  if let some original := citation then
    guard (format = "scicert-coupled-history-set-request/2")
    let (cited,names) ← readingSelection? original
    guard ((field? worlds cited).isSome && names.all (fun name => channels.contains name))
  let chosen ← object? ["dynamics"] (← field? worlds world)
  literal? lawPin (← field? chosen "dynamics")
  let coord ← object? ["canonical_meaning","display_unit","chart"] (← field? m "target_coordinate")
  let chart ← MeasureSource.unit? 256 (← field? coord "chart")
  let bounds ← inventory (← field? m "nuisance_bounds") axes 1
  let bs ← axes.mapM fun k => do ProxyCalibrationOriginals.band? (← field? bounds k)
  let box : Fin axes.length → Band := fun i => bs[i.val]?.getD (0,0)
  let cs ← inventory (← field? m "nuisance_constraints") constraints 0
  let rows ← priorRows axes constraints bounds cs
  let extra := rows.drop (2*axes.length)
  guard (rows = CalibratedHistoryOriginals.boxPrior box extra)
  let dynamics ← dynamics? axes law
  let flow := lawOf axes.length dynamics.states dynamics.dissipative
  let certificate ← liftOf? dynamics.physical dynamics.states dynamics.format (dynamics.finish-dynamics.start) flow
  let productCertificate ← productOf? dynamics flow
  let h := (dynamics.finish-dynamics.start) / (steps:ℚ)
  if hh : 0 < h then
    if dynamics.format = dissipativeFormat then guard (0 < flow.margin)
    else guard (flow.admissible h)
    let ps ← object? ["target","channels"] (← field? m "probes")
    let sensors ← inventory (← field? ps "channels") channels 1
    let entries ← inventory (← field? m "channels") channels 1
    let probe := readProbe axes (dynamics.physical.map State.name) dynamics.states flow box
      dynamics.datum dynamics.start dynamics.finish h steps
    let target ← probe (← field? ps "target") chart.type false
    let observed ← channels.mapM fun ch => do
      let c ← object? ["quantity","unit","support","source"] (← field? entries ch)
      let .string readPin ← field? c "source" | none
      let .string curvePin ← field? curveIds ch | none
      let r ← ProxyCalibrationOriginals.reconstructChannelFor (planned.contains ch) (intervals.lookup ch)
        wrapper model (← curves.lookup curvePin) (← readings.lookup readPin) wrapperPin physicalPin curvePin readPin targetId ch
        dynamics.format
      let p ← probe (← field? sensors ch) r.inputType true
      let a := p.age.range axes.length box
      if hp : 0 ≤ p.structural ∧ 0 ≤ p.response.radius ∧ r.ageBand.1 ≤ a.1 ∧ a.2 ≤ r.ageBand.2 then
        let checked : Channel flow box dynamics.start h steps := ⟨p,r,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩
        return (checked,curvePin,readPin)
      else none
    let cp := curves.map Prod.fst
    let rp := readings.map Prod.fst
    guard (cp.Nodup ∧ cp.all (fun k => observed.any fun r => r.2.1 == k))
    guard (rp.Nodup ∧ rp.all (fun k => observed.any fun r => r.2.2 == k))
    let order (a b : Channel flow box dynamics.start h steps) : Bool :=
      if a.sensor.bands.length = b.sensor.bands.length then decide (a.name ≤ b.name)
      else decide (a.sensor.bands.length < b.sensor.bands.length)
    if ht : 0 ≤ target.structural ∧ 0 ≤ target.response.radius then
      return ⟨dynamics.states,flow,box,extra,dynamics.start,dynamics.finish,dynamics.datum,steps,h,hh,
              target,ht.1,ht.2,(observed.map Prod.fst).stableSort order,dynamics.physical,dynamics.format,
              certificate,productCertificate⟩
    else none
  else none

def reconstructWithIntervals := reconstructWithInstrumentRoles []

/-- The ordinary hard-set reconstruction requires dated point observations. -/
def reconstruct := reconstructWithIntervals []

/-- Value at the original elapsed sampling time including the shared additive calibration
and the individual registered structural discrepancy. -/
noncomputable def signal {n m law box start h steps} (p : @Probe n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) (d : ℝ) : ℝ :=
  Y (p.age.value z - (start : ℝ)) p.state + p.calibration.value z + d

def Channel.compatible {n m law box start h steps} (c : @Channel n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) : Prop :=
  ProxyCalibration.inside c.calibration.ageBand (c.probe.age.value z) ∧
  ∃ d : ℝ, |d| ≤ (c.probe.structural : ℝ) ∧
    ∃ s ∈ c.calibration.segments, ProxyCalibration.inside (s.x0,s.x1) (signal c.probe z Y d) ∧
      ∃ v : ℝ, ProxyCalibration.inside c.calibration.readingBand v ∧
        |v - s.value (signal c.probe z Y d)| ≤ (c.calibration.discrepancy : ℝ)

def Channel.originalCompatible {n m law box start h steps} (c : @Channel n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) : Prop :=
  ProxyCalibration.inside c.calibration.ageBand (c.probe.age.value z) ∧
  ∃ d : ℝ, |d| ≤ (c.probe.structural : ℝ) ∧
    ∃ output : ℝ, c.calibration.originalGraph (signal c.probe z Y d) output ∧
      ∃ v : ℝ, ProxyCalibration.inside c.calibration.readingBand v ∧
        |v - output| ≤ (c.calibration.discrepancy : ℝ)

theorem Channel.compatible_iff_original {n m law box start h steps} (c : @Channel n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) : c.compatible z Y ↔ c.originalCompatible z Y := by
  constructor
  · rintro ⟨age, d, hd, fit⟩
    exact ⟨age, d, hd, (ProxyCalibrationOriginals.components_original_reading_iff c.calibration _).mp
      ((ProxyCalibrationOriginals.components_reading_iff c.calibration _).mpr fit)⟩
  · rintro ⟨age, d, hd, fit⟩
    exact ⟨age, d, hd, (ProxyCalibrationOriginals.components_reading_iff c.calibration _).mp
      ((ProxyCalibrationOriginals.components_original_reading_iff c.calibration _).mpr fit)⟩

def World.realizableAt {n} (w : World n) (conditioned : Bool) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) (y : ℝ) : Prop :=
  Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧
    (conditioned = true → ∀ c ∈ w.channels, c.compatible z Y) ∧
    ∃ d : ℝ, |d| ≤ (w.targetProbe.structural : ℝ) ∧ y = signal w.targetProbe z Y d

def World.realizable {n} (w : World n) (conditioned : Bool) (y : ℝ) : Prop :=
  ∃ z Y, w.realizableAt conditioned z Y y

/-- All fitted readings use the same nuisance assignment and the same ODE solution
through the original instrument stages at their respective dated probes. -/
theorem World.realizable_iff_original {n} (w : World n) (conditioned : Bool) (y : ℝ) :
    w.realizable conditioned y ↔ ∃ z Y, Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧
      (conditioned = true → ∀ c ∈ w.channels, c.originalCompatible z Y) ∧
      ∃ d : ℝ, |d| ≤ (w.targetProbe.structural : ℝ) ∧ y = signal w.targetProbe z Y d := by
  simp only [World.realizable, World.realizableAt, Channel.compatible_iff_original]

theorem World.target_radius_nonneg {n} (w : World n) : 0 ≤ w.target.radius := w.targetRadiusNonnegative
theorem Channel.radius_nonneg {n m law box start h steps} (c : @Channel n m law box start h steps) :
    0 ≤ c.response.radius := c.radiusNonnegative

theorem World.in_box {n} (w : World n) (z : Fin n → ℝ) (hz : Fits n w.prior z) : InBox w.box z :=
  CalibratedHistoryOriginals.box_from_prior w.box w.restrictions z hz

private theorem covers_iff (x : ℝ) (bands : List Band) :
    AffineProjection.covers x bands ↔ ∃ b ∈ bands, ProxyCalibration.inside b x := by
  induction bands with
  | nil => simp [AffineProjection.covers]
  | cons a bs ih =>
    simp only [AffineProjection.covers, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨b,hb,hx⟩)
      · exact ⟨a,Or.inl rfl,ha⟩
      · exact ⟨b,Or.inr hb,hx⟩
    · rintro ⟨b,(rfl | hb),hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨b,hb,hx⟩

theorem probe_enclosed {n m law box start h steps} (p : @Probe n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) (hz : InBox box z) (hY : law.Physical h steps z Y) (d : ℝ)
    (hd : |d| ≤ (p.structural : ℝ)) :
    |signal p z Y d - AffineProjection.value n p.response.base p.response.coefficients z| ≤
      (p.response.radius : ℝ) := p.enclosed z Y hz hY d hd

private theorem signal_exact {n m law box start h steps} (p : @Probe n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) (hz : InBox box z) (hY : law.Physical h steps z Y)
    (nonnegative : 0 ≤ p.structural) (zero : p.response.radius = 0) :
    signal p z Y 0 = AffineProjection.value n p.response.base p.response.coefficients z := by
  have hd : |(0 : ℝ)| ≤ (p.structural : ℝ) := by rw [abs_zero]; exact_mod_cast nonnegative
  have bound := probe_enclosed p z Y hz hY 0 hd
  rw [zero, Rat.cast_zero, abs_nonpos_iff] at bound
  exact sub_eq_zero.mp bound

theorem Channel.enclosed {n m law box start h steps} (c : @Channel n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) (hz : InBox box z) (hY : law.Physical h steps z Y)
    (fit : c.compatible z Y) :
    AffineProjection.covers (AffineProjection.value n c.response.base c.response.coefficients z) c.sensor.bands := by
  obtain ⟨_,d,hd,hr⟩ := fit
  have inv := (ProxyCalibrationOriginals.components_reading_iff c.calibration _).mpr hr
  obtain ⟨band,hb,hv⟩ := (covers_iff _ _).mp inv
  change AffineProjection.covers _ (AffineProjection.normalize _)
  rw [AffineProjection.covers_normalize, covers_iff]
  refine ⟨_,List.mem_map.mpr ⟨band,hb,rfl⟩,ProxyCalibration.target_enclosed hv ?_⟩
  rw [abs_sub_comm]
  exact probe_enclosed c.probe z Y hz hY d hd

theorem Channel.exact_fit {n m law box start h steps} (c : @Channel n m law box start h steps)
    (z : Fin n → ℝ) (Y : ℝ → Fin m → ℝ) (hz : InBox box z) (hY : law.Physical h steps z Y)
    (zero : c.response.radius = 0)
    (fit : AffineProjection.covers (AffineProjection.value n c.response.base c.response.coefficients z) c.sensor.bands) :
    c.compatible z Y := by
  have inv : AffineProjection.covers (AffineProjection.value n c.response.base c.response.coefficients z)
      c.calibration.components := by
    simpa [Channel.sensor, AffineProjection.covers_normalize, zero, ProxyCalibration.widen_zero] using fit
  have ha := ContinuousForwardOriginals.affine_age_bounds c.probe.age box z hz
  refine ⟨⟨(by exact_mod_cast c.ageLo : (c.calibration.ageBand.1 : ℝ) ≤
    ((c.probe.age.range n box).1 : ℝ)).trans ha.1,
    ha.2.trans (by exact_mod_cast c.ageHi)⟩,0,?_,?_⟩
  · rw [abs_zero]; exact_mod_cast c.structuralNonnegative
  · rw [signal_exact c.probe z Y hz hY c.structuralNonnegative zero]
    exact (ProxyCalibrationOriginals.components_reading_iff c.calibration _).mp inv

theorem World.enclosed {n} (w : World n) (conditioned : Bool) (tree : CalibratedProjection.Tree)
    (ranges : List Band) (ok : w.project conditioned tree = some ranges) (y : ℝ) :
    w.realizable conditioned y → AffineProjection.covers y ranges := by
  rintro ⟨z,Y,prior,flow,observations,d,hd,rfl⟩
  have hz := w.in_box z prior
  apply (CalibratedProjection.check_iff ok w.target_radius_nonneg _).mpr
  refine ⟨z,⟨prior,?_⟩,probe_enclosed w.targetProbe z Y hz flow d hd⟩
  cases conditioned with
  | false => simp
  | true =>
    intro s hs
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show s ∈ w.channels.map Channel.sensor from hs)
    exact c.enclosed z Y hz flow (observations rfl c hc)

theorem World.exact_range {n} (w : World n) (conditioned : Bool) (tree : CalibratedProjection.Tree)
    (ranges : List Band) (ok : w.project conditioned tree = some ranges) (ex : w.exact = true) (y : ℝ) :
    w.realizable conditioned y ↔ AffineProjection.covers y ranges := by
  refine ⟨w.enclosed conditioned tree ranges ok y, ?_⟩
  intro covers
  have zeros : ((∀ k ∈ List.range w.steps, w.law.defect w.box w.h k = 0) ∧ w.target.radius = 0) ∧
      ∀ c ∈ w.channels, c.response.radius = 0 ∧ c.calibration.discrepancy = 0 := by
    simpa only [World.exact,World.zeroDefect,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] using ex
  obtain ⟨z,⟨prior,measured⟩,value⟩ := (CalibratedProjection.check_iff ok w.target_radius_nonneg y).mp covers
  have hz := w.in_box z prior
  obtain ⟨Y,flow⟩ := w.law.exact_trajectory w.box w.h w.steps z hz w.positiveStep
    (fun k hk => zeros.1.1 k (List.mem_range.mpr hk))
  refine ⟨z,Y,prior,flow,?_,0,?_,?_⟩
  · rintro rfl c hc
    exact c.exact_fit z Y hz flow (zeros.2 c hc).1 (measured c.sensor (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · rw [abs_zero]; exact_mod_cast w.targetStructuralNonnegative
  · rw [zeros.1.2, Rat.cast_zero, abs_nonpos_iff] at value
    exact (sub_eq_zero.mp value).trans (signal_exact w.targetProbe z Y hz flow w.targetStructuralNonnegative zeros.1.2).symm

theorem World.channel_covered {n} (w : World n) (c : Channel w.law w.box w.start w.h w.steps)
    (tree : CalibratedProjection.Tree) (enclosure domain : Band)
    (hp : CalibratedProjection.check n w.prior c.response.base c.response.coefficients
      c.response.radius [] tree = some [enclosure])
    (hk : CalibratedHistoryOriginals.curveDomain? c.calibration.knots = some domain)
    (hl : domain.1 ≤ enclosure.1) (hu : enclosure.2 ≤ domain.2)
    (z : Fin n → ℝ) (Y : ℝ → Fin w.states.length → ℝ) (prior : Fits n w.prior z)
    (flow : w.law.Physical w.h w.steps z Y) (d : ℝ) (hd : |d| ≤ (c.probe.structural : ℝ)) :
    ∃ s ∈ c.calibration.segments, ProxyCalibration.inside (s.x0,s.x1) (signal c.probe z Y d) := by
  have nominal : CalibratedProjection.possible n w.prior c.response.base c.response.coefficients c.response.radius
      [] (signal c.probe z Y d) := ⟨z,⟨prior,by simp⟩,probe_enclosed c.probe z Y (w.in_box z prior) flow d hd⟩
  have covered := (CalibratedProjection.check_iff hp c.radius_nonneg _).mpr nominal
  have inside : AffineProjection.inside (signal c.probe z Y d) enclosure := by
    simpa [AffineProjection.covers] using covered
  apply CalibratedHistoryOriginals.domain_covered c.calibration domain _ hk
  exact ⟨(by exact_mod_cast hl : (domain.1 : ℝ) ≤ (enclosure.1 : ℝ)).trans inside.1,
         inside.2.trans (by exact_mod_cast hu)⟩

#print axioms probe_enclosed
#print axioms World.enclosed
#print axioms World.exact_range
#print axioms World.channel_covered
#print axioms World.realizable_iff_original
end SciCert.UQ.CoupledHistoryOriginals
