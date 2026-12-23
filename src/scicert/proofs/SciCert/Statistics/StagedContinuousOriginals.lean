import SciCert.Statistics.StagedContinuousBounds

/-! Original stage laws for the staged finite-world measurement profile.
The host authenticates byte identities. The decoder derives every boundary
state and evaluates all feedback terms from its simultaneous incoming state. -/
namespace SciCert.Statistics.StagedContinuousOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open AffineMeasurementOriginals (label? Document)
open AffineFeasibility (entry)
open ContinuousForwardOriginals (Form form?)
open scoped BigOperators

private def rq := rational? 256

def constant (n : Nat) (b : ℚ) : Form :=
  ⟨b, List.ofFn fun _ : Fin n => 0⟩

def addScaled (n : Nat) (base : Form) (factor : ℚ) (term : Form) : Form :=
  ⟨base.base + factor * term.base,
    List.ofFn fun j : Fin n => entry base.coefficients j + factor * entry term.coefficients j⟩

theorem value_constant {n : Nat} (b : ℚ) (x : Fin n → ℝ) :
    (constant n b).value x = b := by
  simp [Form.value, constant, entry]

theorem value_addScaled {n : Nat} (base : Form) (factor : ℚ) (term : Form) (x : Fin n → ℝ) :
    (addScaled n base factor term).value x = base.value x + (factor : ℝ) * term.value x := by
  simp only [Form.value, addScaled, entry, List.getElem?_ofFn, Fin.isLt, dite_true,
    Option.getD_some, Rat.cast_add, Rat.cast_mul]
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

structure State where
  type : Measures.Ty
  support : String
  initial : Form
  deriving DecidableEq

structure Segment where
  incoming : State
  forcing : Form
  feedback : List (String × ℚ)
  rate : Form
  curvature : ℚ
  deriving DecidableEq

def Segment.advance (n : Nat) (s : Segment) (duration : ℚ) : State :=
  { s.incoming with initial :=
      addScaled n (addScaled n s.incoming.initial duration s.rate)
        1 (constant n (s.curvature * duration^2)) }

theorem advance_value {n : Nat} (s : Segment) (start finish : ℚ) (x : Fin n → ℝ) :
    (s.advance n (finish - start)).initial.value x =
      StagedContinuousBounds.stageState (s.incoming.initial.value x) (s.rate.value x)
        s.curvature start finish := by
  simp only [Segment.advance, value_addScaled, value_constant, StagedContinuousBounds.stageState,
    Rat.cast_one, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, one_mul] <;> ring

structure Stage where
  name : String
  start : ℚ
  finish : ℚ
  segments : List (String × Segment)
  deriving DecidableEq

def Stage.incoming (stage : Stage) : List (String × State) :=
  stage.segments.map (fun (name, segment) => (name, segment.incoming))

def Stage.outgoing (n : Nat) (stage : Stage) : List (String × State) :=
  stage.segments.map (fun (name, segment) => (name, segment.advance n (stage.finish - stage.start)))

def StateChain (n : Nat) (incoming : List (String × State)) : List Stage → Prop
  | [] => True
  | stage :: rest => stage.incoming = incoming ∧ StateChain n (stage.outgoing n) rest

instance (n : Nat) (incoming : List (String × State)) (stages : List Stage) :
    Decidable (StateChain n incoming stages) := by
  induction stages generalizing incoming with
  | nil =>
    change Decidable True
    infer_instance
  | cons stage rest ih =>
    change Decidable (stage.incoming = incoming ∧ StateChain n (stage.outgoing n) rest)
    letI := ih (stage.outgoing n)
    infer_instance

def ClockChain (start finish : ℚ) : List Stage → Prop
  | [] => start = finish
  | stage :: rest =>
    start = stage.start ∧ stage.start < stage.finish ∧ ClockChain stage.finish finish rest

instance (start finish : ℚ) (stages : List Stage) : Decidable (ClockChain start finish stages) := by
  induction stages generalizing start with
  | nil =>
    change Decidable (start = finish)
    infer_instance
  | cons stage rest ih =>
    change Decidable (start = stage.start ∧ stage.start < stage.finish ∧
      ClockChain stage.finish finish rest)
    letI := ih stage.finish
    infer_instance

structure Trajectory where
  datum : String
  dimension : Nat
  initial : List (String × State)
  start : ℚ
  finish : ℚ
  stages : List Stage
  clockChain : ClockChain start finish stages
  stateChain : StateChain dimension initial stages
  nonempty : stages ≠ []

private noncomputable def realStageBounds (s : Stage) : ℝ × ℝ := (s.start, s.finish)

private theorem clockChain_real {start finish : ℚ} {stages : List Stage}
    (h : ClockChain start finish stages) :
    StagedContinuousBounds.Contiguous start finish (stages.map realStageBounds) := by
  induction stages generalizing start with
  | nil =>
    change start = finish at h
    change (start : ℝ) = finish
    exact_mod_cast h
  | cons stage rest ih =>
    change start = stage.start ∧ stage.start < stage.finish ∧ ClockChain stage.finish finish rest at h
    change (start : ℝ) = (stage.start : ℝ) ∧ (stage.start : ℝ) ≤ (stage.finish : ℝ) ∧
      StagedContinuousBounds.Contiguous stage.finish finish (rest.map realStageBounds)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1.le, ih h.2.2⟩

theorem stage_covers (trajectory : Trajectory) (age : ℝ)
    (lower : (trajectory.start : ℝ) ≤ age) (upper : age ≤ (trajectory.finish : ℝ)) :
    ∃ stage ∈ trajectory.stages, (stage.start : ℝ) ≤ age ∧ age ≤ (stage.finish : ℝ) := by
  have nonempty : trajectory.stages.map realStageBounds ≠ [] := by
    cases roster : trajectory.stages with
    | nil => exact False.elim (trajectory.nonempty roster)
    | cons stage rest => simp
  obtain ⟨range, member, lo, hi⟩ := StagedContinuousBounds.closed_stage_cover
    (clockChain_real trajectory.clockChain) nonempty lower upper
  obtain ⟨stage, enrolled, rfl⟩ := List.mem_map.mp member
  exact ⟨stage, enrolled, lo, hi⟩

private inductive Profile where
  | scalar
  | affine
  | coupled
  deriving DecidableEq

private def profile? : Value → Option Profile
  | .string "scicert-staged-continuous-affine-dynamics/1" => some .scalar
  | .string "scicert-staged-continuous-affine-dynamics/2" => some .affine
  | .string "scicert-staged-continuous-affine-dynamics/3" => some .coupled
  | _ => none

private def coefficientFields? (dimension applied : SciCert.Dimension) (raw : Value) : Option Value := do
  let fields ← object? ["value", "dimension"] raw
  let d ← MeasureSource.dimension? (← field? fields "dimension")
  guard (d.product applied = dimension)
  field? fields "value"

private def rate? (profile : Profile) (axes : List String) (ty : Measures.Ty) (raw : Value) : Option Form := do
  let coefficient ← coefficientFields? ty.dimension { time := 1 } raw
  match profile with
  | .scalar => return constant axes.length (← rq coefficient)
  | .affine | .coupled => form? axes coefficient

private def stateFields? (names : List String) : Value → Option (List (String × Value))
  | .object fields => do
    guard ((fields.map Prod.fst).Nodup ∧ fields.all (fun row => names.contains row.1))
    return fields
  | _ => none

private def segment? (profile : Profile) (axes : List String) (incoming : List (String × State))
    (rates curvatures feedback : List (String × Value)) (name : String) (state : State) : Option Segment := do
  let forcing ← rate? profile axes state.type (← field? rates name)
  let curvature ← rq (← coefficientFields? state.type.dimension { time := 2 } (← field? curvatures name))
  let terms ← match feedback.lookup name with
    | none => some []
    | some raw => stateFields? (incoming.map Prod.fst) raw
  let contributions ← terms.mapM fun (source, raw) => do
    let upstream ← incoming.lookup source
    let dimension := upstream.type.dimension.product { time := 1 }
    let factor ← rq (← coefficientFields? state.type.dimension dimension raw)
    return (source, factor, upstream.initial)
  let rate := contributions.foldl (fun acc (_, factor, initial) =>
    addScaled axes.length acc factor initial) forcing
  return ⟨state, forcing, contributions.map (fun (source, factor, _) => (source, factor)), rate, curvature⟩

private def stage? (profile : Profile) (axes : List String) (incoming : List (String × State))
    (start : ℚ) (raw : Value) : Option Stage := do
  let keys := ["id", "end", "rate", "curvature"]
  let fields ← object? (if profile = .coupled then "feedback" :: keys else keys) raw
  let name ← label? (← field? fields "id")
  let finish ← rq (← field? fields "end")
  guard (start < finish)
  let names := incoming.map Prod.fst
  let rates ← object? names (← field? fields "rate")
  let curvatures ← object? names (← field? fields "curvature")
  let feedback ← if profile = .coupled then do
    stateFields? names (← field? fields "feedback")
  else some []
  let segments ← incoming.mapM fun (id, state) => do
    return (id, ← segment? profile axes incoming rates curvatures feedback id state)
  return ⟨name, start, finish, segments⟩

private def readStages (profile : Profile) (axes : List String) :
    List (String × State) → ℚ → List Value → Option (ℚ × List Stage)
  | _, start, [] => some (start, [])
  | incoming, start, raw :: rest => do
    let next ← stage? profile axes incoming start raw
    let (finish, stages) ← readStages profile axes (next.outgoing axes.length) next.finish rest
    return (finish, next :: stages)

def readTrajectory (axes : List String) (raw : Value) : Option Trajectory := do
  let fields ← object? ["format", "states", "supports", "time_unit", "time_datum", "start",
    "initial", "stages"] raw
  let profile ← profile? (← field? fields "format")
  literal? "s" (← field? fields "time_unit")
  let .string datum ← field? fields "time_datum" | none
  guard (Measures.digestSyntax datum)
  let start ← rq (← field? fields "start")
  let .object units ← field? fields "states" | none
  let names := units.map Prod.fst
  guard (1 ≤ names.length ∧ names.length ≤ 64 ∧ names.Nodup)
  let supports ← object? names (← field? fields "supports")
  let initials ← object? names (← field? fields "initial")
  let initial ← units.mapM fun (id, rawUnit) => do
    let _ ← label? (.string id)
    let u ← MeasureSource.unit? 256 rawUnit
    guard (u.type = .difference u.type.dimension ∧ u.scale = 1 ∧ u.offset = 0)
    let support ← label? (← field? supports id)
    let state ← form? axes (← field? initials id)
    return (id, State.mk u.type support state)
  let .array laws ← field? fields "stages" | none
  guard (1 ≤ laws.length ∧ laws.length ≤ 64)
  let (finish, stages) ← readStages profile axes initial start laws
  guard ((stages.map Stage.name).Nodup)
  if valid : ClockChain start finish stages ∧ StateChain axes.length initial stages ∧ stages ≠ [] then
    return ⟨datum, axes.length, initial, start, finish, stages, valid.1, valid.2.1, valid.2.2⟩
  else none

structure Probe where
  state : String
  age : Form
  calibration : Form
  structuralError : ℚ
  deriving DecidableEq

def readProbe (axes : List String) (trajectory : Trajectory) (type : Measures.Ty)
    (measured : Bool) (raw : Value) : Option Probe := do
  let fields := ["state", "support", "time_datum", "age", "structural_error"]
  let f ← object? (if measured then "calibration" :: fields else fields) raw
  let name ← label? (← field? f "state")
  let state ← trajectory.initial.lookup name
  guard (state.type = type)
  literal? state.support (← field? f "support")
  literal? trajectory.datum (← field? f "time_datum")
  let age ← form? axes (← field? f "age")
  let calibration ← if measured then form? axes (← field? f "calibration") else some (constant axes.length 0)
  let structural ← rq (← field? f "structural_error")
  guard (0 ≤ structural)
  return ⟨name, age, calibration, structural⟩

def decodeTrajectory (axes : List String) (bytes : List UInt8) : Option Trajectory :=
  decodeBytes (readTrajectory axes) bytes {}

theorem decodeTrajectory_sound {axes bytes result}
    (accepted : decodeTrajectory axes bytes = some result) :
    ∃ raw, Document bytes raw ∧ readTrajectory axes raw = some result := by
  obtain ⟨raw, doc, admissible, decoded⟩ := decodeBytes_sound accepted
  exact ⟨raw, ⟨doc, admissible⟩, decoded⟩

#print axioms advance_value
#print axioms stage_covers
#print axioms decodeTrajectory_sound
end SciCert.Statistics.StagedContinuousOriginals
