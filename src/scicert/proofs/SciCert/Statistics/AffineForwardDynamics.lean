import SciCert.Scientific.MeasureSource
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits

/-! Exact, scheduled affine state dynamics. A state is a row of coefficients
against the common vector (1,z). The lower block of every transition preserves
these coordinates. One stage uses a fixed transfer and per-step increment. -/
namespace SciCert.Statistics.AffineForwardDynamics
open SciCert.Scientific SciCert.Wire SciCert.Wire.Fields

abbrev Table := List (List ℚ)
abbrev Response := Measures.Ty × ℚ × List ℚ

def entry (a : Table) (i j : Nat) := (a.getD i []).getD j 0
def table {n m : Nat} (f : Fin n → Fin m → ℚ) : Table := List.ofFn fun i => List.ofFn (f i)
def realTable (n m : Nat) (a : Table) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => (entry a i j : ℝ)

def identity (n : Nat) : Table :=
  table (fun (i j : Fin n) => if i = j then 1 else 0)

def multiply (n m k : Nat) (a b : Table) : Table :=
  table fun (i : Fin n) (j : Fin k) =>
    (List.ofFn fun l : Fin m => entry a i l * entry b l j).sum

private theorem entry_table {n m} (f : Fin n → Fin m → ℚ) (i : Fin n) (j : Fin m) :
    entry (table f) i j = f i j := by
  simp [entry, table, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

theorem identity_real (n : Nat) : realTable n n (identity n) = 1 := by
  ext i j
  simp only [realTable, Matrix.of_apply, identity, entry_table, Matrix.one_apply]
  split <;> simp

theorem multiply_real (n m k : Nat) (a b : Table) :
    realTable n k (multiply n m k a b) = realTable n m a * realTable m k b := by
  ext i j
  simp [realTable, multiply, entry_table, Matrix.mul_apply, Fin.sum_ofFn]

private def powerBits (n : Nat) (a : Table) : List Bool → Table
  | [] => identity n
  | bit :: bs =>
    let half := powerBits n a bs
    let squared := multiply n n n half half
    if bit then multiply n n n squared a else squared

/-- Structural binary digits. The fuel counts as an upper bound on the number
    of divisions; evaluation stops immediately when the quotient is zero. -/
private def kernelBits : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, count => if count = 0 then [] else (count % 2 == 1) :: kernelBits fuel (count / 2)

private theorem kernelBits_eq (fuel count : Nat) (h : count ≤ fuel) : kernelBits fuel count = count.bits := by
  induction fuel generalizing count with
  | zero => have : count = 0 := by omega
            simp [this, kernelBits]
  | succ fuel ih =>
    by_cases hz : count = 0
    · simp [hz, kernelBits]
    simp only [kernelBits, if_neg hz, ih _ (by omega : count / 2 ≤ fuel)]
    by_cases odd : count % 2 = 1
    · have eq : count = 2 * (count / 2) + 1 := by omega
      rw [eq, Nat.bit1_bits, ← eq]
      simp [odd]
    · have eq : count = 2 * (count / 2) := by omega
      have nz : count / 2 ≠ 0 := by omega
      rw [eq, Nat.bit0_bits _ nz, ← eq]
      simp [odd]

def power (n : Nat) (a : Table) (count : Nat) := powerBits n a (kernelBits count count)

theorem power_real (n : Nat) (a : Table) (count : Nat) :
    realTable n n (power n a count) = realTable n n a ^ count := by
  unfold power
  simp only [kernelBits_eq _ _ (Nat.le_refl _)]
  induction count using Nat.binaryRec' with
  | zero => simp [powerBits, identity_real]
  | bit b k h ih =>
    rw [Nat.bits_append_bit k b h]
    cases b <;> simp [powerBits, multiply_real, ih, Nat.bit_val, two_mul, pow_add, mul_assoc]

/-- Applying a powered stage to any real shared input gives the same value as
    its simultaneous state update applied once at every scheduled knot. -/
theorem repeated_step (n k : Nat) (a initial : Table) (t : Nat) (z : Fin k → ℝ) :
    (realTable n k (multiply n n k (power n a t) initial)).mulVec z =
    (fun x => (realTable n n a).mulVec x)^[t] ((realTable n k initial).mulVec z) := by
  rw [multiply_real, power_real, ← Matrix.mulVec_mulVec]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']

private def named (s : String) : Bool :=
  !s.isEmpty && s.length ≤ 160 && s.toList.head? != some ' ' && s.toList.getLast? != some ' '

private def label? : Value → Option String
  | .string s => if named s then some s else none
  | _ => none

private def insertName (s : String) : List String → List String
  | [] => [s]
  | t :: rest => if s < t then s :: t :: rest else t :: insertName s rest

private def names (v : Value) : Option (List String) := do
  let .object f := v | none
  let ks := (f.map Prod.fst).foldr insertName []
  guard (!ks.isEmpty && ks.length ≤ 64 && ks.all named && decide ks.Nodup)
  return ks

private def rq := rational? 256
private def affine (axes : List String) (v : Value) : Option (List ℚ) := do
  let f ← object? ["constant","coefficients"] v
  let c ← rq (← field? f "constant")
  let .object coeffs ← field? f "coefficients" | none
  guard (coeffs.all fun p => axes.contains p.1)
  let terms ← axes.mapM fun s => match coeffs.lookup s with
    | some v => rq v
    | none => some 0
  return c :: terms

structure Stage where
  step : ℚ
  count : Nat
  transition : Table

private structure Model where
  states : List String
  types : List Measures.Ty
  supports : List String
  start : ℚ
  timeDatum : String
  initial : Table
  stages : List Stage

private def stage? (states axes : List String) (types : List Measures.Ty) (v : Value) : Option Stage := do
  let f ← object? ["step","count","transition","increment"] v
  let h ← rq (← field? f "step")
  let .integer c ← field? f "count" | none
  guard (h > 0 ∧ 0 < c ∧ c < 2^63)
  let transfers ← object? states (← field? f "transition")
  let inc ← object? states (← field? f "increment")
  let rows ← (states.zip types).mapM fun (dest,ty) => do
    let .object row ← field? transfers dest | none
    guard (row.all fun p => states.contains p.1)
    let coeffs ← (states.zip types).mapM fun (src, sty) => do
      match row.lookup src with
      | none => return (0 : ℚ)
      | some term =>
        let t ← object? ["value","dimension"] term
        let d ← MeasureSource.dimension? (← field? t "dimension")
        guard (d.product sty.dimension = ty.dimension)
        rq (← field? t "value")
    return coeffs ++ (← affine axes (← field? inc dest))
  let lower := (identity (axes.length + 1)).map (fun xs => List.replicate states.length 0 ++ xs)
  return ⟨h, c.toNat, rows ++ lower⟩

private def model? (axes : List String) (v : Value) : Option Model := do
  let f ← object? ["format","states","supports","time_unit","time_datum","start","initial","stages"] v
  literal? "scicert-affine-dynamics/1" (← field? f "format")
  literal? "s" (← field? f "time_unit")
  let .string datum ← field? f "time_datum" | none
  guard (Measures.digestSyntax datum)
  let start ← rq (← field? f "start")
  let vs ← field? f "states"
  let states ← names vs
  let units ← object? states vs
  let types ← states.mapM fun s => do
    let u ← MeasureSource.unit? 256 (← field? units s)
    guard (u.type = Measures.Ty.difference u.type.dimension ∧ u.scale = 1 ∧ u.offset = 0)
    return u.type
  let su ← object? states (← field? f "supports")
  let supports ← states.mapM fun s => do label? (← field? su s)
  let ins ← object? states (← field? f "initial")
  let init ← states.mapM fun s => do affine axes (← field? ins s)
  let stages ← array? (stage? states axes types) (← field? f "stages")
  guard (!stages.isEmpty)
  return ⟨states, types, supports, start, datum, init ++ identity (axes.length + 1), stages⟩

/-- Compute the exact number of time ticks needed from this stage, its end,
and whether the probe lies in the stage. Reject times between ticks. -/
def scheduledPrefix (stage : Stage) (start time : ℚ) : Option (Nat × ℚ × Bool) := do
  guard (start ≤ time)
  let finish := start + stage.step * stage.count
  let span := if time ≤ finish then time - start else finish - start
  let ticks := span / stage.step
  guard (ticks.den = 1 ∧ 0 ≤ ticks)
  return (ticks.num.toNat, finish, decide (time ≤ finish))

/-- An accepted prefix lands exactly on the physical clock and never takes more
steps than this stage contains. -/
theorem scheduledPrefix_clock {s : Stage} {start time finish : ℚ} {ticks : Nat} {doneHere : Bool}
    (stepPos : 0 < s.step) (h : scheduledPrefix s start time = some (ticks,finish,doneHere)) :
    finish = start + s.step * s.count ∧ ticks ≤ s.count ∧
    (if doneHere then time else finish) = start + s.step * ticks ∧
    (doneHere = true ↔ time ≤ finish) := by
  let stop := start + s.step * s.count
  let elapsed := (if time ≤ stop then time - start else stop - start)
  let k := elapsed / s.step
  change (do guard (start ≤ time); guard (k.den = 1 ∧ 0 ≤ k);
             pure (k.num.toNat, stop, decide (time ≤ stop))) = some (ticks,finish,doneHere) at h
  by_cases hstart : start ≤ time <;> simp [hstart] at h
  by_cases whole : k.den = 1 ∧ 0 ≤ k <;> simp [whole] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  have eqInt : (k.num : ℚ) = k := Rat.coe_int_num_of_den_eq_one whole.1
  have nonneg : 0 ≤ k.num := by exact_mod_cast (show (0 : ℚ) ≤ (k.num : ℚ) by rw [eqInt]; exact whole.2)
  have repr : (k.num.toNat : ℚ) = k := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, eqInt]
  have distance : s.step * (k.num.toNat : ℚ) = elapsed := by
    rw [repr]; dsimp [k]; field_simp
  have cap : elapsed ≤ s.step * s.count := by
    dsimp [elapsed, stop]
    split <;> linarith
  have ticksBound : k.num.toNat ≤ s.count := by
    exact_mod_cast (le_of_mul_le_mul_left (distance.trans_le cap) stepPos)
  refine ⟨rfl, ticksBound, ?_, by simp⟩
  by_cases within : time ≤ stop <;> simp [within, distance, elapsed]

def afterSteps (n k : Nat) (a init : Table) : Nat → Table
  | 0 => init
  | t + 1 => multiply n n k (power n a (t + 1)) init

theorem afterSteps_real (n k : Nat) (a init : Table) (t : Nat) (z : Fin k → ℝ) :
    (realTable n k (afterSteps n k a init t)).mulVec z =
    (fun x => (realTable n n a).mulVec x)^[t] ((realTable n k init).mulVec z) := by
  cases t with
  | zero => rfl
  | succ t => exact repeated_step n k a init (t+1) z

def atKnot (n k : Nat) (time : ℚ) : List Stage → ℚ → Table → Option Table
  | [], start, init => if time = start then some init else none
  | stage :: rest, start, init => do
    let (ticks, finish, doneHere) ← scheduledPrefix stage start time
    let state := afterSteps n k stage.transition init ticks
    if doneHere then return state else atKnot n k time rest finish state

/-- The physical trajectory uses individual simultaneous state updates at each
tick. It is independent of how the evaluator powers the response matrices. -/
noncomputable def trajectory (n : Nat) (time : ℚ) :
    List Stage → ℚ → (Fin n → ℝ) → Option (Fin n → ℝ)
  | [], start, x => if time = start then some x else none
  | stage :: rest, start, x => do
    let (ticks, finish, doneHere) ← scheduledPrefix stage start time
    let state := (fun y => (realTable n n stage.transition).mulVec y)^[ticks] x
    if doneHere then return state else trajectory n time rest finish state

/-- The exact response returned by the executable evaluator is the scheduled
trajectory for every real choice of shared coordinates, across all stages. -/
theorem atKnot_real (n k : Nat) (time : ℚ) (stages : List Stage) (start : ℚ)
    (init : Table) (z : Fin k → ℝ) :
    ((atKnot n k time stages start init).map (fun x => (realTable n k x).mulVec z)) =
    trajectory n time stages start ((realTable n k init).mulVec z) := by
  induction stages generalizing start init with
  | nil => by_cases h : time = start <;> simp [atKnot, trajectory, h]
  | cons stage stages ih =>
    cases h : scheduledPrefix stage start time with
    | none => simp [atKnot, trajectory, h]
    | some p =>
      rcases p with ⟨ticks,finish,doneHere⟩
      cases doneHere <;> simp [atKnot, trajectory, h, ih, afterSteps_real]

def evaluate (model : Value) (axes : List String) (probes : List Value) : Option (List Response) := do
  guard (!probes.isEmpty && axes.length ≤ 64 && decide axes.Nodup && axes.all named)
  let m ← model? axes model
  let k := axes.length + 1
  probes.mapM fun probe => do
    let f ← object? ["state","time","time_datum","support"] probe
    let s ← label? (← field? f "state")
    let i := m.states.idxOf s
    let ty ← m.types[i]?
    literal? (← m.supports[i]?) (← field? f "support")
    literal? m.timeDatum (← field? f "time_datum")
    let state ← atKnot (m.states.length + k) k (← rq (← field? f "time")) m.stages m.start m.initial
    let row ← state[i]?
    let c :: coeffs := row | none
    return (ty, c, coeffs)

#print axioms multiply_real
#print axioms power_real
#print axioms repeated_step
#print axioms scheduledPrefix_clock
#print axioms atKnot_real
end SciCert.Statistics.AffineForwardDynamics
