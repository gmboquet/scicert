import SciCert.Wire.Fields
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace SciCert.E2EDiffusionMean
open SciCert.Wire SciCert.Wire.Fields Set

structure Model where
  kMin : ℚ
  kMax : ℚ
  aMin : ℚ
  aMax : ℚ
  initialLeft : ℚ
  initialRight : ℚ
  deriving DecidableEq, Repr

structure Request where
  time : ℚ
  radius : ℚ
  deriving DecidableEq, Repr

structure Witness where
  k : ℚ
  a : ℚ
  step : ℚ
  states : List (ℚ × ℚ)
  mean : ℚ
  deriving DecidableEq, Repr

def q? := rational? 128

def pair? : Value → Option (ℚ × ℚ)
  | .array [x,y] => do return (← q? x, ← q? y)
  | _ => none

def prior? (v : Value) : Option (ℚ × ℚ) := do
  let f ← object? ["law","lower","upper"] v
  literal? "uniform" (← field? f "law")
  return (← q? (← field? f "lower"), ← q? (← field? f "upper"))

def strings? (expected : List String) : Value → Option Unit
  | .array values => do
    let actual ← values.mapM (fun v => match v with | .string s => some s | _ => none)
    guard (actual == expected)
  | _ => none

/-- The mathematical interpretation is admitted only for these exact equation,
forcing sign, state order, output function, units and prior declarations. -/
def decodeModel (v : Value) : Option Model := do
  let f ← object? ["diffusivity_prior","equations","fem_requirement","forcing_law",
    "initial_state","qoi","qoi_unit","states"] v
  let k ← prior? (← field? f "diffusivity_prior")
  strings? ["du_left/dt = diffusivity * (u_right - u_left) + forcing_left(t)",
    "du_right/dt = diffusivity * (u_left - u_right) + forcing_right(t)"] (← field? f "equations")
  literal? "Two spatial cells with piecewise-linear elements and independently checked QoI transfer; not supplied by the affine wiring slice." (← field? f "fem_requirement")
  strings? ["u_left","u_right"] (← field? f "states")
  literal? "q(t) = (u_left(t) + u_right(t)) / 2" (← field? f "qoi")
  literal? "normalized_temperature" (← field? f "qoi_unit")
  let forcing ← object? ["amplitude_prior","family","left","right","shared_error_groups"] (← field? f "forcing_law")
  literal? "independent_affine_continuous_forcing" (← field? forcing "family")
  literal? "forcing_left(t) = forcing_amplitude * t" (← field? forcing "left")
  literal? "forcing_right(t) = -forcing_amplitude * t" (← field? forcing "right")
  strings? ["diffusion-forcing-amplitude"] (← field? forcing "shared_error_groups")
  let a ← prior? (← field? forcing "amplitude_prior")
  let ic ← object? ["u_left","u_right"] (← field? f "initial_state")
  return ⟨k.1,k.2,a.1,a.2,← q? (← field? ic "u_left"),← q? (← field? ic "u_right")⟩

def decodeProtocolModel (protocol : Value) : Option Model := do
  let .object fields := protocol | none
  let .object models ← field? fields "model" | none
  decodeModel (← field? models "diffusion")

def decodeRequest (v : Value) : Option Request := do
  let f ← object? ["format","target","unit","time","maximum_absolute_error"] v
  literal? "scicert-e2e-diffusion-mean-request/1" (← field? f "format")
  literal? "diffusion_qoi" (← field? f "target")
  literal? "normalized_temperature" (← field? f "unit")
  return ⟨← q? (← field? f "time"), ← q? (← field? f "maximum_absolute_error")⟩

def decodeWitness (v : Value) : Option Witness := do
  let f ← object? ["format","diffusivity","amplitude","step","states","reported_mean"] v
  literal? "scicert-e2e-diffusion-euler-witness/1" (← field? f "format")
  return ⟨← q? (← field? f "diffusivity"), ← q? (← field? f "amplitude"),
    ← q? (← field? f "step"), ← array? pair? (← field? f "states"), ← q? (← field? f "reported_mean")⟩

def step (k a h t : ℚ) (s : ℚ × ℚ) : ℚ × ℚ :=
  (s.1 + h*(k*(s.2-s.1) + a*t), s.2 + h*(k*(s.1-s.2) - a*t))

def trace (k a h : ℚ) : Nat → ℚ → (ℚ × ℚ) → List (ℚ × ℚ)
  | 0, _, s => [s]
  | n+1, t, s => s :: trace k a h n (t+h) (step k a h t s)

def valid (m : Model) (r : Request) (w : Witness) : Bool :=
  decide (m.kMin ≤ w.k ∧ w.k ≤ m.kMax ∧ m.aMin ≤ w.a ∧ w.a ≤ m.aMax ∧
    0 < w.step ∧ 4*w.step = r.time ∧ 0 ≤ r.radius) &&
  (w.states == trace w.k w.a w.step 4 0 (m.initialLeft,m.initialRight)) &&
  (match w.states.getLast? with
   | some (x,y) => decide ((x+y)/2 = w.mean)
   | none => false) &&
  decide (|(m.initialLeft + m.initialRight)/2 - w.mean| ≤ r.radius)

/-- Any classical solution on the closed time interval has a conserved sum.
Only right-hand derivatives before the end time and continuity at the endpoints
are required. This statement does not assume that a solution is unique. -/
theorem conserved (left right : ℝ → ℝ) (k a T : ℝ)
    (hcL : ContinuousOn left (Icc 0 T)) (hcR : ContinuousOn right (Icc 0 T))
    (hdL : ∀ t ∈ Ico 0 T, HasDerivWithinAt left (k*(right t-left t)+a*t) (Ici t) t)
    (hdR : ∀ t ∈ Ico 0 T, HasDerivWithinAt right (k*(left t-right t)-a*t) (Ici t) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) : left t + right t = left 0 + right 0 := by
  apply constant_of_has_deriv_right_zero (hcL.add hcR) _ t ht
  intro x hx
  convert (hdL x hx).add (hdR x hx) using 1 <;> ring

/-- The reported point is the mean throughout the interval for every choice
of diffusivity and forcing amplitude and every classical solution. -/
def ExactMean (m : Model) (point : ℚ) : Prop :=
  ∀ (left right : ℝ → ℝ) (k a T : ℝ), left 0 = m.initialLeft → right 0 = m.initialRight →
    ContinuousOn left (Icc 0 T) → ContinuousOn right (Icc 0 T) →
    (∀ t ∈ Ico 0 T, HasDerivWithinAt left (k*(right t-left t)+a*t) (Ici t) t) →
    (∀ t ∈ Ico 0 T, HasDerivWithinAt right (k*(left t-right t)-a*t) (Ici t) t) →
    ∀ t ∈ Icc 0 T, (left t + right t)/2 = (point : ℝ)

/-- One solution of the registered diffusion equations on the requested horizon. -/
structure SolutionOn (m : Model) (horizon : ℝ) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  diffusivity : ℝ
  amplitude : ℝ
  leftInitial : left 0 = m.initialLeft
  rightInitial : right 0 = m.initialRight
  leftContinuous : ContinuousOn left (Icc 0 horizon)
  rightContinuous : ContinuousOn right (Icc 0 horizon)
  leftLaw : ∀ t ∈ Ico 0 horizon,
    HasDerivWithinAt left (diffusivity * (right t - left t) + amplitude * t) (Ici t) t
  rightLaw : ∀ t ∈ Ico 0 horizon,
    HasDerivWithinAt right (diffusivity * (left t - right t) - amplitude * t) (Ici t) t

theorem SolutionOn.mean_eq {m : Model} {horizon : ℝ} {point : ℚ}
    (solution : SolutionOn m horizon) (mean : ExactMean m point) {t : ℝ} (inside : t ∈ Icc 0 horizon) :
    (solution.left t + solution.right t) / 2 = (point : ℝ) :=
  mean solution.left solution.right solution.diffusivity solution.amplitude horizon
    solution.leftInitial solution.rightInitial solution.leftContinuous solution.rightContinuous
    solution.leftLaw solution.rightLaw t inside

#print axioms SolutionOn.mean_eq

/-- Closed-form response from the given initial value at nonzero rate. -/
noncomputable def affineDriven (rate offset slope initial t : ℝ) : ℝ :=
  let ramp := slope / rate
  let shift := (offset - ramp) / rate
  (initial - shift) * Real.exp (-rate * t) + ramp * t + shift

theorem affineDriven_zero (rate offset slope initial : ℝ) : affineDriven rate offset slope initial 0 = initial := by
  simp [affineDriven] <;> ring

theorem hasDerivAt_affineDriven (rate offset slope initial t : ℝ) (nonzero : rate ≠ 0) :
    HasDerivAt (affineDriven rate offset slope initial)
      (-rate * affineDriven rate offset slope initial t + (offset + slope * t)) t := by
  have decay := ((hasDerivAt_id t).const_mul (-rate)).exp
  have linear := (hasDerivAt_id t).const_mul (slope / rate)
  have total := ((decay.const_mul (initial - (offset - slope / rate) / rate)).add linear).add_const
    ((offset - slope / rate) / rate)
  convert total using 1 <;> dsimp [affineDriven] <;> field_simp [nonzero] <;> ring

noncomputable def SolutionOn.ofCoefficients (m : Model) (horizon k a : ℝ) (nonzero : k ≠ 0) :
    SolutionOn m horizon := by
  let center : ℝ := ((m.initialLeft : ℝ) + (m.initialRight : ℝ)) / 2
  let initial : ℝ := ((m.initialLeft : ℝ) - (m.initialRight : ℝ)) / 2
  let contrast := affineDriven (2 * k) 0 a initial
  let left := fun t => center + contrast t
  let right := fun t => center - contrast t
  have rateNonzero : 2 * k ≠ 0 := mul_ne_zero (by norm_num) nonzero
  have derivative (t : ℝ) : HasDerivAt contrast (-(2 * k) * contrast t + a * t) t := by
    simpa only [contrast, zero_add] using hasDerivAt_affineDriven (2 * k) 0 a initial t rateNonzero
  have leftDeriv (t : ℝ) : HasDerivAt left (k * (right t - left t) + a * t) t := by
    convert (hasDerivAt_const t center).add (derivative t) using 1 <;> dsimp [left, right] <;> ring
  have rightDeriv (t : ℝ) : HasDerivAt right (k * (left t - right t) - a * t) t := by
    convert (hasDerivAt_const t center).sub (derivative t) using 1 <;> dsimp [left, right] <;> ring
  refine ⟨left, right, k, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [left, contrast, affineDriven_zero, center, initial] <;> ring
  · simp only [right, contrast, affineDriven_zero, center, initial] <;> ring
  · exact fun t _ => (leftDeriv t).continuousAt.continuousWithinAt
  · exact fun t _ => (rightDeriv t).continuousAt.continuousWithinAt
  · exact fun t _ => (leftDeriv t).hasDerivWithinAt
  · exact fun t _ => (rightDeriv t).hasDerivWithinAt

#print axioms SolutionOn.ofCoefficients

theorem exact_mean_sound {m : Model} {point : ℚ}
    (h : (m.initialLeft + m.initialRight) / 2 = point) : ExactMean m point := by
  intro left right k a T hL hR hcL hcR hdL hdR t ht
  rw [conserved left right k a T hcL hcR hdL hdR t ht, hL, hR]
  exact_mod_cast h

def Correct (m : Model) (r : Request) (w : Witness) : Prop :=
  ∀ left right : ℝ → ℝ, left 0 = m.initialLeft → right 0 = m.initialRight →
    ContinuousOn left (Icc 0 (r.time : ℝ)) → ContinuousOn right (Icc 0 (r.time : ℝ)) →
    (∀ t ∈ Ico 0 (r.time : ℝ), HasDerivWithinAt left ((w.k:ℝ)*(right t-left t)+(w.a:ℝ)*t) (Ici t) t) →
    (∀ t ∈ Ico 0 (r.time : ℝ), HasDerivWithinAt right ((w.k:ℝ)*(left t-right t)-(w.a:ℝ)*t) (Ici t) t) →
    ∀ t ∈ Icc 0 (r.time : ℝ), |(left t + right t)/2 - (w.mean : ℝ)| ≤ (r.radius : ℝ)

theorem bound_sound {m r w} (h : valid m r w = true) : Correct m r w := by
  have hr : |(m.initialLeft + m.initialRight)/2 - w.mean| ≤ r.radius := by
    simpa using (Bool.and_eq_true_iff.mp h).2
  intro left right hL hR hcL hcR hdL hdR t ht
  rw [conserved left right w.k w.a r.time hcL hcR hdL hdR t ht, hL, hR]
  exact_mod_cast hr

#print axioms conserved
#print axioms exact_mean_sound
#print axioms bound_sound

end SciCert.E2EDiffusionMean
