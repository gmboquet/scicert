import SciCert.General.E2EDiffusionMean
import SciCert.Statistics.PoissonCountBounds

namespace SciCert.E2EReservoirProjection
open Set SciCert.Wire SciCert.Wire.Fields SciCert.Statistics.PoissonCountBounds

structure History where
  name : String
  slow : ℚ
  fast : ℚ
  deriving DecidableEq, Repr

structure Reservoirs where
  time : ℚ
  histories : List History
  deriving DecidableEq, Repr

def history? (value : Value) : Option History := do
  let fields ← object? ["history_id","slow_offset","fast_offset","poisson_rate",
    "registered_before_outcomes"] value
  let .string name ← field? fields "history_id" | none
  let .bool true ← field? fields "registered_before_outcomes" | none
  return ⟨name, ← E2EDiffusionMean.q? (← field? fields "slow_offset"),
    ← E2EDiffusionMean.q? (← field? fields "fast_offset")⟩

def decodeReservoirs (value : Value) : Option Reservoirs := do
  let .object protocol := value | none
  let .object model ← field? protocol "model" | none
  let fields ← object? ["equations","exchange_policy","horizon","initial_state","state_unit","states"]
    (← field? model "reservoirs")
  E2EDiffusionMean.strings? ["reservoir_slow","reservoir_fast"] (← field? fields "states")
  E2EDiffusionMean.strings? [
    "d reservoir_slow/dt = -reservoir_slow + q(t)/2 + history_slow_offset",
    "d reservoir_fast/dt = -2*reservoir_fast - q(t)/4 + history_fast_offset"
  ] (← field? fields "equations")
  literal? "normalized_inventory" (← field? fields "state_unit")
  let initial ← object? ["reservoir_slow","reservoir_fast"] (← field? fields "initial_state")
  literal? "0/1" (← field? initial "reservoir_slow")
  literal? "0/1" (← field? initial "reservoir_fast")
  let .array [start, finish] ← field? fields "horizon" | none
  literal? "0/1" start
  return ⟨← E2EDiffusionMean.q? finish, ← array? history? (← field? protocol "candidates")⟩

theorem affine_solution (state : ℝ → ℝ) (rate source T : ℝ) (rateNonzero : rate ≠ 0)
    (initial : state 0 = 0) (continuous : ContinuousOn state (Icc 0 T))
    (equation : ∀ t ∈ Ico 0 T, HasDerivWithinAt state (-rate * state t + source) (Ici t) t)
    (t : ℝ) (domain : t ∈ Icc 0 T) :
    state t = (source / rate) * (1 - Real.exp (-(rate * t))) := by
  let steady := source / rate
  have equilibrium : rate * steady = source := by
    dsimp [steady]
    field_simp <;> ring
  let adjusted := fun u => Real.exp (rate * u) * (state u - steady)
  have expContinuous : Continuous (fun u : ℝ => Real.exp (rate * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have adjustedContinuous : ContinuousOn adjusted (Icc 0 T) :=
    expContinuous.continuousOn.mul (continuous.sub continuousOn_const)
  have flat (u : ℝ) (hu : u ∈ Ico 0 T) :
      HasDerivWithinAt adjusted 0 (Ici u) u := by
    have expDeriv := ((hasDerivAt_id u).const_mul rate).exp.hasDerivWithinAt (s := Ici u)
    have stateDeriv := (equation u hu).sub_const steady
    rw [show -rate * state u + source = -rate * (state u - steady) by rw [← equilibrium]; ring]
      at stateDeriv
    convert expDeriv.mul stateDeriv using 1 <;> dsimp [adjusted] <;> ring
  have constant := constant_of_has_deriv_right_zero adjustedContinuous flat t domain
  have scaled : Real.exp (rate * t) * (state t - steady) = -steady := by
    simpa [adjusted, initial] using constant
  have unscaled : state t - steady = Real.exp (-(rate * t)) * (-steady) := by
    rw [← scaled, Real.exp_neg, ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  change state t = steady * (1 - Real.exp (-(rate * t)))
  linear_combination unscaled

def band (rate source time : ℚ) : ℚ × ℚ :=
  let decay := expNegativeBand (rate * time)
  (source / rate * (1 - decay.2), source / rate * (1 - decay.1))

noncomputable def terminalValueReal (rate : ℚ) (source : ℝ) (time : ℚ) : ℝ :=
  (source / (rate : ℝ)) * (1 - Real.exp (-((rate * time : ℚ) : ℝ)))

noncomputable def terminalValue (rate source time : ℚ) : ℝ :=
  terminalValueReal rate (source : ℝ) time

theorem terminalValue_enclosed (rate source time : ℚ)
    (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time) (sourceNonnegative : 0 ≤ source)
    (ratio : rate * time / 34 < 1) (partialPositive : 0 < partialExp 33 (rate * time)) :
    ((band rate source time).1 : ℝ) ≤ terminalValue rate source time ∧
      terminalValue rate source time ≤ ((band rate source time).2 : ℝ) := by
  have steadyNonnegative : (0 : ℝ) ≤ (source : ℝ) / (rate : ℝ) :=
    div_nonneg (by exact_mod_cast sourceNonnegative) (by exact_mod_cast ratePositive.le)
  obtain ⟨lower, upper⟩ := expNegativeBand_sound (rate * time)
    (mul_nonneg ratePositive.le timeNonnegative) ratio partialPositive
  constructor
  · simpa [band, terminalValue, terminalValueReal, Rat.cast_mul, Rat.cast_sub, Rat.cast_div] using
      mul_le_mul_of_nonneg_left (sub_le_sub_left upper 1) steadyNonnegative
  · simpa [band, terminalValue, terminalValueReal, Rat.cast_mul, Rat.cast_sub, Rat.cast_div] using
      mul_le_mul_of_nonneg_left (sub_le_sub_left lower 1) steadyNonnegative

theorem terminalValueReal_mono {rate time : ℚ} {a b : ℝ}
    (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time) (ordered : a ≤ b) :
    terminalValueReal rate a time ≤ terminalValueReal rate b time := by
  have rateReal : (0 : ℝ) ≤ (rate : ℝ) := by exact_mod_cast ratePositive.le
  have timeProduct : (0 : ℝ) ≤ ((rate * time : ℚ) : ℝ) := by
    exact_mod_cast mul_nonneg ratePositive.le timeNonnegative
  have expBound : Real.exp (-((rate * time : ℚ) : ℝ)) ≤ 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr timeProduct)
  have response : 0 ≤ 1 - Real.exp (-((rate * time : ℚ) : ℝ)) := sub_nonneg.mpr expBound
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ordered rateReal) response

theorem terminalValueReal_band {rate lower upper time : ℚ} {drive : ℝ}
    (lowerBound : (lower : ℝ) ≤ drive) (upperBound : drive ≤ (upper : ℝ))
    (lowerNonnegative : 0 ≤ lower) (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time)
    (ratio : rate * time / 34 < 1) (partialPositive : 0 < partialExp 33 (rate * time)) :
    ((band rate lower time).1 : ℝ) ≤ terminalValueReal rate drive time ∧
      terminalValueReal rate drive time ≤ ((band rate upper time).2 : ℝ) := by
  have ordered : lower ≤ upper := by exact_mod_cast lowerBound.trans upperBound
  have low := terminalValue_enclosed rate lower time ratePositive timeNonnegative lowerNonnegative
    ratio partialPositive
  have high := terminalValue_enclosed rate upper time ratePositive timeNonnegative
    (lowerNonnegative.trans ordered) ratio partialPositive
  exact ⟨low.1.trans (terminalValueReal_mono ratePositive timeNonnegative lowerBound),
    (terminalValueReal_mono ratePositive timeNonnegative upperBound).trans high.2⟩

def Enclosed (rate gain offset time point : ℚ) (bounds : ℚ × ℚ) : Prop :=
  ∀ state q : ℝ → ℝ, state 0 = 0 → ContinuousOn state (Icc 0 (time : ℝ)) →
    (∀ t ∈ Ico 0 (time : ℝ), q t = (point : ℝ)) →
    (∀ t ∈ Ico 0 (time : ℝ),
      HasDerivWithinAt state (-(rate : ℝ)*state t + (gain : ℝ)*q t + (offset : ℝ)) (Ici t) t) →
    (bounds.1 : ℝ) ≤ state (time : ℝ) ∧ state (time : ℝ) ≤ (bounds.2 : ℝ)

theorem band_sound (rate gain offset time point : ℚ)
    (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time)
    (sourceNonnegative : 0 ≤ gain * point + offset)
    (ratio : rate * time / 34 < 1) (partialPositive : 0 < partialExp 33 (rate * time)) :
    Enclosed rate gain offset time point (band rate (gain * point + offset) time) := by
  intro state q initial continuous mean equation
  have timeReal : 0 ≤ (time : ℝ) := by exact_mod_cast timeNonnegative
  have rateReal : 0 < (rate : ℝ) := by exact_mod_cast ratePositive
  have driven (t : ℝ) (domain : t ∈ Ico 0 (time : ℝ)) :
      HasDerivWithinAt state (-(rate : ℝ) * state t + ((gain : ℝ) * (point : ℝ) + (offset : ℝ)))
        (Ici t) t := by
    simpa [mean t domain, add_assoc] using equation t domain
  rw [affine_solution state rate ((gain : ℝ) * (point : ℝ) + (offset : ℝ)) time
    rateReal.ne' initial continuous driven time ⟨timeReal, le_rfl⟩]
  simpa only [terminalValue, terminalValueReal, Rat.cast_div, Rat.cast_add, Rat.cast_mul] using
    terminalValue_enclosed rate (gain * point + offset) time
      ratePositive timeNonnegative sourceNonnegative ratio partialPositive

def CoupledOutput (diffusion : E2EDiffusionMean.Model) (rate gain : ℚ) (offset : ℝ) (time : ℚ)
    (condition : ℝ → Prop) : Prop :=
  ∀ (left right state : ℝ → ℝ) (k a : ℝ),
    left 0 = diffusion.initialLeft → right 0 = diffusion.initialRight → state 0 = 0 →
    ContinuousOn left (Icc 0 (time : ℝ)) → ContinuousOn right (Icc 0 (time : ℝ)) →
    ContinuousOn state (Icc 0 (time : ℝ)) →
    (∀ t ∈ Ico 0 (time : ℝ), HasDerivWithinAt left (k*(right t-left t)+a*t) (Ici t) t) →
    (∀ t ∈ Ico 0 (time : ℝ), HasDerivWithinAt right (k*(left t-right t)-a*t) (Ici t) t) →
    (∀ t ∈ Ico 0 (time : ℝ), HasDerivWithinAt state
      (-(rate : ℝ)*state t + (gain : ℝ)*((left t + right t)/2) + (offset : ℝ)) (Ici t) t) →
    condition (state (time : ℝ))

/-- A reservoir solution driven by the given original diffusion solution. -/
structure SolutionOn {m : E2EDiffusionMean.Model} {time : ℚ}
    (flow : E2EDiffusionMean.SolutionOn m (time : ℝ)) (rate gain : ℚ) (offset : ℝ) where
  state : ℝ → ℝ
  initial : state 0 = 0
  continuous : ContinuousOn state (Icc 0 (time : ℝ))
  law : ∀ t ∈ Ico 0 (time : ℝ),
    HasDerivWithinAt state (-(rate : ℝ) * state t + (gain : ℝ) * ((flow.left t + flow.right t) / 2) + offset)
      (Ici t) t

theorem CoupledOutput.atTerminal {m : E2EDiffusionMean.Model} {rate gain time : ℚ} {offset : ℝ}
    {condition : ℝ → Prop} {flow : E2EDiffusionMean.SolutionOn m (time : ℝ)}
    (output : CoupledOutput m rate gain offset time condition) (solution : SolutionOn flow rate gain offset) :
    condition (solution.state (time : ℝ)) :=
  output flow.left flow.right solution.state flow.diffusivity flow.amplitude
    flow.leftInitial flow.rightInitial solution.initial flow.leftContinuous flow.rightContinuous
    solution.continuous flow.leftLaw flow.rightLaw solution.law

#print axioms CoupledOutput.atTerminal

noncomputable def SolutionOn.ofConservedMean {m : E2EDiffusionMean.Model} {rate gain time point : ℚ}
    {offset : ℝ} (flow : E2EDiffusionMean.SolutionOn m (time : ℝ))
    (mean : E2EDiffusionMean.ExactMean m point) (nonzero : (rate : ℝ) ≠ 0) :
    SolutionOn flow rate gain offset := by
  let drive := (gain : ℝ) * (point : ℝ) + offset
  let response := E2EDiffusionMean.affineDriven (rate : ℝ) drive 0 0
  have derivative (t : ℝ) : HasDerivAt response (-(rate : ℝ) * response t + drive) t := by
    simpa only [response, zero_mul, add_zero] using
      E2EDiffusionMean.hasDerivAt_affineDriven (rate : ℝ) drive 0 0 t nonzero
  refine ⟨response, E2EDiffusionMean.affineDriven_zero _ _ _ _,
    fun t _ => (derivative t).continuousAt.continuousWithinAt, ?_⟩
  intro t inside
  have atTime := flow.mean_eq mean ⟨inside.1, inside.2.le⟩
  simpa only [drive, atTime, add_assoc] using (derivative t).hasDerivWithinAt (s := Ici t)

#print axioms SolutionOn.ofConservedMean

theorem CoupledOutput.mono {m : E2EDiffusionMean.Model} {rate gain time : ℚ} {offset : ℝ}
    {P Q : ℝ → Prop} (output : CoupledOutput m rate gain offset time P)
    (weaken : ∀ value, P value → Q value) : CoupledOutput m rate gain offset time Q := by
  intro left right state k a leftInitial rightInitial initial leftCont rightCont stateCont leftLaw rightLaw stateLaw
  exact weaken _ (output left right state k a leftInitial rightInitial initial leftCont rightCont stateCont
    leftLaw rightLaw stateLaw)

def Coupled (diffusion : E2EDiffusionMean.Model) (rate gain offset time : ℚ) (bounds : ℚ × ℚ) : Prop :=
  CoupledOutput diffusion rate gain offset time (fun value => (bounds.1 : ℝ) ≤ value ∧ value ≤ (bounds.2 : ℝ))

theorem terminalValueReal_from_diffusion {m rate gain time point} {offset : ℝ}
    (conserved : E2EDiffusionMean.ExactMean m point) (ratePositive : 0 < rate)
    (timeNonnegative : 0 ≤ time) :
    CoupledOutput m rate gain offset time
      (fun value => value = terminalValueReal rate ((gain : ℝ) * (point : ℝ) + offset) time) := by
  intro left right state k a first second initial lc rc sc lderiv rderiv sderiv
  have rateReal : 0 < (rate : ℝ) := by exact_mod_cast ratePositive
  have timeReal : 0 ≤ (time : ℝ) := by exact_mod_cast timeNonnegative
  have driven (t : ℝ) (domain : t ∈ Ico 0 (time : ℝ)) :
      HasDerivWithinAt state (-(rate : ℝ) * state t + ((gain : ℝ) * (point : ℝ) + (offset : ℝ)))
        (Ici t) t := by
    have mean := conserved left right k a time first second lc rc lderiv rderiv t
      ⟨domain.1, domain.2.le⟩
    simpa only [mean, add_assoc] using sderiv t domain
  simpa only [terminalValueReal, Rat.cast_mul] using
    affine_solution state rate ((gain : ℝ) * (point : ℝ) + (offset : ℝ)) time
      rateReal.ne' initial sc driven time ⟨timeReal, le_rfl⟩

theorem terminalValue_from_diffusion {m rate gain time point} {offset : ℚ}
    (conserved : E2EDiffusionMean.ExactMean m point) (ratePositive : 0 < rate)
    (timeNonnegative : 0 ≤ time) :
    CoupledOutput m rate gain offset time
      (fun value => value = terminalValue rate (gain * point + offset) time) := by
  simpa only [terminalValue, Rat.cast_add, Rat.cast_mul] using
    terminalValueReal_from_diffusion (gain := gain) (offset := (offset : ℝ))
      conserved ratePositive timeNonnegative

theorem from_diffusion {m rate gain offset time point bounds}
    (conserved : E2EDiffusionMean.ExactMean m point)
    (enclosed : Enclosed rate gain offset time point bounds) :
    Coupled m rate gain offset time bounds := by
  intro left right state k a first second initial lc rc sc lderiv rderiv sderiv
  apply enclosed state (fun t => (left t + right t)/2) initial sc _ sderiv
  intro t domain
  exact conserved left right k a time first second lc rc lderiv rderiv t ⟨domain.1, domain.2.le⟩

#print axioms affine_solution
#print axioms CoupledOutput.mono
#print axioms terminalValue_enclosed
#print axioms terminalValue_from_diffusion
#print axioms band_sound
#print axioms from_diffusion

end SciCert.E2EReservoirProjection
