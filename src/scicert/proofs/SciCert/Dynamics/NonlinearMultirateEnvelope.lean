import SciCert.Dynamics.NonlinearMultirateComparison
import SciCert.Nonlinear.RationalGronwall
import Mathlib.Data.Rat.Floor

/-! The rational endpoint verifier uses this scalar recurrence. Increasing
and decreasing errors share the same continuous comparison law but retain
the separate endpoint and whole-step radii needed at multirate knots. -/
namespace SciCert.Dynamics.NonlinearMultirateEnvelope

open SciCert.Dynamics.NonlinearMultirateComparison (comparison)
open SciCert.Nonlinear (rationalExpUpper rationalExpUpper_cast exp_le_expUpper)

private def roundingScale : Rat := 2 ^ (96 : Nat)

def outward (value : Rat) : Rat :=
  (↑(⌈value * roundingScale⌉ : ℤ) : ℚ) / roundingScale

structure Envelope where
  endpoint : Rat
  tube : Rat
  deriving DecidableEq

private def dissipativeEndpoint (damping duration incoming defect : Rat) : Rat :=
  let equilibrium := defect / damping
  outward (if equilibrium ≤ incoming then
    equilibrium + (incoming - equilibrium) / (1 + damping * duration)
  else min equilibrium (incoming + duration * (defect - damping * incoming)))

def stepEnvelope? (rate duration incoming defect : Rat) : Option Envelope :=
  if rate < 0 then
    let endpoint := dissipativeEndpoint (-rate) duration incoming defect
    some ⟨endpoint, max incoming endpoint⟩
  else if incoming = 0 ∧ defect = 0 then some ⟨0, 0⟩
  else if rate = 0 then
    let endpoint := outward (incoming + duration * defect)
    some ⟨endpoint, endpoint⟩
  else if rate * duration < 18 then
    let growth := rationalExpUpper 16 (rate * duration)
    let endpoint := outward (incoming * growth + defect * (growth - 1) / rate)
    some ⟨endpoint, endpoint⟩
  else none

theorem outward_ge (value : ℚ) : value ≤ outward value := by
  unfold outward
  exact (le_div_iff₀ (show 0 < roundingScale by norm_num [roundingScale])).mpr (Int.le_ceil _)

noncomputable section

def EnvelopeSound (rate duration incoming defect : Rat) (bound : Envelope) : Prop :=
  comparison rate defect incoming duration ≤ (bound.endpoint : ℝ) ∧
    ∀ time ∈ Set.Icc (0 : ℝ) duration, comparison rate defect incoming time ≤ (bound.tube : ℝ)

private theorem exact_zero_comparison (rate time : ℝ) : comparison rate 0 0 time = 0 := by
  by_cases zero : rate = 0 <;> simp [comparison, zero]

private theorem dissipative_comparison (damping defect incoming time : ℝ) (positive : 0 < damping) :
    comparison (-damping) defect incoming time =
      defect / damping + (incoming - defect / damping) * Real.exp (-(damping * time)) := by
  simp only [comparison, if_neg (neg_ne_zero.mpr positive.ne'), div_neg, neg_mul]
  ring

private theorem dissipativeEnvelope_sound (damping duration incoming defect : Rat)
    (positive : 0 < damping) (elapsed : 0 ≤ duration) :
    let endpoint := dissipativeEndpoint damping duration incoming defect
    EnvelopeSound (-damping) duration incoming defect ⟨endpoint, max incoming endpoint⟩ := by
  let δ : ℝ := damping
  let h : ℝ := duration
  let e : ℝ := incoming
  let d : ℝ := defect
  let equilibrium := d / δ
  let endpoint := dissipativeEndpoint damping duration incoming defect
  have δpos : 0 < δ := Rat.cast_pos.mpr positive
  have hnonnegative : 0 ≤ h := Rat.cast_nonneg.mpr elapsed
  have exactComparison (t : ℝ) : comparison (↑(-damping) : ℝ) d e t =
      equilibrium + (e - equilibrium) * Real.exp (-(δ * t)) := by
    simpa only [Rat.cast_neg] using dissipative_comparison δ d e t δpos
  change comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) ∧
    ∀ t ∈ Set.Icc 0 h, comparison (↑(-damping) : ℝ) d e t ≤ (↑(max incoming endpoint) : ℝ)
  by_cases decreasing : defect / damping ≤ incoming
  · have initial : equilibrium ≤ e := by
      simpa only [equilibrium, d, δ, e, Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr decreasing
    have denominator : 0 < 1 + δ * h := by linarith only [mul_nonneg δpos.le hnonnegative]
    have tangent : 1 + δ * h ≤ Real.exp (δ * h) := by linarith only [Real.add_one_le_exp (δ * h)]
    have decay : Real.exp (-(δ * h)) ≤ 1 / (1 + δ * h) := by
      simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le denominator tangent
    have beforeRound : comparison (↑(-damping) : ℝ) d e h ≤ equilibrium + (e - equilibrium) / (1 + δ * h) := by
      rw [exactComparison]
      rw [div_eq_mul_one_div (e - equilibrium)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left decay (sub_nonneg.mpr initial)) equilibrium
    have rounded := outward_ge (defect / damping + (incoming - defect / damping) / (1 + damping * duration))
    have endBound : comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) := by
      apply beforeRound.trans
      simpa only [endpoint, dissipativeEndpoint, if_pos decreasing, equilibrium, δ, h, e, d,
        Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one] using ((Rat.cast_le (K := ℝ)).mpr rounded)
    refine ⟨endBound, ?_⟩
    intro t inside
    have expAtMost : Real.exp (-(δ * t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg δpos.le inside.1))
    rw [exactComparison, Rat.cast_max]
    apply le_trans _ (le_max_left e (endpoint : ℝ))
    have bounded := mul_le_mul_of_nonneg_left expAtMost (sub_nonneg.mpr initial)
    nlinarith only [bounded]
  · have initialQ : incoming ≤ defect / damping := le_of_not_ge decreasing
    have initial : e ≤ equilibrium := by
      simpa only [equilibrium, d, δ, e, Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr initialQ
    have factor : e - equilibrium ≤ 0 := sub_nonpos.mpr initial
    have plateau : comparison (↑(-damping) : ℝ) d e h ≤ equilibrium := by
      rw [exactComparison]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg factor (Real.exp_pos _).le)
    have tangent : comparison (↑(-damping) : ℝ) d e h ≤ e + h * (d - δ * e) := by
      rw [exactComparison]
      have exponential : 1 - δ * h ≤ Real.exp (-(δ * h)) := by linarith only [Real.add_one_le_exp (-(δ * h))]
      calc
        _ ≤ equilibrium + (e - equilibrium) * (1 - δ * h) :=
          add_le_add_left (mul_le_mul_of_nonpos_left exponential factor) _
        _ = _ := by dsimp [equilibrium]; field_simp [δpos.ne'] <;> ring
    have rounded := outward_ge (min (defect / damping) (incoming + duration * (defect - damping * incoming)))
    have endBound : comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) := by
      apply (le_min plateau tangent).trans
      simpa only [endpoint, dissipativeEndpoint, if_neg decreasing, equilibrium, δ, h, e, d,
        Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using ((Rat.cast_le (K := ℝ)).mpr rounded)
    refine ⟨endBound, ?_⟩
    intro t inside
    have ordered : Real.exp (-(δ * h)) ≤ Real.exp (-(δ * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left inside.2 δpos.le))
    have monotone : comparison (↑(-damping) : ℝ) d e t ≤ comparison (↑(-damping) : ℝ) d e h := by
      rw [exactComparison t, exactComparison h]
      exact add_le_add_left (mul_le_mul_of_nonpos_left ordered factor) _
    rw [Rat.cast_max]
    exact (monotone.trans endBound).trans (le_max_right _ _)

private theorem increasingEnvelope_sound (rate duration incoming defect : Rat)
    (positive : 0 < rate) (elapsed : 0 ≤ duration) (initial : 0 ≤ incoming) (localDefect : 0 ≤ defect)
    (tail : rate * duration < 18) :
    let growth := rationalExpUpper 16 (rate * duration)
    let endpoint := outward (incoming * growth + defect * (growth - 1) / rate)
    EnvelopeSound rate duration incoming defect ⟨endpoint, endpoint⟩ := by
  let μ : ℝ := rate
  let h : ℝ := duration
  let e : ℝ := incoming
  let d : ℝ := defect
  let growth := rationalExpUpper 16 (rate * duration)
  let endpoint := outward (incoming * growth + defect * (growth - 1) / rate)
  have μpos : 0 < μ := Rat.cast_pos.mpr positive
  have initialReal : 0 ≤ e := Rat.cast_nonneg.mpr initial
  have defectReal : 0 ≤ d := Rat.cast_nonneg.mpr localDefect
  have full : Real.exp (μ * h) ≤ (growth : ℝ) := by
    have castProduct : μ * h = (↑(rate * duration) : ℝ) := by simp [μ, h, Rat.cast_mul]
    change Real.exp (μ * h) ≤ (rationalExpUpper 16 (rate * duration) : ℝ)
    rw [castProduct, rationalExpUpper_cast]
    apply exp_le_expUpper
    · exact_mod_cast mul_nonneg positive.le elapsed
    · have ratio : rate * duration / (18 : ℚ) < 1 := (div_lt_iff₀ (by norm_num)).mpr (by simpa using tail)
      exact_mod_cast ratio
  have bounded (t : ℝ) (within : t ≤ h) : comparison μ d e t ≤ (endpoint : ℝ) := by
    have upper := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left within μpos.le)).trans full
    have coefficient : 0 ≤ e + d / μ := add_nonneg initialReal (div_nonneg defectReal μpos.le)
    calc
      _ = (e + d / μ) * Real.exp (μ * t) - d / μ := by simp [comparison, μpos.ne']
      _ ≤ (e + d / μ) * (growth : ℝ) - d / μ := sub_le_sub_right (mul_le_mul_of_nonneg_left upper coefficient) _
      _ = e * (growth : ℝ) + d * ((growth : ℝ) - 1) / μ := by ring
      _ ≤ _ := by
        simpa only [endpoint, μ, e, d, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
          using ((Rat.cast_le (K := ℝ)).mpr (outward_ge (incoming * growth + defect * (growth - 1) / rate)))
  exact ⟨bounded h le_rfl, fun t inside => bounded t inside.2⟩

theorem stepEnvelope_sound {rate duration incoming defect : Rat} {bound : Envelope}
    (elapsed : 0 ≤ duration) (initial : 0 ≤ incoming) (localDefect : 0 ≤ defect)
    (accepted : stepEnvelope? rate duration incoming defect = some bound) :
    EnvelopeSound rate duration incoming defect bound := by
  unfold stepEnvelope? at accepted
  split at accepted
  · rename_i dissipative
    rw [← Option.some.inj accepted]
    simpa only [neg_neg] using dissipativeEnvelope_sound (-rate) duration incoming defect (neg_pos.mpr dissipative) elapsed
  · rename_i notDissipative
    split at accepted
    · rename_i zero
      obtain ⟨rfl, rfl⟩ := zero
      rw [← Option.some.inj accepted]
      simp [EnvelopeSound, exact_zero_comparison]
    · split at accepted
      · rename_i zeroRate
        subst rate
        rw [← Option.some.inj accepted]
        have endBound : (incoming : ℝ) + (duration : ℝ) * (defect : ℝ) ≤ (outward (incoming + duration * defect) : ℝ) := by
          exact_mod_cast outward_ge (incoming + duration * defect)
        have sign : (0 : ℝ) ≤ defect := Rat.cast_nonneg.mpr localDefect
        refine ⟨by simpa [comparison, mul_comm] using endBound, ?_⟩
        intro t within
        have stepBound := add_le_add_left (mul_le_mul_of_nonneg_right within.2 sign) (incoming : ℝ)
        simpa [comparison, mul_comm] using stepBound.trans endBound
      · rename_i nonzero
        split at accepted
        · rename_i tail
          rw [← Option.some.inj accepted]
          exact increasingEnvelope_sound rate duration incoming defect
            (lt_of_le_of_ne (le_of_not_gt notDissipative) (fun equal => nonzero equal.symm)) elapsed initial localDefect tail
        · contradiction

end

#print axioms outward_ge
#print axioms stepEnvelope_sound

end SciCert.Dynamics.NonlinearMultirateEnvelope
