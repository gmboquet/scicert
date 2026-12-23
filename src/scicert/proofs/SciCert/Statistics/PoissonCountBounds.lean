import SciCert.Nonlinear.RationalGronwall

namespace SciCert.Statistics.PoissonCountBounds

open scoped BigOperators
open SciCert.Nonlinear (rationalExpUpper expUpper rationalExpUpper_cast exp_le_expUpper)

inductive Censoring where
  | uncensored
  | left
  | right
  deriving DecidableEq, Repr

def partialExp (n : ℕ) (rate : ℚ) : ℚ :=
  ∑ k ∈ Finset.range n, rate ^ k / (k.factorial : ℚ)

def expNegativeBand (rate : ℚ) : ℚ × ℚ :=
  (1 / rationalExpUpper 32 rate, 1 / partialExp 33 rate)

theorem expNegativeBand_sound (rate : ℚ)
    (nonnegative : 0 ≤ rate) (ratio : rate / 34 < 1) (positive : 0 < partialExp 33 rate) :
    ((expNegativeBand rate).1 : ℝ) ≤ Real.exp (-(rate : ℝ)) ∧
      Real.exp (-(rate : ℝ)) ≤ ((expNegativeBand rate).2 : ℝ) := by
  have hz : 0 ≤ (rate : ℝ) := by exact_mod_cast nonnegative
  have hr34 : (rate : ℝ) / 34 < 1 := by exact_mod_cast ratio
  have hr : (rate : ℝ) / (32 + 2 : ℝ) < 1 := by norm_num at hr34 ⊢; exact hr34
  have hUpper := exp_le_expUpper 32 (rate : ℝ) hz hr
  have hPartial : (partialExp 33 rate : ℝ) ≤ Real.exp (rate : ℝ) := by
    simpa [partialExp] using Real.sum_le_exp_of_nonneg hz 33
  have hPartialPos : 0 < (partialExp 33 rate : ℝ) := by exact_mod_cast positive
  have hExpPos := Real.exp_pos (rate : ℝ)
  constructor
  · simpa [expNegativeBand, rationalExpUpper_cast, Real.exp_neg, one_div] using
      one_div_le_one_div_of_le hExpPos hUpper
  · simpa [expNegativeBand, Real.exp_neg, one_div] using
      one_div_le_one_div_of_le hPartialPos hPartial

def countScale (rate : ℚ) (n : ℕ) (censor : Censoring) : ℚ :=
  match censor with
  | .uncensored => rate ^ n / (n.factorial : ℚ)
  | .left => partialExp (n + 1) rate
  | .right => partialExp n rate

theorem countScale_nonneg (rate : ℚ) (n : ℕ) (censor : Censoring) (rateNonnegative : 0 ≤ rate) :
    0 ≤ countScale rate n censor := by
  have partialSumNonnegative (k : ℕ) : 0 ≤ partialExp k rate :=
    Finset.sum_nonneg (fun i _ => div_nonneg (pow_nonneg rateNonnegative i) (by positivity))
  cases censor with
  | uncensored =>
    exact div_nonneg (pow_nonneg rateNonnegative n) (by positivity)
  | left => exact partialSumNonnegative (n + 1)
  | right => exact partialSumNonnegative n

/-- The real Poisson mass includes the inclusive left tail and inclusive right tail. -/
noncomputable def probability (rate : ℚ) (n : ℕ) (censor : Censoring) : ℝ :=
  let mass := (countScale rate n censor : ℝ) * Real.exp (-(rate : ℝ))
  match censor with
  | .uncensored | .left => mass
  | .right => 1 - mass

def countBand (rate : ℚ) (n : ℕ) (censor : Censoring) : ℚ × ℚ :=
  let scale := countScale rate n censor
  let expBand := expNegativeBand rate
  match censor with
  | .uncensored | .left => (scale * expBand.1, scale * expBand.2)
  | .right => (1 - scale * expBand.2, 1 - scale * expBand.1)

theorem countBand_sound (rate : ℚ) (n : ℕ) (censor : Censoring)
    (nonnegative : 0 ≤ rate) (ratio : rate / 34 < 1) (positive : 0 < partialExp 33 rate)
    (scaleNonnegative : 0 ≤ countScale rate n censor) :
    ((countBand rate n censor).1 : ℝ) ≤ probability rate n censor ∧
      probability rate n censor ≤ ((countBand rate n censor).2 : ℝ) := by
  obtain ⟨hl, hu⟩ := expNegativeBand_sound rate nonnegative ratio positive
  have hs : 0 ≤ (countScale rate n censor : ℝ) := by exact_mod_cast scaleNonnegative
  have hLower := mul_le_mul_of_nonneg_left hl hs
  have hUpper := mul_le_mul_of_nonneg_left hu hs
  cases censor with
  | uncensored => simpa [countBand, probability] using And.intro hLower hUpper
  | left => simpa [countBand, probability] using And.intro hLower hUpper
  | right =>
    simpa [countBand, probability] using
      And.intro (sub_le_sub_left hUpper (1 : ℝ)) (sub_le_sub_left hLower (1 : ℝ))

private theorem partialExp_le_exp (rate : ℚ) (hz : 0 ≤ (rate : ℝ)) (k : ℕ) :
    (partialExp k rate : ℝ) ≤ Real.exp (rate : ℝ) := by
  simpa [partialExp] using Real.sum_le_exp_of_nonneg hz k

private theorem exp_le_rationalUpper (rate : ℚ) (degree : ℕ) (hz : 0 ≤ (rate : ℝ))
    (ratio : (rate : ℝ) / ((degree : ℝ) + 2) < 1) :
    Real.exp (rate : ℝ) ≤ (rationalExpUpper degree rate : ℝ) := by
  rw [rationalExpUpper_cast]
  exact exp_le_expUpper degree (rate : ℝ) hz ratio

private theorem reciprocalExp64_sound (rate : ℚ) (hz : 0 ≤ (rate : ℝ))
    (ratio : rate / 66 < 1) (positive : 0 < partialExp 65 rate) :
    (1 / (rationalExpUpper 64 rate : ℝ) ≤ Real.exp (-(rate : ℝ)) ∧
      Real.exp (-(rate : ℝ)) ≤ 1 / (partialExp 65 rate : ℝ)) ∧
    0 ≤ 1 / (rationalExpUpper 64 rate : ℝ) := by
  have hr66 : (rate : ℝ) / 66 < 1 := by exact_mod_cast ratio
  have hr : (rate : ℝ) / (64 + 2 : ℝ) < 1 := by norm_num at hr66 ⊢; exact hr66
  have hUpper := exp_le_rationalUpper rate 64 hz hr
  have hPartialPos : 0 < (partialExp 65 rate : ℝ) := by exact_mod_cast positive
  have hExpPos := Real.exp_pos (rate : ℝ)
  refine ⟨⟨?_, ?_⟩, div_nonneg zero_le_one (hExpPos.le.trans hUpper)⟩
  · simpa [Real.exp_neg, one_div] using one_div_le_one_div_of_le hExpPos hUpper
  · simpa [Real.exp_neg, one_div] using
      one_div_le_one_div_of_le hPartialPos (partialExp_le_exp rate hz 65)

private theorem rightProbability_as_tail (rate : ℚ) (n : ℕ) :
    probability rate n .right =
      (Real.exp (rate : ℝ) - (partialExp n rate : ℝ)) * Real.exp (-(rate : ℝ)) := by
  have hCancel : Real.exp (rate : ℝ) * Real.exp (-(rate : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [probability, countScale, sub_mul, hCancel]

/-- The extended profile encloses the positive exponential tail for right censoring. -/
def extendedCountBand (rate : ℚ) (n : ℕ) (censor : Censoring) : ℚ × ℚ :=
  let partialSum := partialExp 65 rate
  let upper := rationalExpUpper 64 rate
  let scale := countScale rate n censor
  match censor with
  | .uncensored | .left => (scale / upper, scale / partialSum)
  | .right => (max 0 (partialSum - scale) / upper, max 0 (upper - scale) / partialSum)

theorem extendedCountBand_sound (rate : ℚ) (n : ℕ) (censor : Censoring)
    (nonnegative : 0 ≤ rate) (ratio : rate / 66 < 1) (positive : 0 < partialExp 65 rate)
    (scaleNonnegative : 0 ≤ countScale rate n censor) :
    ((extendedCountBand rate n censor).1 : ℝ) ≤ probability rate n censor ∧
      probability rate n censor ≤ ((extendedCountBand rate n censor).2 : ℝ) := by
  have hz : 0 ≤ (rate : ℝ) := by exact_mod_cast nonnegative
  obtain ⟨⟨hInvLower, hInvUpper⟩, hInvLowerNonnegative⟩ := reciprocalExp64_sound rate hz ratio positive
  have hs : 0 ≤ (countScale rate n censor : ℝ) := by exact_mod_cast scaleNonnegative
  have hLower := mul_le_mul_of_nonneg_left hInvLower hs
  have hUpperMass := mul_le_mul_of_nonneg_left hInvUpper hs
  cases censor with
  | uncensored =>
    simpa [extendedCountBand, probability, div_eq_mul_inv, one_div] using And.intro hLower hUpperMass
  | left =>
    simpa [extendedCountBand, probability, div_eq_mul_inv, one_div] using And.intro hLower hUpperMass
  | right =>
    have hr66 : (rate : ℝ) / 66 < 1 := by exact_mod_cast ratio
    have hr : (rate : ℝ) / (64 + 2 : ℝ) < 1 := by norm_num at hr66 ⊢; exact hr66
    have hUpper := exp_le_rationalUpper rate 64 hz hr
    have hTailNonnegative : 0 ≤ Real.exp (rate : ℝ) - (partialExp n rate : ℝ) :=
      sub_nonneg.mpr (partialExp_le_exp rate hz n)
    have hTailLower : max 0 ((partialExp 65 rate : ℝ) - (partialExp n rate : ℝ)) ≤
        Real.exp (rate : ℝ) - (partialExp n rate : ℝ) :=
      max_le hTailNonnegative (sub_le_sub_right (partialExp_le_exp rate hz 65) _)
    have hTailUpper : Real.exp (rate : ℝ) - (partialExp n rate : ℝ) ≤
        max 0 ((rationalExpUpper 64 rate : ℝ) - (partialExp n rate : ℝ)) :=
      (sub_le_sub_right hUpper _).trans (le_max_right _ _)
    rw [rightProbability_as_tail]
    simpa [extendedCountBand, countScale, Rat.cast_max, div_eq_mul_inv, one_div] using
      And.intro
        (mul_le_mul hTailLower hInvLower hInvLowerNonnegative hTailNonnegative)
        (mul_le_mul hTailUpper hInvUpper (Real.exp_pos _).le (le_max_left _ _))

/-- A finite slice of the positive exponential series beginning at the claimed count. -/
def shiftedPartial (n width : ℕ) (rate : ℚ) : ℚ :=
  ∑ k ∈ Finset.range width, rate ^ (n + k) / ((n + k).factorial : ℚ)

private theorem partialExp_append (n width : ℕ) (rate : ℚ) :
    partialExp (n + width) rate = partialExp n rate + shiftedPartial n width rate := by
  induction width with
  | zero => simp [shiftedPartial]
  | succ width ih =>
    simp only [partialExp, shiftedPartial, Nat.add_succ, Finset.sum_range_succ] at ih ⊢
    rw [ih, add_assoc]

def shiftedTailUpper (rate : ℚ) (n : ℕ) : ℚ :=
  shiftedPartial n 17 rate +
    (rate ^ (n + 17) / ((n + 17).factorial : ℚ)) / (1 - rate / (((n + 16 : ℕ) : ℚ) + 2))

def shiftedRightBand (rate : ℚ) (n : ℕ) : ℚ × ℚ :=
  (shiftedPartial n 17 rate / rationalExpUpper 64 rate,
   shiftedTailUpper rate n / partialExp 65 rate)

private theorem shiftedRightBand_sound (rate : ℚ) (n : ℕ) (size : 32 < n)
    (nonnegative : 0 ≤ rate) (cap : rate ≤ 6) (ratio : rate / 66 < 1)
    (positive : 0 < partialExp 65 rate) :
    ((shiftedRightBand rate n).1 : ℝ) ≤ probability rate n .right ∧
      probability rate n .right ≤ ((shiftedRightBand rate n).2 : ℝ) := by
  have hz : 0 ≤ (rate : ℝ) := by exact_mod_cast nonnegative
  have hCap : (rate : ℝ) ≤ 6 := by exact_mod_cast cap
  have hSize : (32 : ℝ) < (n : ℝ) := by exact_mod_cast size
  have tailRatio : (rate : ℝ) / (((n + 16 : ℕ) : ℝ) + 2) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    push_cast
    linarith
  obtain ⟨⟨invLower, invUpper⟩, invNonnegative⟩ := reciprocalExp64_sound rate hz ratio positive
  have tailNonnegative : 0 ≤ Real.exp (rate : ℝ) - (partialExp n rate : ℝ) :=
    sub_nonneg.mpr (partialExp_le_exp rate hz n)
  have tailLower : (shiftedPartial n 17 rate : ℝ) ≤ Real.exp (rate : ℝ) - (partialExp n rate : ℝ) := by
    have h := partialExp_le_exp rate hz (n + 17)
    rw [partialExp_append] at h
    push_cast at h
    linarith
  have upperFormula : rationalExpUpper (n + 16) rate = partialExp n rate + shiftedTailUpper rate n := by
    change partialExp (n + 17) rate + _ = _
    rw [partialExp_append]
    simp only [shiftedTailUpper, add_assoc]
  have tailUpper : Real.exp (rate : ℝ) - (partialExp n rate : ℝ) ≤ (shiftedTailUpper rate n : ℝ) := by
    have h := exp_le_rationalUpper rate (n + 16) hz tailRatio
    rw [upperFormula] at h
    push_cast at h
    linarith
  rw [rightProbability_as_tail]
  simpa [shiftedRightBand, div_eq_mul_inv, one_div] using
    And.intro
      (mul_le_mul tailLower invLower invNonnegative tailNonnegative)
      (mul_le_mul tailUpper invUpper (Real.exp_pos _).le (tailNonnegative.trans tailUpper))

/-- Larger counts use a shifted tail for right censoring and its complement for left censoring. -/
def largeCountBand (rate : ℚ) (n : ℕ) (censor : Censoring) : ℚ × ℚ :=
  match censor with
  | .uncensored => extendedCountBand rate n .uncensored
  | .right => shiftedRightBand rate n
  | .left =>
    let tail := shiftedRightBand rate (n + 1)
    (1 - tail.2, 1 - tail.1)

theorem largeCountBand_sound (rate : ℚ) (n : ℕ) (censor : Censoring) (size : 32 < n)
    (nonnegative : 0 ≤ rate) (cap : rate ≤ 6) (ratio : rate / 66 < 1)
    (positive : 0 < partialExp 65 rate) (scaleNonnegative : 0 ≤ countScale rate n censor) :
    ((largeCountBand rate n censor).1 : ℝ) ≤ probability rate n censor ∧
      probability rate n censor ≤ ((largeCountBand rate n censor).2 : ℝ) := by
  cases censor with
  | uncensored =>
    simpa [largeCountBand] using
      extendedCountBand_sound rate n .uncensored nonnegative ratio positive scaleNonnegative
  | right =>
    exact shiftedRightBand_sound rate n size nonnegative cap ratio positive
  | left =>
    obtain ⟨lower, upper⟩ :=
      shiftedRightBand_sound rate (n + 1) (by omega) nonnegative cap ratio positive
    have complement : probability rate n .left = 1 - probability rate (n + 1) .right := by
      simp only [probability, countScale]
      ring
    rw [complement]
    simpa [largeCountBand] using
      And.intro (sub_le_sub_left upper (1 : ℝ)) (sub_le_sub_left lower (1 : ℝ))

#print axioms expNegativeBand_sound
#print axioms countBand_sound
#print axioms extendedCountBand_sound
#print axioms largeCountBand_sound

end SciCert.Statistics.PoissonCountBounds
