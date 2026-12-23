import EnclosedStep
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Two connected stores with no external flux, normalized initial volumes 1 and 0,
and a positive constant transfer coefficient k. The analytic solution provides
bounds on a whole step for the derivative hypotheses in EnclosedStep.advance.
The input record uses SI coordinates. Its connection to the original program
and the choice of measurement model are separate obligations.
-/

namespace SciCert.Dynamics.TankRange

open SciCert.Dynamics.EnclosedStep Set

noncomputable def upper (k t : ℝ) := (1 + k * t)⁻¹
noncomputable def speed (k t : ℝ) := -(k * upper k t ^ 2)
noncomputable def acceleration (k t : ℝ) := 2 * k ^ 2 * upper k t ^ 3

theorem derivative {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    HasDerivAt (upper k) (speed k t) t := by
  have nz : 1 + k * t ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le ht)).ne'
  have d := (((hasDerivAt_id' t).const_mul k).const_add 1).inv nz
  simpa only [upper, speed, mul_one, inv_pow, neg_div, div_eq_mul_inv, neg_mul] using d

theorem second_derivative {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    HasDerivAt (speed k) (acceleration k t) t := by
  have d := (((derivative hk ht).pow 2).const_mul k).neg
  have value : -(k * ((↑(2 : ℕ) : ℝ) * upper k t ^ (2 - 1 : ℕ) * speed k t)) =
      acceleration k t := by
    simp only [speed, acceleration, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [value] at d
  exact d

theorem balances {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) :
    upper k 0 = 1 ∧ 1 - upper k 0 = 0 ∧
    HasDerivAt (upper k) (-(k * upper k t ^ 2)) t ∧
    HasDerivAt (fun u => 1 - upper k u) (k * upper k t ^ 2) t ∧
    upper k t + (1 - upper k t) = 1 := by
  refine ⟨by simp [upper], by simp [upper], derivative hk ht, ?_, by ring⟩
  simpa only [speed, neg_neg] using (derivative hk ht).const_sub 1

structure Sample where
  k : ℚ
  t : ℚ
  lower : Bool
  step : Step

def complement (b : Box) : Box := ⟨1 - b.hi, 1 - b.lo⟩
def reverseRate (b : Box) : Box := ⟨-b.hi, -b.lo⟩

/-- Conservation recovers the upper-store state from the lower-store reading. -/
def Sample.normalized (r : Sample) : Step :=
  if r.lower then
    ⟨r.step.h, complement r.step.initial, reverseRate r.step.startRate,
     reverseRate r.step.rates, reverseRate r.step.accelerations, complement r.step.result⟩
  else r.step

def verified (k t : ℚ) (s : Step) : Bool :=
  let x := (1 + k * t)⁻¹
  let z := (1 + k * (t + s.h))⁻¹
  s.valid && decide (0 < k ∧ 0 ≤ t ∧
    s.initial.lo ≤ x ∧ x ≤ s.initial.hi ∧
    s.startRate.lo ≤ -(k * x ^ 2) ∧ -(k * x ^ 2) ≤ s.startRate.hi ∧
    s.rates.lo ≤ -(k * x ^ 2) ∧ -(k * z ^ 2) ≤ s.rates.hi ∧
    s.accelerations.lo ≤ 2 * k ^ 2 * z ^ 3 ∧ 2 * k ^ 2 * x ^ 3 ≤ s.accelerations.hi)

def Sample.valid (r : Sample) : Bool := verified r.k r.t r.normalized

private theorem monotone_volume {k t u : ℝ} (hk : 0 < k) (ht : 0 ≤ t) (htu : t ≤ u) :
    0 < upper k u ∧ upper k u ≤ upper k t := by
  have h₁ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le ht)
  have h₂ := add_le_add_left (mul_le_mul_of_nonneg_left htu hk.le) (1 : ℝ)
  exact ⟨inv_pos.mpr (h₁.trans_le h₂), (inv_le_inv₀ (h₁.trans_le h₂) h₁).mpr h₂⟩

theorem verified_endpoint (k t : ℚ) (s : Step) (checked : verified k t s = true) :
    s.result.Covers (upper k (t + (s.h : ℝ))) := by
  unfold verified at checked
  dsimp only at checked
  rw [Bool.and_eq_true] at checked
  obtain ⟨hs, arithmetic⟩ := checked
  obtain ⟨h₁, h₂, xl, xh, vl, vh, sl, sh, al, ah⟩ := of_decide_eq_true arithmetic
  have hk : (0 : ℝ) < k := by exact_mod_cast h₁
  have ht : (0 : ℝ) ≤ t := by exact_mod_cast h₂
  have chain (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun x => upper k (t + x)) (speed k (t + u)) u := by
    simpa only [Function.comp_def, mul_one] using
      (derivative hk (add_nonneg ht hu)).comp u ((hasDerivAt_id' u).const_add (t : ℝ))
  have chain₂ (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun x => speed k (t + x)) (acceleration k (t + u)) u := by
    simpa only [Function.comp_def, mul_one] using
      (second_derivative hk (add_nonneg ht hu)).comp u ((hasDerivAt_id' u).const_add (t : ℝ))
  have bounds (u : ℝ) (hu : u ∈ Ioo 0 (s.h : ℝ)) :
      s.rates.Covers (speed k (t + u)) ∧ s.accelerations.Covers (acceleration k (t + u)) := by
    obtain ⟨p, l⟩ := monotone_volume hk (add_nonneg ht hu.1.le) (add_le_add_left hu.2.le (t : ℝ))
    obtain ⟨q, r⟩ := monotone_volume hk ht (le_add_of_nonneg_right hu.1.le)
    have pos : 0 ≤ 2 * (k : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · apply le_trans _ (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le r 2) hk.le))
      unfold upper
      exact_mod_cast sl
    · apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 2) hk.le))
      unfold upper
      exact_mod_cast sh
    · apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le l 3) pos)
      unfold upper
      exact_mod_cast al
    · apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.le r 3) pos)
      unfold upper
      exact_mod_cast ah
  apply advance s hs (fun u => upper k (t + u)) (fun u => speed k (t + u))
    (fun u => acceleration k (t + u))
  · exact fun u hu => (chain u hu.1).continuousAt.continuousWithinAt
  · exact fun u hu => (chain₂ u hu.1).continuousAt.continuousWithinAt
  · exact fun u hu => chain u hu.1.le
  · exact fun u hu => chain₂ u hu.1.le
  · simp only [add_zero, Box.Covers, upper]
    exact_mod_cast And.intro xl xh
  · simp only [add_zero, Box.Covers, speed, upper]
    exact_mod_cast And.intro vl vh
  · exact fun u hu => (bounds u hu).1
  · exact fun u hu => (bounds u hu).2

noncomputable def Sample.value (r : Sample) : ℝ :=
  let v := upper r.k (r.t + (r.step.h : ℝ))
  if r.lower then 1 - v else v

theorem endpoint (r : Sample) (checked : r.valid = true) :
    r.step.result.Covers r.value := by
  have h := verified_endpoint r.k r.t r.normalized checked
  cases side : r.lower
  · simpa only [Sample.normalized, Sample.value, side, Bool.false_eq_true, if_false] using h
  · simp only [Sample.normalized, Sample.value, side, if_true, Box.Covers, complement,
      Rat.cast_sub, Rat.cast_one] at h ⊢
    constructor <;> linarith [h.1, h.2]

theorem all_endpoints (rows : List Sample) (checked : rows.all Sample.valid = true) :
    ∀ r ∈ rows, r.step.result.Covers r.value := by
  exact fun r hr => endpoint r (List.all_eq_true.mp checked r hr)

end SciCert.Dynamics.TankRange
