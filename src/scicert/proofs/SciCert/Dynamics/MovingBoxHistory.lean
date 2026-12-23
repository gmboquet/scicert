import SciCert.Geometry.MovingGrid

/-! Finite two-box dynamics. Movement determines the coefficients of the
selected recurrence. These statements concern the recurrence on its declared
exchange intervals and the signed impulses applied at their ends. -/
namespace SciCert.Dynamics.MovingBoxHistory

def advance {R : Type*} [Ring R] (weights stocks : R × R) (impulse : R) : R × R :=
  ((1 - weights.1) * stocks.1 + weights.2 * stocks.2 - impulse,
    weights.1 * stocks.1 + (1 - weights.2) * stocks.2 + impulse)

def nextRadii {R : Type*} [Ring R] (weights radii : R × R) (localBound : R) : R × R :=
  let transported := advance weights radii 0
  (transported.1 + localBound, transported.2 + localBound)

def Encloses (truth candidate radii : ℝ × ℝ) : Prop :=
  |truth.1 - candidate.1| ≤ radii.1 ∧ |truth.2 - candidate.2| ≤ radii.2

def total {R : Type*} [Add R] (stocks : R × R) := stocks.1 + stocks.2

theorem advance_total (weights stocks : ℝ × ℝ) (impulse : ℝ) :
    total (advance weights stocks impulse) = total stocks := by
  simp only [total, advance]
  ring

private theorem weighted_noise_bound (a b x y noise u v e : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : |x| ≤ u) (hy : |y| ≤ v) (hn : |noise| ≤ e) :
    |a * x + b * y + noise| ≤ a * u + b * v + e := by
  calc
    _ ≤ (|a * x| + |b * y|) + |noise| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ = (a * |x| + b * |y|) + |noise| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)) hn

theorem advance_encloses (weights truth candidate radii : ℝ × ℝ)
    (trueImpulse observedImpulse localBound : ℝ)
    (forward : weights.1 ∈ Set.Icc (0 : ℝ) 1) (reverse : weights.2 ∈ Set.Icc (0 : ℝ) 1)
    (initial : Encloses truth candidate radii) (error : |trueImpulse - observedImpulse| ≤ localBound) :
    Encloses (advance weights truth trueImpulse) (advance weights candidate observedImpulse)
      (nextRadii weights radii localBound) := by
  have leftDifference : (advance weights truth trueImpulse).1 - (advance weights candidate observedImpulse).1 =
      (1 - weights.1) * (truth.1 - candidate.1) + weights.2 * (truth.2 - candidate.2) +
        (-(trueImpulse - observedImpulse)) := by simp only [advance]; ring
  have rightDifference : (advance weights truth trueImpulse).2 - (advance weights candidate observedImpulse).2 =
      weights.1 * (truth.1 - candidate.1) + (1 - weights.2) * (truth.2 - candidate.2) +
        (trueImpulse - observedImpulse) := by simp only [advance]; ring
  refine ⟨?_, ?_⟩
  · rw [leftDifference]
    simpa only [nextRadii, advance, sub_zero] using
      weighted_noise_bound (1 - weights.1) weights.2 _ _ _ _ _ _
        (sub_nonneg.mpr forward.2) reverse.1 initial.1 initial.2 (by simpa only [abs_neg] using error)
  · rw [rightDifference]
    simpa only [nextRadii, advance, add_zero] using
      weighted_noise_bound weights.1 (1 - weights.2) _ _ _ _ _ _
        forward.1 (sub_nonneg.mpr reverse.2) initial.1 initial.2 error

/-- The candidate uses one signed effective impulse per interval. The
discrepancy includes both directional transfer residuals and the timed event. -/
structure Step where
  weights : ℝ × ℝ
  prescribed : ℝ
  realized : ℝ
  bound : ℝ
  forward : weights.1 ∈ Set.Icc (0 : ℝ) 1
  reverse : weights.2 ∈ Set.Icc (0 : ℝ) 1
  compatible : |prescribed - realized| ≤ bound

noncomputable def exactPath : List Step → (ℝ × ℝ) → ℝ × ℝ
  | [], stocks => stocks
  | step :: rest, stocks => exactPath rest (advance step.weights stocks step.prescribed)

noncomputable def observedPath : List Step → (ℝ × ℝ) → ℝ × ℝ
  | [], stocks => stocks
  | step :: rest, stocks => observedPath rest (advance step.weights stocks step.realized)

noncomputable def radiusPath : List Step → (ℝ × ℝ) → ℝ × ℝ
  | [], radii => radii
  | step :: rest, radii => radiusPath rest (nextRadii step.weights radii step.bound)

theorem path_encloses (steps : List Step) (truth candidate radii : ℝ × ℝ)
    (initial : Encloses truth candidate radii) :
    Encloses (exactPath steps truth) (observedPath steps candidate) (radiusPath steps radii) := by
  induction steps generalizing truth candidate radii with
  | nil => exact initial
  | cons step rest ih =>
    exact ih _ _ _ (advance_encloses step.weights truth candidate radii step.prescribed step.realized step.bound
      step.forward step.reverse initial step.compatible)

theorem observed_path_total (steps : List Step) (stocks : ℝ × ℝ) :
    total (observedPath steps stocks) = total stocks := by
  induction steps generalizing stocks with
  | nil => rfl
  | cons step rest ih =>
    change total (observedPath rest (advance step.weights stocks step.realized)) = total stocks
    rw [ih, advance_total]

/-- If the exchange partition includes the crossing, the positive overlap
width integrates exactly by its endpoint mean on each normalized interval. -/
theorem positive_affine_mean (a b : ℝ) (side : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)) :
    (∫ t in (0 : ℝ)..1, max 0 ((1 - t) * a + t * b)) = (max 0 a + max 0 b) / 2 := by
  have unitBounds (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : 0 ≤ t ∧ t ≤ 1 := by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact ht
  rcases side with pos | neg
  · have same (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        max 0 ((1 - t) * a + t * b) = a + t * (b - a) := by
      have bounds := unitBounds t ht
      rw [max_eq_right (add_nonneg (mul_nonneg (sub_nonneg.mpr bounds.2) pos.1) (mul_nonneg bounds.1 pos.2))]
      ring
    calc
      _ = ∫ t in (0 : ℝ)..1, a + t * (b - a) := intervalIntegral.integral_congr same
      _ = _ := by
        rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
          integral_id, intervalIntegral.integral_const, max_eq_right pos.1, max_eq_right pos.2]
        simp only [smul_eq_mul] <;> ring
  · have same (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        max 0 ((1 - t) * a + t * b) = 0 := by
      have bounds := unitBounds t ht
      exact max_eq_left (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bounds.2) neg.1)
        (mul_nonpos_of_nonneg_of_nonpos bounds.1 neg.2))
    calc
      _ = ∫ _t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr same
      _ = _ := by simp [max_eq_left neg.1, max_eq_left neg.2]

#print axioms advance_total
#print axioms advance_encloses
#print axioms path_encloses
#print axioms observed_path_total
#print axioms positive_affine_mean

end SciCert.Dynamics.MovingBoxHistory
