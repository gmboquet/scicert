import SciCert.Dynamics.ForcedMultirateContinuous
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The finite affine Taylor recurrence leaves only the highest-degree ODE
residual. The rational certificate uses the same two-coordinate model as the
original forced-trajectory checker. -/
namespace SciCert.Dynamics.AffineTaylorDefect

open SciCert.Dynamics.ForcedMultirateHistory
open Set

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def polynomial (c : ℕ → E) (degree : ℕ) (t : ℝ) : E :=
  ∑ k ∈ Finset.range (degree + 1), t ^ k • c k

theorem polynomial_zero (c : ℕ → E) (degree : ℕ) : polynomial c degree 0 = c 0 := by
  unfold polynomial
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ nonzero
    simp [zero_pow nonzero]
  · simp

private theorem polynomial_derivative (c : ℕ → E) (degree : ℕ) (t : ℝ) :
    HasDerivAt (polynomial c degree)
      (∑ k ∈ Finset.range degree, t ^ k • ((k + 1 : ℝ) • c (k + 1))) t := by
  have terms : ∀ k ∈ Finset.range degree,
      HasDerivAt (fun u : ℝ => u ^ (k + 1) • c (k + 1))
        (t ^ k • ((k + 1 : ℝ) • c (k + 1))) t := by
    intro k _
    convert (hasDerivAt_pow (k + 1) t).smul_const (c (k + 1)) using 1
    simp [smul_smul, mul_comm]
  have sum := HasDerivAt.fun_sum terms
  convert (hasDerivAt_const t (c 0)).add sum using 1
  · ext u
    simp [polynomial, Finset.sum_range_succ', add_comm]
  · exact (zero_add _).symm

/-- The ODE derivative differs from the affine field by one term. The
positive degree retains the constant forcing contribution in the recurrence. -/
theorem recurrence_hasDerivAt (A : E →ₗ[ℝ] E) (b : E) (c : ℕ → E)
    (degree : ℕ) (positive : 0 < degree)
    (recurrence : ∀ k < degree, (k + 1 : ℝ) • c (k + 1) = A (c k) + if k = 0 then b else 0)
    (t : ℝ) : HasDerivAt (polynomial c degree)
      (A (polynomial c degree t) + b - t ^ degree • A (c degree)) t := by
  convert polynomial_derivative c degree t using 1
  simp only [polynomial, Finset.sum_range_succ, map_add, map_sum, map_smul]
  have recurrence_sum :
      ∑ k ∈ Finset.range degree, t ^ k • ((k + 1 : ℝ) • c (k + 1)) =
        (∑ k ∈ Finset.range degree, t ^ k • A (c k)) + b := by
    have terms : ∀ k ∈ Finset.range degree,
        t ^ k • ((k + 1 : ℝ) • c (k + 1)) =
          t ^ k • A (c k) + if k = 0 then b else 0 := by
      intro k hk
      rw [recurrence k (Finset.mem_range.mp hk), smul_add]
      split <;> simp_all
    rw [Finset.sum_congr rfl terms, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hn
      simp [hn]
    · simp [Finset.mem_range, positive]
  rw [recurrence_sum]
  abel

end Polynomial

/-- The constant-forcing field's linear part. -/
noncomputable def linearPart (m : Model) : RealPoint →ₗ[ℝ] RealPoint where
  toFun p := ((m.slow.selfRate : ℝ) * p.1 + (m.slow.otherRate : ℝ) * p.2,
    (m.fast.selfRate : ℝ) * p.2 + (m.fast.otherRate : ℝ) * p.1)
  map_add' a b := by
    ext <;> simp <;> ring
  map_smul' r p := by
    ext <;> simp <;> ring

private theorem forcedField_eq (m : Model) (slow : Bool) (additive : ℝ) (p : RealPoint) :
    m.forcedField slow additive p = linearPart m p + m.forcedField slow additive 0 := by
  cases slow <;> ext <;> simp [Model.forcedField, Model.field, Model.nominalOffset, Rate.evalReal,
    linearPart]

/-- The rational operation that supplies the highest coefficient's residual. -/
def rationalLinearPart (m : Model) (c : Point) : Point :=
  ⟨m.slow.selfRate * c.slow + m.slow.otherRate * c.fast,
    m.fast.selfRate * c.fast + m.fast.otherRate * c.slow⟩

private theorem rationalLinearPart_cast (m : Model) (c : Point) :
    (rationalLinearPart m c).real = linearPart m c.real := by
  simp [rationalLinearPart, Point.real, linearPart]

/-- Exact rational constants for the declared forced component. -/
def constantTerm (m : Model) (slow : Bool) (additive : ℚ) : Point :=
  if slow then ⟨additive, m.fast.offset⟩ else ⟨m.slow.offset, additive⟩

private theorem constantTerm_cast (m : Model) (slow : Bool) (additive : ℚ) :
    (constantTerm m slow additive).real = m.forcedField slow (additive : ℝ) 0 := by
  cases slow <;> simp [constantTerm, Point.real, Model.forcedField, Model.field,
    Model.nominalOffset, Rate.evalReal]

/-- A checker need only compare each decoded rational coefficient with the
previous coefficient and the original model, without accepting a claimed
real polynomial or residual. -/
def Recurrence (m : Model) (slow : Bool) (additive : ℚ) (c : ℕ → Point) (degree : ℕ) : Prop :=
  ∀ k ∈ Finset.range degree,
    let a := rationalLinearPart m (c k)
    let b : Point := if k = 0 then constantTerm m slow additive else ⟨0, 0⟩
    (k + 1 : ℚ) * (c (k + 1)).slow = a.slow + b.slow ∧
      (k + 1 : ℚ) * (c (k + 1)).fast = a.fast + b.fast

instance (m : Model) (slow : Bool) (additive : ℚ) (c : ℕ → Point) (degree : ℕ) :
    Decidable (Recurrence m slow additive c degree) := by
  unfold Recurrence
  infer_instance

/-- The derivative of the exact polynomial defined by the decoded point
coefficients has the claimed terminal residual under the original field. -/
theorem decoded_hasDerivAt (m : Model) (slow : Bool) (additive : ℚ) (c : ℕ → Point)
    (degree : ℕ) (positive : 0 < degree) (checked : Recurrence m slow additive c degree) (t : ℝ) :
    HasDerivAt (polynomial (fun k => (c k).real) degree)
      (m.forcedField slow (additive : ℝ) (polynomial (fun k => (c k).real) degree t) -
        t ^ degree • (rationalLinearPart m (c degree)).real) t := by
  rw [forcedField_eq, rationalLinearPart_cast]
  apply recurrence_hasDerivAt _ _ _ degree positive _ t
  intro k hk
  let b : Point := if k = 0 then constantTerm m slow additive else ⟨0, 0⟩
  have b_cast : b.real = if k = 0 then m.forcedField slow (additive : ℝ) 0 else 0 := by
    by_cases initial : k = 0
    · simpa [b, initial] using constantTerm_cast m slow additive
    · simp [b, initial, Point.real]
  obtain ⟨first, second⟩ := checked k (Finset.mem_range.mpr hk)
  change (k + 1 : ℚ) * (c (k + 1)).slow = (rationalLinearPart m (c k)).slow + b.slow at first
  change (k + 1 : ℚ) * (c (k + 1)).fast = (rationalLinearPart m (c k)).fast + b.fast at second
  rw [← rationalLinearPart_cast, ← b_cast]
  apply Prod.ext
  · change (k + 1 : ℝ) * ((c (k + 1)).slow : ℝ) =
      ((rationalLinearPart m (c k)).slow : ℝ) + (b.slow : ℝ)
    exact_mod_cast first
  · change (k + 1 : ℝ) * ((c (k + 1)).fast : ℝ) =
      ((rationalLinearPart m (c k)).fast : ℝ) + (b.fast : ℝ)
    exact_mod_cast second

/-- Exact rational upper bound on the residual max norm over the full
nonnegative elapsed-time interval. -/
def defectBound (m : Model) (degree : ℕ) (terminal : Point) (duration : ℚ) : ℚ :=
  let a := rationalLinearPart m terminal
  max |a.slow| |a.fast| * duration ^ degree

/-- The derivative and its computable defect bound can be passed directly to
`dist_le_of_approx_trajectories_ODE` for the registered affine field. -/
theorem decoded_defect_bound (m : Model) (slow : Bool) (additive : ℚ) (c : ℕ → Point)
    (degree : ℕ) (positive : 0 < degree) (checked : Recurrence m slow additive c degree)
    (duration : ℚ) {t : ℝ} (within : t ∈ Icc 0 (duration : ℝ)) :
    ∃ derivative, HasDerivAt (polynomial (fun k => (c k).real) degree) derivative t ∧
      dist derivative (m.forcedField slow (additive : ℝ) (polynomial (fun k => (c k).real) degree t)) ≤
        (defectBound m degree (c degree) duration : ℝ) := by
  refine ⟨_, decoded_hasDerivAt m slow additive c degree positive checked t, ?_⟩
  let field := m.forcedField slow (additive : ℝ) (polynomial (fun k => (c k).real) degree t)
  let tail := t ^ degree • (rationalLinearPart m (c degree)).real
  change dist (field - tail) field ≤ _
  rw [dist_eq_norm, show (field - tail) - field = -tail by abel, norm_neg]
  change ‖t ^ degree • (rationalLinearPart m (c degree)).real‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg within.1 _)]
  simp only [defectBound, Point.real, Prod.norm_def, Real.norm_eq_abs, Rat.cast_mul, Rat.cast_max,
    Rat.cast_abs, Rat.cast_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ within.1 within.2 degree) (le_max_of_le_left (abs_nonneg _))

#print axioms polynomial_zero
#print axioms recurrence_hasDerivAt
#print axioms decoded_hasDerivAt
#print axioms decoded_defect_bound

end SciCert.Dynamics.AffineTaylorDefect
