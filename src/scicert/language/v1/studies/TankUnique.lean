import TankRange

/-!
Uniqueness for the quadratic transfer equations. The upper store is decreasing.
Before it could reach zero, the squared distance to the analytic solution can
only decrease. Hence it stays positive, and conservation fixes the other store.
-/
namespace SciCert.Dynamics.TankRange

open Set

private theorem positive_upper {k t : ℝ} (hk : 0 < k) (ht : 0 ≤ t) : 0 < upper k t :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hk.le ht))

theorem unique_upper {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T)
    (y : ℝ → ℝ) (cy : ContinuousOn y (Icc 0 T)) (initial : y 0 = 1)
    (drain : ∀ t ∈ Ioo 0 T, HasDerivAt y (-(k * y t ^ 2)) t) :
    y T = upper k T := by
  have decreasing : AntitoneOn y (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -(k * y t ^ 2))
      (convex_Icc _ _) cy
    · rw [interior_Icc]
      exact fun t ht => (drain t ht).hasDerivWithinAt
    · exact fun t _ => neg_nonpos.mpr (mul_nonneg hk.le (sq_nonneg _))
  have agree (u : ℝ) (hu : u ∈ Icc 0 T) (nonneg : 0 ≤ y u) : y u = upper k u := by
    let d := fun t => (y t - upper k t) ^ 2
    have c : ContinuousOn (upper k) (Icc 0 T) :=
      fun t ht => (derivative hk ht.1).continuousAt.continuousWithinAt
    have dist : AntitoneOn d (Icc 0 u) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t => -(2 * k * (y t + upper k t) * (y t - upper k t) ^ 2))
        (convex_Icc _ _) (((cy.sub c).pow 2).mono (Icc_subset_Icc_right hu.2))
      · rw [interior_Icc]
        intro t ht
        have deriv := ((drain t (Ioo_subset_Ioo_right hu.2 ht)).sub
          (derivative hk ht.1.le)).pow 2
        have coeff : (↑(2 : ℕ) : ℝ) * (y - upper k) t ^ (2 - 1 : ℕ) *
            (-(k * y t ^ 2) - speed k t) =
            -(2 * k * (y t + upper k t) * (y t - upper k t) ^ 2) := by
          simp only [speed, Pi.sub_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
          ring
        rw [coeff] at deriv
        exact deriv.hasDerivWithinAt
      · rw [interior_Icc]
        intro t ht
        have yt := nonneg.trans (decreasing ⟨ht.1.le, ht.2.le.trans hu.2⟩ hu ht.2.le)
        exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hk.le)
          (add_nonneg yt (positive_upper hk ht.1.le).le)) (sq_nonneg _))
    have bound := dist ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1
    have zero : d 0 = 0 := by simp [d, initial, upper]
    rw [zero] at bound
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bound (sq_nonneg _)))
  apply agree T ⟨hT, le_rfl⟩
  by_contra! neg
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' hT cy
    (show 0 ∈ Icc (y T) (y 0) from ⟨neg.le, by rw [initial]; exact zero_le_one⟩)
  have positive := positive_upper hk hu.1
  rw [← agree u hu hz.ge, hz] at positive
  exact lt_irrefl _ positive

theorem unique_solution {k T : ℝ} (hk : 0 < k) (hT : 0 ≤ T)
    (y z : ℝ → ℝ) (cy : ContinuousOn y (Icc 0 T)) (cz : ContinuousOn z (Icc 0 T))
    (y₀ : y 0 = 1) (z₀ : z 0 = 0)
    (drain : ∀ t ∈ Ioo 0 T, HasDerivAt y (-(k * y t ^ 2)) t)
    (receive : ∀ t ∈ Ioo 0 T, HasDerivAt z (k * y t ^ 2) t) :
    y T = upper k T ∧ z T = 1 - upper k T := by
  have first := unique_upper hk hT y cy y₀ drain
  refine ⟨first, ?_⟩
  rcases hT.eq_or_lt with zero | positive
  · rw [← zero]
    simp [z₀, upper]
  have stationary : ∀ t ∈ Ioo 0 T, HasDerivAt (fun u => y u + z u) 0 t := by
    intro t ht
    simpa only [neg_add_cancel] using (drain t ht).add (receive t ht)
  obtain ⟨t, ht, slope⟩ := exists_hasDerivAt_eq_slope
    (fun u => y u + z u) (fun _ => 0) positive (cy.add cz) stationary
  rw [sub_zero, eq_div_iff positive.ne'] at slope
  linarith only [first, y₀, z₀, slope]

/-- A checked row bounds its component for every solution of the stated initial
    value problem. No derivative-range or tube assumptions are required here. -/
theorem solution_endpoint (r : Sample) (checked : r.valid = true)
    (y z : ℝ → ℝ)
    (cy : ContinuousOn y (Icc 0 ((r.t : ℝ) + r.step.h)))
    (cz : ContinuousOn z (Icc 0 ((r.t : ℝ) + r.step.h)))
    (y₀ : y 0 = 1) (z₀ : z 0 = 0)
    (drain : ∀ t ∈ Ioo 0 ((r.t : ℝ) + r.step.h), HasDerivAt y (-(r.k * y t ^ 2)) t)
    (receive : ∀ t ∈ Ioo 0 ((r.t : ℝ) + r.step.h), HasDerivAt z (r.k * y t ^ 2) t) :
    r.step.result.Covers (if r.lower then z (r.t + (r.step.h : ℝ)) else y (r.t + (r.step.h : ℝ))) := by
  have bounds := endpoint r checked
  unfold Sample.valid verified at checked
  dsimp only at checked
  rw [Bool.and_eq_true] at checked
  have signs := of_decide_eq_true checked.2
  have hk : (0 : ℝ) < r.k := by exact_mod_cast signs.1
  have ht : (0 : ℝ) ≤ r.t := by exact_mod_cast signs.2.1
  have width : r.normalized.h = r.step.h := by cases hx : r.lower <;> simp [Sample.normalized, hx]
  have wh : (0 : ℚ) < r.normalized.h := (of_decide_eq_true checked.1).1
  rw [width] at wh
  have hh : (0 : ℝ) < r.step.h := by exact_mod_cast wh
  obtain ⟨first, second⟩ := unique_solution hk (add_nonneg ht hh.le) y z cy cz y₀ z₀ drain receive
  rw [first, second]
  exact bounds

end SciCert.Dynamics.TankRange
