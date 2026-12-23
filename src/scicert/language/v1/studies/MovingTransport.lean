import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Transport on a deforming line mesh

The flux arguments are signed swept volumes in the direction of increasing
cell index. The final estimate concerns a common finite partition of the
numerical cells, the translated tracer segments and the jump strips.
-/

namespace SciCert.Transport.Moving

noncomputable section
open Finset

/-- Geometric conservation for a cell with constant cross section. -/
theorem mesh_width (A xL xR vL vR u dt : ℝ) :
    A * ((xR + vR * dt) - (xL + vL * dt)) =
      A * (xR - xL) + A * dt * (u - vL) - A * dt * (u - vR) := by
  ring

/-- Internal faces cancel even when their signed fluxes change direction. -/
theorem paired_balance (mass flux : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (mass i + flux i - flux (i + 1)) =
      ∑ i ∈ range n, mass i + flux 0 - flux n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

/-- Positive swept volumes take their concentration from the cell to the left. -/
def flux (a left right : ℝ) : ℝ := max a 0 * left - max (-a) 0 * right

/-- The combined outward sweep cannot exceed the old cell volume. -/
theorem nonnegative_step (V a b l c r : ℝ)
    (hl : 0 ≤ l) (hc : 0 ≤ c) (hr : 0 ≤ r) (cfl : max (-a) 0 + max b 0 ≤ V) :
    0 ≤ V * c + flux a l c - flux b c r := by
  have h1 := mul_nonneg (sub_nonneg.mpr cfl) hc
  have h2 := mul_nonneg (le_max_right a 0) hl
  have h3 := mul_nonneg (le_max_right (-b) 0) hr
  unfold flux
  linarith

private theorem flux_same (a c : ℝ) : flux a c c = a * c := by
  unfold flux
  rcases le_total 0 a with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

/-- The cell update preserves uniform concentration for arbitrary face speeds. -/
theorem uniform_state (V V' a b c : ℝ) (geometry : V' = V + a - b) :
    V * c + flux a c c - flux b c c = V' * c := by
  rw [flux_same, flux_same, geometry]
  ring

/-- Endpoint bounds on normalized widths extend to every intermediate mesh. -/
theorem width_growth (w₀ w₁ L₀ L₁ G t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hL : 0 < L₀) (hL' : 0 < L₁) (hG : 1 ≤ G) (hw : 0 ≤ w₀)
    (hend : w₁ / L₁ ≤ G * (w₀ / L₀)) :
    ((1-t)*w₀ + t*w₁) / ((1-t)*L₀ + t*L₁) ≤ G * (w₀ / L₀) := by
  have hstart : w₀ / L₀ ≤ G * (w₀ / L₀) :=
    le_mul_of_one_le_left (div_nonneg hw hL.le) hG
  have h : 0 < (1-t)*L₀ + t*L₁ := by
    rcases ht.eq_or_lt with rfl | h
    · simpa using hL
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hL.le) (mul_pos h hL')
  apply (div_le_iff₀ h).mpr
  have h0 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hstart) (sub_nonneg.mpr ht')
  have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL').mp hend) ht
  linarith

def jump (b x : ℝ) : ℝ := if b ≤ x then 1 else 0
def strip (b lo hi x : ℝ) : ℝ := if b + lo ≤ x ∧ x ≤ b + hi then 1 else 0

/-- A jump can affect a label only in the region swept by the relative motion. -/
theorem swept_jump (b x d lo hi : ℝ) (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hd : lo ≤ d ∧ d ≤ hi) :
    |jump b x - jump b (x-d)| ≤ strip b lo hi x := by
  unfold jump strip
  split_ifs <;> simp <;> grind

def profile {J : Type*} [Fintype J] (base : ℝ) (a b : J → ℝ) (x : ℝ) : ℝ :=
  base + ∑ j, a j * jump (b j) x

/-- Error over the whole mesh. On a common partition, w and v are normalized
lengths before and after motion, x is the old characteristic coordinate, d the
relative displacement, c the frozen cell value, a the signed jumps and b their
locations. Each strip occupies at most (hi-lo)/L of the initial length. -/
theorem mean_error_bound {I J : Type*} [Fintype I] [Fintype J]
    (w v x d c : I → ℝ) (a b : J → ℝ) (base lo hi L G : ℝ)
    (hl : lo ≤ 0) (hh : 0 ≤ hi) (hL : 0 < L) (hG : 0 ≤ G)
    (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) (hv : ∀ i, 0 ≤ v i)
    (growth : ∀ i, v i ≤ G * w i)
    (cover : ∀ j, (∑ i, w i * strip (b j) lo hi (x i)) * L ≤ hi-lo) :
    ∑ i, v i * |c i - profile base a b (x i - d i)| ≤
      G * (∑ i, w i * |c i - profile base a b (x i)| + (∑ j, |a j|) * ((hi-lo)/L)) := by
  have pointwise (i : I) :
      |c i - profile base a b (x i - d i)| ≤
      |c i - profile base a b (x i)| + ∑ j, |a j| * strip (b j) lo hi (x i) := by
    apply le_trans (abs_sub_le _ (profile base a b (x i)) _)
    apply add_le_add le_rfl
    unfold profile
    rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro j _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (swept_jump _ _ _ _ _ hl hh (hd i)) (abs_nonneg _)
  have weighted :
      ∑ i, w i * (∑ j, |a j| * strip (b j) lo hi (x i)) ≤ (∑ j, |a j|) * ((hi-lo)/L) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm, sum_mul]
    apply sum_le_sum
    intro j _
    apply le_trans _ (mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr (cover j)) (abs_nonneg (a j)))
    rw [Finset.mul_sum]
    exact le_of_eq (sum_congr rfl (fun i _ => mul_left_comm _ _ _))
  calc
    _ ≤ ∑ i, G * (w i * (|c i - profile base a b (x i)| +
          ∑ j, |a j| * strip (b j) lo hi (x i))) := by
        apply sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul (growth i) (pointwise i) (abs_nonneg _) ((hv i).trans (growth i))
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hG
        simp_rw [mul_add, sum_add_distrib]
        exact add_le_add le_rfl weighted

/-- The model, comparison and instrument allowances add without independence. -/
theorem observed_goal (truth numerical reading physical err discrepancy radius goal : ℝ)
    (henclose : |truth - numerical| ≤ err) (hcompare : |numerical - reading| ≤ discrepancy)
    (hsensor : |reading - physical| ≤ radius) (hbudget : err + discrepancy + radius ≤ goal) :
    |truth - physical| ≤ goal := by
  apply le_trans (abs_sub_le _ reading _)
  apply le_trans _ hbudget
  exact add_le_add ((abs_sub_le _ numerical _).trans (add_le_add henclose hcompare)) hsensor

end
end SciCert.Transport.Moving

#print axioms SciCert.Transport.Moving.mesh_width
#print axioms SciCert.Transport.Moving.paired_balance
#print axioms SciCert.Transport.Moving.nonnegative_step
#print axioms SciCert.Transport.Moving.uniform_state
#print axioms SciCert.Transport.Moving.width_growth
#print axioms SciCert.Transport.Moving.swept_jump
#print axioms SciCert.Transport.Moving.mean_error_bound
#print axioms SciCert.Transport.Moving.observed_goal
