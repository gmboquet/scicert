import SciCert.UQ.CoupledHistoryFlow

/-! Continuous trajectories of an original coupled law on a fixed elapsed horizon. -/
namespace SciCert.UQ.CoupledHistoryFlow

open scoped BigOperators

/-- The original component derivative, evaluated on one trajectory and nuisance assignment. -/
noncomputable def Law.physicalRhs {n d} (l : Law n d) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (i : Fin d) (t : ℝ) : ℝ :=
  (∑ j, (l.matrix i j : ℝ) * Y t j) + (l.forcing i).value z

/-- The initial-value integral equation in elapsed physical time. -/
structure Law.Equation {n d} (l : Law n d) (T : ℝ) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) : Prop where
  initial : ∀ i, Y 0 i = (l.initial i).value z
  continuous : ∀ i, ContinuousOn (fun t => Y t i) (Set.Icc 0 T)
  equation : ∀ i t, t ∈ Set.Icc 0 T →
    Y t i = (l.initial i).value z + ∫ u in (0 : ℝ)..t, l.physicalRhs z Y i u

private theorem rhs_continuous {n d} (l : Law n d) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (T : ℝ) (cont : ∀ j, ContinuousOn (fun t => Y t j) (Set.Icc 0 T)) (i : Fin d) :
    ContinuousOn (l.physicalRhs z Y i) (Set.Icc 0 T) := by
  unfold Law.physicalRhs
  apply ContinuousOn.add _ continuousOn_const
  apply continuousOn_finset_sum
  exact fun j _ => continuousOn_const.mul (cont j)

/-- Join a mesh-local integral in its elapsed coordinate to the integral before that mesh node. -/
private theorem integral_append (f : ℝ → ℝ) {T s u : ℝ} (cont : ContinuousOn f (Set.Icc 0 T))
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hend : s + u ≤ T) :
    (∫ t in (0 : ℝ)..s, f t) + (∫ t in (0 : ℝ)..u, f (s + t)) =
      ∫ t in (0 : ℝ)..(s + u), f t := by
  have hsEnd : s ≤ s + u := le_add_of_nonneg_right hu
  rw [intervalIntegral.integral_comp_add_left f s, add_zero]
  apply intervalIntegral.integral_add_adjacent_intervals
  · exact (cont.mono (Set.Icc_subset_Icc le_rfl (hsEnd.trans hend))).intervalIntegrable_of_Icc hs
  · exact (cont.mono (Set.Icc_subset_Icc hs hend)).intervalIntegrable_of_Icc hsEnd

theorem Law.physical_iff_equation {n d} (l : Law n d) (h : ℚ) (steps : Nat)
    (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (hh : 0 < h) :
    l.Physical h steps z Y ↔ l.Equation ((steps : ℝ) * h) z Y := by
  have hnonneg : (0 : ℝ) ≤ h := by exact_mod_cast hh.le
  constructor
  · intro sol
    refine ⟨sol.initial, sol.continuous, ?_⟩
    have throughNode : ∀ k : Nat, k ≤ steps → ∀ i (t : ℝ), t ∈ Set.Icc 0 ((k : ℝ) * h) →
        Y t i = (l.initial i).value z + ∫ u in (0 : ℝ)..t, l.physicalRhs z Y i u := by
      intro k
      induction k with
      | zero =>
        intro _ i t ht
        have ht0 : t ≤ 0 := by simpa using ht.2
        obtain rfl := le_antisymm ht0 ht.1
        simpa using sol.initial i
      | succ k ih =>
        intro hk i t ht
        let s := (k : ℝ) * (h : ℝ)
        have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg k) hnonneg
        have hk' : k < steps := hk
        by_cases hts : t ≤ s
        · exact ih hk'.le i t ⟨ht.1, hts⟩
        · have hu : 0 ≤ t - s := sub_nonneg.mpr (le_of_not_ge hts)
          have hu' : t - s ≤ h := by
            have hi : t ≤ s + h := by simpa [s, Nat.cast_succ, add_mul] using ht.2
            linarith
          have tEnd : t ≤ (steps : ℝ) * h :=
            ht.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hnonneg)
          have anchor := ih hk'.le i s ⟨hs, le_rfl⟩
          have localEq := sol.equation k hk' i (t - s) ⟨hu, hu'⟩
          change Y (s + (t - s)) i = Y s i + ∫ u in (0 : ℝ)..(t - s), l.physicalRhs z Y i (s + u)
            at localEq
          have finish : s + (t - s) = t := by ring
          have join := integral_append (l.physicalRhs z Y i) (rhs_continuous l z Y _ sol.continuous i)
            hs hu (show s + (t - s) ≤ (steps : ℝ) * h by simpa only [finish] using tEnd)
          calc
            Y t i = Y s i + ∫ u in (0 : ℝ)..(t - s), l.physicalRhs z Y i (s + u) := by
              simpa only [finish] using localEq
            _ = _ := by rw [anchor, add_assoc ((l.initial i).value z) _ _, join, finish]
    exact throughNode steps le_rfl
  · intro sol
    refine ⟨sol.initial, sol.continuous, ?_⟩
    intro k hk i u hu
    let s := (k : ℝ) * (h : ℝ)
    have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg k) hnonneg
    have hend : s + u ≤ (steps : ℝ) * h := by
      calc
        s + u ≤ s + h := add_le_add_left hu.2 s
        _ = ((k + 1 : Nat) : ℝ) * h := by simp [s, Nat.cast_add, add_mul]
        _ ≤ (steps : ℝ) * h := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show k + 1 ≤ steps from hk)) hnonneg
    have anchor := sol.equation i s ⟨hs, (le_add_of_nonneg_right hu.1).trans hend⟩
    have join := integral_append (l.physicalRhs z Y i) (rhs_continuous l z Y _ sol.continuous i) hs hu.1 hend
    change Y (s + u) i = Y s i + ∫ v in (0 : ℝ)..u, l.physicalRhs z Y i (s + v)
    calc
      Y (s + u) i = (l.initial i).value z + ∫ t in (0 : ℝ)..(s + u), l.physicalRhs z Y i t :=
        sol.equation i (s + u) ⟨add_nonneg hs hu.1, hend⟩
      _ = _ := by rw [anchor, add_assoc ((l.initial i).value z) _ _, join]

/-- Changing the positive mesh width at a fixed horizon preserves every physical trajectory. -/
theorem Law.physical_mesh_invariant {n d} (l : Law n d) (h₁ h₂ : ℚ) (s₁ s₂ : Nat)
    (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (p₁ : 0 < h₁) (p₂ : 0 < h₂)
    (same : (s₁ : ℚ) * h₁ = (s₂ : ℚ) * h₂) :
    l.Physical h₁ s₁ z Y ↔ l.Physical h₂ s₂ z Y := by
  have timeEq : (s₁ : ℝ) * (h₁ : ℝ) = (s₂ : ℝ) * (h₂ : ℝ) := by exact_mod_cast same
  rw [l.physical_iff_equation h₁ s₁ z Y p₁, l.physical_iff_equation h₂ s₂ z Y p₂, timeEq]

#print axioms Law.physical_iff_equation
#print axioms Law.physical_mesh_invariant
end SciCert.UQ.CoupledHistoryFlow
