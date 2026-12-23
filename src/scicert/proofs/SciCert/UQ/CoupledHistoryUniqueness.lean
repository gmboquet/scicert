import SciCert.UQ.CoupledHistoryEquation
import SciCert.UQ.CoupledHistoryProbe

/-! Two physical histories of one coupled law with the same nuisance
assignment coincide on their full registered elapsed-time horizon. -/
namespace SciCert.UQ.CoupledHistoryFlow

open scoped BigOperators

private theorem unique_on_step {n d} (l : Law n d) (h : ℚ) (steps k : Nat) (z : Fin n → ℝ)
    (Y₁ Y₂ : ℝ → Fin d → ℝ) (hh : 0 < h) (ok : l.admissible h) (hk : k < steps)
    (first : l.Physical h steps z Y₁) (second : l.Physical h steps z Y₂)
    (initial : Y₁ ((k : ℝ)*h) = Y₂ ((k : ℝ)*h)) (u : ℝ) (hu : u ∈ Set.Icc 0 (h : ℝ)) :
    Y₁ ((k : ℝ)*h+u) = Y₂ ((k : ℝ)*h+u) := by
  let a : ℝ := (k : ℝ)*h
  let X := fun (t : ℝ) (j : Fin d) => Y₁ (a+t) j-Y₂ (a+t) j
  let A := fun i j => (l.matrix i j : ℝ)
  let scale := fun i => (l.scale i : ℝ)
  let zero := fun _ : Fin d => (0 : ℝ)
  let rhs := fun (Y : ℝ → Fin d → ℝ) (i : Fin d) (t : ℝ) => l.physicalRhs z Y i (a+t)
  have hnonneg : (0 : ℝ) ≤ h := by exact_mod_cast hh.le
  have maps : Set.MapsTo (fun t : ℝ => a+t) (Set.Icc 0 (h : ℝ)) (Set.Icc 0 ((steps : ℝ)*h)) := by
    intro t ht
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hnonneg) ht.1,?_⟩
    have next : (k : ℝ)+1 ≤ steps := by exact_mod_cast (show k+1 ≤ steps from hk)
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_right next hnonneg,ht.2]
  have translated (Y : ℝ → Fin d → ℝ) (sol : l.Physical h steps z Y) (j : Fin d) :
      ContinuousOn (fun t => Y (a+t) j) (Set.Icc 0 (h : ℝ)) :=
    (sol.continuous j).comp (continuous_const.add continuous_id).continuousOn maps
  have rhsCont (Y : ℝ → Fin d → ℝ) (sol : l.Physical h steps z Y) (j : Fin d) :
      ContinuousOn (rhs Y j) (Set.Icc 0 (h : ℝ)) := by
    apply ContinuousOn.add _ continuousOn_const
    exact continuousOn_finset_sum _ fun i _ => continuousOn_const.mul (translated Y sol i)
  have continuousX (j : Fin d) : ContinuousOn (fun t => X t j) (Set.Icc 0 (h : ℝ)) :=
    (translated Y₁ first j).sub (translated Y₂ second j)
  have ode (j : Fin d) (t : ℝ) (ht : t ∈ Set.Icc 0 (h : ℝ)) :
      X t j = X 0 j + ∫ v in (0:ℝ)..t, (∑ i, A j i*X v i) + zero j := by
    have eq₁ : Y₁ (a+t) j = Y₁ a j + ∫ v in (0:ℝ)..t, rhs Y₁ j v := first.equation k hk j t ht
    have eq₂ : Y₂ (a+t) j = Y₂ a j + ∫ v in (0:ℝ)..t, rhs Y₂ j v := second.equation k hk j t ht
    have sub : Set.Icc 0 t ⊆ Set.Icc 0 (h : ℝ) := Set.Icc_subset_Icc_right ht.2
    have integral : (∫ v in (0:ℝ)..t, (∑ i, A j i*X v i) + zero j) =
        (∫ v in (0:ℝ)..t, rhs Y₁ j v) - ∫ v in (0:ℝ)..t, rhs Y₂ j v := by
      rw [← intervalIntegral.integral_sub (((rhsCont Y₁ first j).mono sub).intervalIntegrable_of_Icc ht.1)
        (((rhsCont Y₂ second j).mono sub).intervalIntegrable_of_Icc ht.1)]
      apply intervalIntegral.integral_congr
      intro v _
      simp only [A,X,zero,rhs,Law.physicalRhs,mul_sub,Finset.sum_sub_distrib,add_zero]
      ring
    rw [integral]
    simp only [X,add_zero,eq₁,eq₂]
    ring
  have hs (i : Fin d) : 0 < scale i := by dsimp only [scale]; exact_mod_cast l.scale_pos i
  have slope (i : Fin d) : zero i = (∑ j, A i j*zero j)+zero i := by simp [zero]
  have defect (i : Fin d) : |∑ j, A i j*zero j| ≤ scale i*0 := by simp [zero]
  have start (i : Fin d) : |X 0 i-zero i| ≤ scale i*0 := by
    have same : Y₁ a i = Y₂ a i := congrFun initial i
    simp [X,zero,same]
  funext i
  have bound : |X u i| ≤ 0 := by
    cases mode : l.dissipative with
    | true =>
      have margin : 0 ≤ l.margin := by simpa [Law.admissible,mode] using ok
      have b := CoupledFlowCalculus.nonexpansive_step_bound A zero zero zero scale X h 0 0
        hnonneg le_rfl le_rfl hs (l.nonexpansive_row_bound margin)
        slope defect start continuousX ode i u hu
      simpa [zero] using b
    | false =>
      have short : h*l.growth < 1 := by simpa [Law.admissible,mode] using ok
      have growth : (0 : ℝ) ≤ l.growth := by exact_mod_cast (max_nonneg _ : 0 ≤ l.growth)
      have b := CoupledFlowCalculus.step_bound A zero zero zero scale X h 0 l.growth 0
        hnonneg le_rfl growth le_rfl hs (by exact_mod_cast short) l.row_bound
        slope defect start continuousX ode i u hu
      simpa [zero] using b
  exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

/-- Equal original initial data and forcing determine the trajectory on the
closed elapsed-time horizon, including the terminal mesh node. -/
theorem Law.physical_unique {n d} (l : Law n d) (h : ℚ) (steps : Nat) (z : Fin n → ℝ)
    (Y₁ Y₂ : ℝ → Fin d → ℝ) (hh : 0 < h) (ok : l.admissible h)
    (first : l.Physical h steps z Y₁) (second : l.Physical h steps z Y₂) :
    Set.EqOn Y₁ Y₂ (Set.Icc 0 ((steps : ℝ)*h)) := by
  have same0 : Y₁ 0 = Y₂ 0 := funext fun i => (first.initial i).trans (second.initial i).symm
  have nodes (k : Nat) (hk : k ≤ steps) : Y₁ ((k : ℝ)*h) = Y₂ ((k : ℝ)*h) := by
    induction k with
    | zero => simpa using same0
    | succ k ih =>
      have prev : k < steps := hk
      have endOfStep := unique_on_step l h steps k z Y₁ Y₂ hh ok prev first second (ih prev.le)
        (h : ℝ) ⟨by exact_mod_cast hh.le, le_rfl⟩
      simpa only [Nat.cast_succ,add_mul,one_mul] using endOfStep
  intro t ht
  by_cases hn : 0 < steps
  · obtain ⟨k,hk,lo,hi⟩ := mesh_cover (h : ℝ) (by exact_mod_cast hh) steps hn t ht
    have inside : t-(k : ℝ)*h ∈ Set.Icc 0 (h : ℝ) := ⟨sub_nonneg.mpr lo,by linarith⟩
    have result := unique_on_step l h steps k z Y₁ Y₂ hh ok hk first second (nodes k hk.le) _ inside
    have elapsed : (k : ℝ)*h+(t-(k : ℝ)*h) = t := by ring
    simpa only [elapsed] using result
  · have noSteps : steps = 0 := by omega
    have zeroTime : t = 0 := le_antisymm (by simpa [noSteps] using ht.2) ht.1
    simpa only [zeroTime] using same0

#print axioms Law.physical_unique
end SciCert.UQ.CoupledHistoryFlow
