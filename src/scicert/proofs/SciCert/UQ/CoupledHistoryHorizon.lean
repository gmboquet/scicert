import SciCert.UQ.CoupledHistoryEquation
import SciCert.UQ.CoupledMeshTrace

/-! Finite-horizon error bounds for a registered trajectory. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open SciCert.Statistics
open CoupledHistoryFlow

/-- Largest bound on the scaled slope of the Euler defect over the recorded mesh. -/
def meshPeakDefect (mesh : List (ℚ × ℚ × ℚ × ℚ × ℚ)) : ℚ :=
  maximum (mesh.map fun row => row.2.2.1)

theorem World.defect_le_meshPeak {n} (w : World n) (k : Nat) (hk : k < w.steps) :
    w.law.defect w.box w.h k ≤ meshPeakDefect w.mesh := by
  unfold meshPeakDefect World.mesh
  apply le_maximum
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩

theorem World.dissipative_node_cap {n} (w : World n)
    (mode : w.law.dissipative = true) (positive : 0 < w.law.margin) (k : Nat) (hk : k ≤ w.steps) :
    w.law.errors w.box w.h k ≤ w.h * meshPeakDefect w.mesh / w.law.margin :=
  w.law.dissipative_prefix_bound w.box w.h _ mode positive w.positiveStep.le (max_nonneg _) k
    (fun j hj => w.defect_le_meshPeak j (lt_of_lt_of_le hj hk))

/-- A single scaled error radius covers all times and all registered state components.
Multiplication by the component scale restores its physical units. -/
theorem World.horizon_bound_of_terminal_cap {n} (w : World n) (cap : ℚ)
    (terminal : w.law.errors w.box w.h w.steps ≤ cap)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Physical w.h w.steps z Y)
    (t : ℝ) (ht : t ∈ Set.Icc 0 ((w.steps : ℝ) * w.h)) (i : Fin w.states.length) :
    |Y t i - w.law.interpolant w.h z w.steps t i| ≤
      (w.law.scale i : ℝ) * (cap : ℝ) := by
  obtain ⟨k, hk, hstart, hend⟩ :=
    mesh_cover (w.h : ℝ) (by exact_mod_cast w.positiveStep) w.steps w.targetProbe.horizon t ht
  let u := t - (k : ℝ) * w.h
  have elapsed : u ∈ Set.Icc 0 (w.h : ℝ) := ⟨sub_nonneg.mpr hstart, by dsimp [u]; linarith⟩
  have end_time : (k : ℝ) * w.h + u = t := by dsimp [u]; ring
  have bound := w.law.partial_bound w.box w.h w.h w.steps k w.positiveStep.le le_rfl
    w.targetProbe.stable hk z (w.in_box z hz) Y sol i u elapsed
  rw [← w.law.interpolant_step w.h w.positiveStep.le z w.steps k hk u elapsed i, end_time] at bound
  have stepCap : w.law.partialError w.box w.h k w.h ≤ cap :=
    (w.law.errors_mono w.box w.h w.positiveStep.le w.targetProbe.stable (show k+1 ≤ w.steps from hk)).trans terminal
  exact bound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast stepCap)
    (by exact_mod_cast (w.law.scale_pos i).le))

/-- A strictly positive dissipation margin gives a horizon bound from the peak defect. -/
theorem World.dissipative_horizon_bound {n} (w : World n)
    (mode : w.law.dissipative = true) (positive : 0 < w.law.margin)
    (z : Fin n → ℝ) (hz : AffineFeasibility.Fits n w.prior z)
    (Y : ℝ → Fin w.states.length → ℝ) (sol : w.law.Physical w.h w.steps z Y)
    (t : ℝ) (ht : t ∈ Set.Icc 0 ((w.steps : ℝ) * w.h)) (i : Fin w.states.length) :
    |Y t i - w.law.interpolant w.h z w.steps t i| ≤
      (w.law.scale i : ℝ) * ((w.h * meshPeakDefect w.mesh / w.law.margin : ℚ) : ℝ) :=
  w.horizon_bound_of_terminal_cap _ (w.dissipative_node_cap mode positive w.steps le_rfl) z hz Y sol t ht i

#print axioms World.horizon_bound_of_terminal_cap
#print axioms World.dissipative_horizon_bound
end SciCert.UQ.CoupledHistoryOriginals
