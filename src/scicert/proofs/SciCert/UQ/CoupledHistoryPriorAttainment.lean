import SciCert.UQ.CoupledHistoryAttainedRange

/-! Inner intervals for the target before conditioning on observations. The
endpoint certificates use the registered prior, target and original ODE.
Only the list of reading constraints is empty in the branch calculation. -/
namespace SciCert.UQ.CoupledHistoryPriorAttainment

open SciCert.Statistics
open AffineProjection (Interval inside covers)
open CoupledHistoryOriginals (World)
open CoupledHistoryAttainedRange (Branch branchOK intervals)

def priorWorld {n} (w : World n) : World n := { w with channels := [] }

/-- Forgetting the readings preserves the same nuisance, trajectory and target
offset as the unconditioned predicate of the registered world. -/
theorem prior_realizableAt_iff {n} (w : World n) (z : Fin n → ℝ)
    (Y : ℝ → Fin w.states.length → ℝ) (y : ℝ) :
    (priorWorld w).realizableAt true z Y y ↔ w.realizableAt false z Y y := by
  simp [World.realizableAt, priorWorld, World.prior]

theorem prior_realizable_iff {n} (w : World n) (y : ℝ) :
    (priorWorld w).realizable true y ↔ w.realizable false y := by
  constructor
  · rintro ⟨z,Y,hy⟩
    exact ⟨z,Y,(prior_realizableAt_iff w z Y y).mp hy⟩
  · rintro ⟨z,Y,hy⟩
    exact ⟨z,Y,(prior_realizableAt_iff w z Y y).mpr hy⟩

def priorBranchOK {n} (w : World n) (b : Branch) : Bool :=
  b.indices.isEmpty && branchOK (priorWorld w) b

private theorem accepted {n} {w : World n} {b : Branch} (ok : priorBranchOK w b = true) :
    branchOK (priorWorld w) b = true := (Bool.and_eq_true_iff.mp ok).2

theorem prior_branch_attained {n} (w : World n) (b : Branch) (checked : priorBranchOK w b = true)
    {band : Interval} (selected : b.attained = some band) (y : ℝ) (member : inside y band) :
    w.realizable false y :=
  (prior_realizable_iff w y).mp
    (CoupledHistoryAttainedRange.branch_attained (priorWorld w) b (accepted checked) selected y member)

theorem prior_bounds_sound {n} (w : World n) (branches : List Branch)
    (checked : branches.all (priorBranchOK w) = true) (y : ℝ) (covered : covers y (intervals branches)) :
    w.realizable false y := by
  apply (prior_realizable_iff w y).mp
  refine CoupledHistoryAttainedRange.bounds_sound (priorWorld w) branches ?_ y covered
  exact List.all_eq_true.mpr fun b hb => accepted (List.all_eq_true.mp checked b hb)

/-- A checked endpoint still witnesses prior feasibility when the target's
reduction error leaves the published inner bracket empty. -/
theorem prior_inhabited {n} (w : World n) (b : Branch) (checked : priorBranchOK w b = true) :
    ∃ y, w.realizable false y := by
  obtain ⟨y,hy⟩ := CoupledHistoryAttainedRange.branch_inhabited (priorWorld w) b (accepted checked)
  exact ⟨y,(prior_realizable_iff w y).mp hy⟩

#print axioms prior_realizableAt_iff
#print axioms prior_branch_attained
#print axioms prior_bounds_sound
#print axioms prior_inhabited

end SciCert.UQ.CoupledHistoryPriorAttainment
