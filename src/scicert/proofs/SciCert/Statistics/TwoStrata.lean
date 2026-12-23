import SciCert.Statistics.UniformBox
import SciCert.Statistics.StratifiedProposal

namespace SciCert.Statistics.TwoStrata
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory SciCert.General

def cell (m : AffineFamily.Model) (coordinate : AffineFamily.Coefficient m)
    (split : ℝ) (region : Bool) : Set (UniformBox.Noise m) :=
  if region then {u | split < (u coordinate : ℝ)} else {u | (u coordinate : ℝ) ≤ split}

theorem measurable_cell (m : AffineFamily.Model) (coordinate : AffineFamily.Coefficient m)
    (split : ℝ) (region : Bool) : MeasurableSet (cell m coordinate split region) := by
  cases region
  · exact measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply coordinate)) measurable_const
  · exact measurableSet_lt measurable_const (measurable_subtype_coe.comp (measurable_pi_apply coordinate))

theorem lower_mass (m : AffineFamily.Model) (coordinate : AffineFamily.Coefficient m)
    (split : ℝ) (nonnegative : 0 ≤ split) (small : split ≤ 1) :
    (UniformBox.noiseLaw m).real (cell m coordinate split false) = split := by
  change (UniformBox.noiseLaw m).real
    ((fun u => u coordinate) ⁻¹' {x : I | (x : ℝ) ≤ split}) = _
  rw [← map_measureReal_apply (measurable_pi_apply coordinate)
    (measurableSet_le measurable_subtype_coe measurable_const)]
  have marginal : (UniformBox.noiseLaw m).map (fun u => u coordinate) = UniformBox.unitLaw :=
    (measurePreserving_eval (fun _ : AffineFamily.Coefficient m => UniformBox.unitLaw) coordinate).map_eq
  rw [marginal]
  exact UniformUnit.threshold_mass split nonnegative small

noncomputable def partition (m : AffineFamily.Model) (coordinate : AffineFamily.Coefficient m)
    (split : ℝ) (positive : 0 < split) (small : split < 1) :
    StratifiedProposal.Partition (ι := Bool) (UniformBox.noiseLaw m) where
  cell := cell m coordinate split
  measurable := measurable_cell m coordinate split
  disjoint := by
    intro i j different
    cases i <;> cases j <;> simp_all [cell, Set.disjoint_left, not_le, not_lt]
  covers := by
    ext u
    simp [cell, le_or_gt]
  mass := fun region => if region then 1-split else split
  positive := by intro region; cases region <;> simp [positive, sub_pos.mpr small]
  mass_eq := by
    intro region
    cases region
    · exact lower_mass m coordinate split positive.le small.le
    · have complement : cell m coordinate split true = (cell m coordinate split false)ᶜ := by
        ext u; simp [cell]
      change (UniformBox.noiseLaw m).real (cell m coordinate split true) = 1-split
      rw [complement]
      have total := measureReal_add_measureReal_compl (μ := UniformBox.noiseLaw m)
        (measurable_cell m coordinate split false)
      rw [lower_mass m coordinate split positive.le small.le, measureReal_univ_eq_one] at total
      linarith

#print axioms measurable_cell
#print axioms lower_mass
#print axioms partition
end SciCert.Statistics.TwoStrata
