import SciCert.Dynamics.FittedReadoutRoster
import SciCert.Statistics.E2EFossilPosterior
import SciCert.Statistics.FiniteFittedLikelihood

/-! A witnessed fitted-age tuple bounds the shared-age normalizer from below.
The same fixed continuum output drives both original histories. -/
namespace SciCert.Statistics.SharedAgeNormalizer

open SciCert.Dynamics.ForcedMultirateHistory (History RealPoint)
open SciCert.Dynamics.ForcedSharedAgeSupport
open SciCert.Statistics.E2EFossilPosterior (originalCountProduct)
open SciCert.Statistics.FiniteFittedLikelihood (ageMass ageMass_nonneg)
open SciCert.UQ.AffinePolygonMoments (Band)
open SciCert.UQ.CalibratedPosteriorBounds (MassBound weightedMass)
open SciCert.Wire (Value)

private noncomputable def accepted (g : Group) (history : History)
    (solution : ℝ → RealPoint) : Finset ℕ := by
  classical
  exact g.ages.toFinset.filter fun age =>
    ∀ reading ∈ g.readings, FitsReading g reading history solution age

/-- Original group-wise uniform mass for the fixed history and solution. -/
noncomputable def fittedReadoutMass (groups : List Group) (history : History) (solution : ℝ → RealPoint) : ℝ :=
  (groups.map fun g => ageMass g.ages.toFinset (accepted g history solution)).prod

private theorem fittedReadoutMass_nonneg (groups : List Group) (history : History) (solution : ℝ → RealPoint) :
    0 ≤ fittedReadoutMass groups history solution := by
  induction groups with
  | nil => simp [fittedReadoutMass]
  | cons head tail ih => exact mul_nonneg (ageMass_nonneg _ _) ih

def singletonReadoutLower (groups : List Group) : ℚ :=
  (groups.map fun g => (1 : ℚ) / g.ages.toFinset.card).prod

theorem agePopulation_card (group : Group) : group.ages.toFinset.card = group.ages.length := by
  apply List.toFinset_card_of_nodup
  exact List.Nodup.map (fun _ _ equal => Nat.add_left_cancel equal) List.nodup_range

theorem singletonReadoutLower_eq_sizes (groups : List Group) :
    singletonReadoutLower groups = ((groups.map (fun g => g.ages.length)).map
      (fun size : ℕ => (1 : ℚ) / (size : ℚ))).prod := by
  simp only [singletonReadoutLower, List.map_map, Function.comp_def, agePopulation_card]

theorem singletonReadoutLower_nonneg (groups : List Group) :
    0 ≤ singletonReadoutLower groups := by
  induction groups with
  | nil => simp [singletonReadoutLower]
  | cons head tail ih =>
    exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) ih

theorem singletonReadoutLower_pos (groups : List Group) :
    0 < singletonReadoutLower groups := by
  induction groups with
  | nil => simp [singletonReadoutLower]
  | cons head tail ih =>
    have member : head.lowerAge ∈ head.ages := by
      unfold Group.ages
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), Nat.add_zero _⟩
    have count : (0 : ℚ) < head.ages.toFinset.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨head.lowerAge, List.mem_toFinset.mpr member⟩
    exact mul_pos (div_pos zero_lt_one count) ih

/-- The witnessed age belongs to the accepted population for every reading
of its group, so at least one age contributes to that group's mass. -/
theorem singletonReadoutLower_sound {groups : List Group} {history : History}
    {solution : ℝ → RealPoint}
    (witnessed : ∀ g ∈ groups, ∃ age, GroupWitness history solution g (some age)) :
    (singletonReadoutLower groups : ℝ) ≤ fittedReadoutMass groups history solution := by
  classical
  induction groups with
  | nil => simp [singletonReadoutLower, fittedReadoutMass]
  | cons head tail ih =>
    obtain ⟨age, member, fits⟩ := witnessed head (by simp)
    let accepted := head.ages.toFinset.filter
      (fun n => ∀ reading ∈ head.readings, FitsReading head reading history solution n)
    have present : age ∈ accepted := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr member, fits⟩
    have count : (1 : ℝ) ≤ accepted.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨age, present⟩
    have bound : (1 : ℝ) / head.ages.toFinset.card ≤ ageMass head.ages.toFinset accepted :=
      div_le_div_of_nonneg_right count (Nat.cast_nonneg _)
    have tailBound := ih (fun g hg => witnessed g (List.mem_cons_of_mem _ hg))
    have tailNonnegative : (0 : ℝ) ≤ (singletonReadoutLower tail : ℝ) := by
      exact_mod_cast singletonReadoutLower_nonneg tail
    change ((((1 : ℚ) / head.ages.toFinset.card) * singletonReadoutLower tail : ℚ) : ℝ) ≤
      ageMass head.ages.toFinset accepted * fittedReadoutMass tail history solution
    rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    exact mul_le_mul bound tailBound tailNonnegative (ageMass_nonneg _ _)

/-- Project the witness from the same named original acquisition row that
supplies each fitted group. -/
theorem fitted_witnesses_of_named_rows {rows : List (String × String × Group)}
    {history : History} {solution : ℝ → RealPoint}
    (checked : ∀ row ∈ rows, GroupWitness history solution row.2.2 (some row.2.2.referenceAge)) :
    ∀ g ∈ fitGroups (rows.map (fun row => row.2.2)),
      ∃ age, GroupWitness history solution g (some age) := by
  intro g used
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
  exact ⟨row.2.2.referenceAge, checked row member⟩

def weight (prior : List (String × ℚ)) (history : String) : ℚ :=
  (prior.lookup history).getD 0

noncomputable def normalizer (firstName secondName : String) (prior : List (String × ℚ))
    (terms : List E2EFossilCounts.Term) (readouts : String → ℝ) : ℝ :=
  weightedMass [firstName, secondName] (weight prior)
    (fun name => readouts name * originalCountProduct terms name)

def lower (history : String) (prior : List (String × ℚ)) (groups : List Group)
    (count : Band) : ℚ :=
  weight prior history * (singletonReadoutLower (fitGroups groups) * count.1)

/-- A positive bound on the generated original count projection excludes its
default-zero branch. Both histories retain the same selected original terms. -/
theorem original_count_roster
    {parsed : Option (List E2EFossilCounts.Term)} {firstName secondName : String}
    {firstCount secondCount : Band}
    (first : MassBound firstCount ((parsed.map (fun terms => originalCountProduct terms firstName)).getD 0))
    (second : MassBound secondCount ((parsed.map (fun terms => originalCountProduct terms secondName)).getD 0))
    (positive : 0 < firstCount.1) :
    ∃ terms, parsed = some terms ∧
      MassBound firstCount (originalCountProduct terms firstName) ∧
      MassBound secondCount (originalCountProduct terms secondName) := by
  cases parsed with
  | none =>
    exact (lt_irrefl (0 : ℝ) (first.positive_of_lower positive)).elim
  | some terms =>
    exact ⟨terms, rfl, first, second⟩

/-- Apply the count law already selected by the fitted posterior. The selected
history contributes the singleton lower mass and the other history has
nonnegative contribution. -/
theorem lower_of_witnessed_history {firstName secondName : String} {prior : List (String × ℚ)}
    {terms : List E2EFossilCounts.Term} {groups : List Group} {first second : History}
    {left right : ℝ → RealPoint} {firstCount secondCount : Band}
    (distinct : firstName ≠ secondName)
    (priorPositive : 0 < weight prior firstName)
    (otherWeight : 0 ≤ weight prior secondName)
    (fittedCount : MassBound firstCount (originalCountProduct terms firstName))
    (otherCount : MassBound secondCount (originalCountProduct terms secondName))
    (countPositive : 0 < firstCount.1)
    (witnessed : ∀ g ∈ fitGroups groups, ∃ age, GroupWitness first left g (some age)) :
    0 < lower firstName prior groups firstCount ∧
      (lower firstName prior groups firstCount : ℝ) ≤
        normalizer firstName secondName prior terms (fun name =>
          if name = firstName then fittedReadoutMass (fitGroups groups) first left
          else if name = secondName then fittedReadoutMass (fitGroups groups) second right else 0) := by
  have firstWeight : (0 : ℝ) ≤ (weight prior firstName : ℝ) := by
    exact_mod_cast priorPositive.le
  have secondWeight : (0 : ℝ) ≤ (weight prior secondName : ℝ) := by
    exact_mod_cast otherWeight
  have countNonnegative : (0 : ℝ) ≤ (firstCount.1 : ℝ) := by
    exact_mod_cast fittedCount.nonnegative
  have otherNonnegative : 0 ≤ originalCountProduct terms secondName :=
    (show (0 : ℝ) ≤ (secondCount.1 : ℝ) by exact_mod_cast otherCount.nonnegative).trans otherCount.lower
  have readouts := singletonReadoutLower_sound witnessed
  have readoutsNonnegative := fittedReadoutMass_nonneg (fitGroups groups) first left
  have otherReadoutsNonnegative := fittedReadoutMass_nonneg (fitGroups groups) second right
  have bounded := mul_le_mul readouts fittedCount.lower countNonnegative readoutsNonnegative
  constructor
  · exact mul_pos priorPositive (mul_pos (singletonReadoutLower_pos _) countPositive)
  · simpa only [lower, normalizer, weightedMass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Rat.cast_mul, if_pos rfl, if_neg distinct.symm] using
      (mul_le_mul_of_nonneg_left bounded firstWeight).trans
        (le_add_of_nonneg_right (mul_nonneg secondWeight (mul_nonneg otherReadoutsNonnegative otherNonnegative)))

/-- Use each selected cell's two original histories and the trajectories at
the same fixed continuum value. -/
noncomputable def fittedNormalizer (firstName secondName : String)
    (prior : List (String × ℚ)) (terms : List E2EFossilCounts.Term) (groups : List Group)
    (first second : History) (left right : ℝ → RealPoint) : ℝ :=
  normalizer firstName secondName prior terms (fun name =>
    if name = firstName then fittedReadoutMass (fitGroups groups) first left
    else if name = secondName then fittedReadoutMass (fitGroups groups) second right else 0)

/-- Keep the exact ordered registered cells and their unchanged continuum
bounds. The certified history and its paired alternative at each fixed
continuum point determine the same fitted normalizer. -/
theorem normalizer_on_registered_cells
    {alignment : Value} {cells : List Band} {lo hi : ℚ}
    {groups : List Group} {prior : List (String × ℚ)} {firstName secondName : String}
    {terms : List E2EFossilCounts.Term} {firstCount secondCount : Band}
    {first second : Band → ℝ → History} {left right : Band → ℝ → ℝ → RealPoint}
    (partition : registeredDyadicCells alignment lo hi = some cells)
    (distinct : firstName ≠ secondName)
    (priorPositive : 0 < weight prior firstName)
    (otherWeight : 0 ≤ weight prior secondName)
    (fittedCount : MassBound firstCount (originalCountProduct terms firstName))
    (otherCount : MassBound secondCount (originalCountProduct terms secondName))
    (countPositive : 0 < firstCount.1)
    (witnessed : ∀ cell ∈ cells, ∀ q ∈ Set.Icc (cell.1 : ℝ) cell.2,
      ∀ g ∈ fitGroups groups, ∃ age, GroupWitness (first cell q) (left cell q) g (some age)) :
    registeredDyadicCells alignment lo hi = some cells ∧
    0 < lower firstName prior groups firstCount ∧
    ∀ cell ∈ cells, ∀ q ∈ Set.Icc (cell.1 : ℝ) cell.2,
      let z := fittedNormalizer firstName secondName prior terms groups
        (first cell q) (second cell q) (left cell q) (right cell q)
      (lower firstName prior groups firstCount : ℝ) ≤ z ∧ 0 < z := by
  have positive : 0 < lower firstName prior groups firstCount :=
    mul_pos priorPositive (mul_pos (singletonReadoutLower_pos (fitGroups groups)) countPositive)
  refine ⟨partition, positive, ?_⟩
  intro cell used q member
  have admitted := lower_of_witnessed_history (second := second cell q) (right := right cell q)
    distinct priorPositive otherWeight fittedCount otherCount countPositive (witnessed cell used q member)
  exact ⟨admitted.2, (show (0 : ℝ) < (lower firstName prior groups firstCount : ℝ) by
    exact_mod_cast admitted.1).trans_le admitted.2⟩

#print axioms singletonReadoutLower_eq_sizes
#print axioms singletonReadoutLower_sound
#print axioms fitted_witnesses_of_named_rows
#print axioms original_count_roster
#print axioms lower_of_witnessed_history
#print axioms normalizer_on_registered_cells

end SciCert.Statistics.SharedAgeNormalizer
