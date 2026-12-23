import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SciCert.Statistics.DecisionFrameBounds

/-- The two sums are sums of observed whole-block means. Informative opportunities count cases. -/
structure Summary where
  utilitySum : Rat
  brierSum : Rat
  populationBlocks : Nat
  missingBlocks : Nat
  observedSuccesses : Nat
  observedOpportunities : Nat
  missingCases : Nat
  deriving DecidableEq, Repr

def Summary.Valid (s : Summary) : Prop :=
  0 < s.populationBlocks ∧ s.missingBlocks ≤ s.populationBlocks ∧
  s.observedSuccesses ≤ s.observedOpportunities

instance (s : Summary) : Decidable s.Valid := by unfold Summary.Valid; infer_instance

def lower (total : Rat) (missing population : Nat) : Rat := (total - missing) / population
def upper (total : Rat) (missing population : Nat) : Rat := (total + missing) / population

def Summary.gainLo (s : Summary) := lower s.utilitySum s.missingBlocks s.populationBlocks
def Summary.gainHi (s : Summary) := upper s.utilitySum s.missingBlocks s.populationBlocks
def Summary.brierLo (s : Summary) := lower s.brierSum s.missingBlocks s.populationBlocks
def Summary.brierHi (s : Summary) := upper s.brierSum s.missingBlocks s.populationBlocks

def fraction (successes opportunities : Nat) : Option Rat :=
  if opportunities = 0 then none else some ((successes : Rat) / opportunities)

def Summary.successLo (s : Summary) : Option Rat :=
  fraction s.observedSuccesses (s.observedOpportunities + s.missingCases)

def passesFraction (minimum : Rat) : Option Rat → Prop
  | none => minimum = 0
  | some q => minimum ≤ q

instance (minimum : Rat) (q : Option Rat) : Decidable (passesFraction minimum q) := by
  cases q <;> unfold passesFraction <;> infer_instance

def meets (s : Summary) (minGain maxBrier minSuccess : Rat) : Prop :=
  minGain ≤ s.gainLo ∧ s.brierHi ≤ maxBrier ∧ passesFraction minSuccess s.successLo

instance (s : Summary) (g b r : Rat) : Decidable (meets s g b r) := by unfold meets; infer_instance

structure Completion where
  utilityChanges : List Rat
  brierChanges : List Rat
  successes : Nat
  opportunities : Nat

def boundedChanges (xs : List Rat) : Prop := ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1

def Completion.Compatible (c : Completion) (s : Summary) : Prop :=
  c.utilityChanges.length = s.missingBlocks ∧ c.brierChanges.length = s.missingBlocks ∧
  boundedChanges c.utilityChanges ∧ boundedChanges c.brierChanges ∧
  c.successes ≤ c.opportunities ∧ c.opportunities ≤ s.missingCases

def completedMean (total : Rat) (changes : List Rat) (population : Nat) : Rat :=
  (total + changes.sum) / population

def completedFraction (s : Summary) (c : Completion) : Option Rat :=
  fraction (s.observedSuccesses + c.successes) (s.observedOpportunities + c.opportunities)

/-- A defined lower bound of zero also covers an empty set of actual opportunities.
If even the upper count of opportunities is zero, the actual fraction is undefined. -/
def FractionBound : Option Rat → Option Rat → Prop
  | none, none => True
  | none, some _ => False
  | some lo, none => lo = 0
  | some lo, some actual => lo ≤ actual

theorem paired_change_bounded {before after : Rat}
    (b : 0 ≤ before ∧ before ≤ 1) (a : 0 ≤ after ∧ after ≤ 1) :
    -1 ≤ after - before ∧ after - before ≤ 1 := by constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem sum_bounds {xs : List Rat} (h : boundedChanges xs) :
    -(xs.length : Rat) ≤ xs.sum ∧ xs.sum ≤ (xs.length : Rat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨lx, ux⟩ := h x (by simp)
    obtain ⟨ls, us⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

/-- Averaging normalized paired changes inside an unopened dependence block preserves its range. -/
theorem block_mean_bounded {xs : List Rat} (nonempty : 0 < xs.length) (range : boundedChanges xs) :
    -1 ≤ xs.sum / (xs.length : Rat) ∧ xs.sum / (xs.length : Rat) ≤ 1 := by
  have den : (0 : Rat) < xs.length := by exact_mod_cast nonempty
  obtain ⟨lo, hi⟩ := sum_bounds range
  constructor
  · apply (le_div_iff₀ den).mpr
    simpa using lo
  · apply (div_le_iff₀ den).mpr
    simpa using hi

theorem mean_bounds (total : Rat) {missing population : Nat} {xs : List Rat}
    (size : xs.length = missing) (range : boundedChanges xs) :
    lower total missing population ≤ completedMean total xs population ∧
    completedMean total xs population ≤ upper total missing population := by
  have nonneg : (0 : Rat) ≤ population := by positivity
  obtain ⟨lo, hi⟩ := sum_bounds range
  rw [size] at lo hi
  constructor <;> apply div_le_div_of_nonneg_right _ nonneg <;> linarith

theorem informative_bound {s : Summary} (valid : s.Valid) {c : Completion} (h : c.Compatible s) :
    FractionBound s.successLo (completedFraction s c) := by
  have hObs := valid.2.2
  have hOpp := h.2.2.2.2.2
  unfold Summary.successLo completedFraction fraction
  split_ifs with denMax den
  · trivial
  · omega
  · have zero : s.observedSuccesses = 0 := by omega
    simp [FractionBound, zero]
  · have actualPos : (0 : Rat) < ((s.observedOpportunities + c.opportunities : Nat) : Rat) := by
      exact_mod_cast (by omega : 0 < s.observedOpportunities + c.opportunities)
    have denBound : ((s.observedOpportunities + c.opportunities : Nat) : Rat) ≤
        ((s.observedOpportunities + s.missingCases : Nat) : Rat) := by exact_mod_cast Nat.add_le_add_left hOpp _
    change _ / _ ≤ _ / _
    calc
      _ ≤ (s.observedSuccesses : Rat) / (s.observedOpportunities + c.opportunities : Nat) :=
        div_le_div_of_nonneg_left (by positivity) actualPos denBound
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) actualPos.le

def BoundsForAllCompletions (s : Summary) : Prop :=
  ∀ c : Completion, c.Compatible s →
    (s.gainLo ≤ completedMean s.utilitySum c.utilityChanges s.populationBlocks ∧
     completedMean s.utilitySum c.utilityChanges s.populationBlocks ≤ s.gainHi) ∧
    (s.brierLo ≤ completedMean s.brierSum c.brierChanges s.populationBlocks ∧
     completedMean s.brierSum c.brierChanges s.populationBlocks ≤ s.brierHi) ∧
    FractionBound s.successLo (completedFraction s c)

theorem bounds_all_completions {s : Summary} (valid : s.Valid) : BoundsForAllCompletions s := by
  intro c h
  exact ⟨mean_bounds _ h.1 h.2.2.1, mean_bounds _ h.2.1 h.2.2.2.1, informative_bound valid h⟩

def SafeForAllCompletions (s : Summary) (minGain maxBrier minSuccess : Rat) : Prop :=
  ∀ c : Completion, c.Compatible s →
    minGain ≤ completedMean s.utilitySum c.utilityChanges s.populationBlocks ∧
    completedMean s.brierSum c.brierChanges s.populationBlocks ≤ maxBrier ∧
    passesFraction minSuccess (completedFraction s c)

theorem all_completions {s : Summary} {minGain maxBrier minSuccess : Rat}
    (valid : s.Valid) (nonneg : 0 ≤ minSuccess) (accepted : meets s minGain maxBrier minSuccess) :
    SafeForAllCompletions s minGain maxBrier minSuccess := by
  intro c h
  obtain ⟨gain, brier, info⟩ := bounds_all_completions valid c h
  refine ⟨accepted.1.trans gain.1, brier.2.trans accepted.2.1, ?_⟩
  have passed := accepted.2.2
  cases hlo : s.successLo <;> cases hactual : completedFraction s c <;>
    simp only [hlo, hactual, FractionBound, passesFraction] at info passed ⊢
  · exact passed
  · exact le_antisymm (passed.trans_eq info) nonneg
  · exact passed.trans info

/-- Among abstract completions satisfying the normalized score bounds, both range endpoints
are attainable. This does not assert that extremes occur in the physical population. -/
def extremeCompletion (s : Summary) (adverse : Bool) : Completion where
  utilityChanges := List.replicate s.missingBlocks (if adverse then -1 else 1)
  brierChanges := List.replicate s.missingBlocks (if adverse then 1 else -1)
  successes := 0
  opportunities := s.missingCases

theorem extreme_compatible (s : Summary) (adverse : Bool) : (extremeCompletion s adverse).Compatible s := by
  cases adverse <;> simp [Completion.Compatible, extremeCompletion, boundedChanges]

theorem adverse_endpoints (s : Summary) :
    completedMean s.utilitySum (extremeCompletion s true).utilityChanges s.populationBlocks = s.gainLo ∧
    completedMean s.brierSum (extremeCompletion s true).brierChanges s.populationBlocks = s.brierHi ∧
    completedFraction s (extremeCompletion s true) = s.successLo := by
  simp [completedMean, completedFraction, extremeCompletion, Summary.gainLo, Summary.brierHi,
        Summary.successLo, lower, upper, sub_eq_add_neg]

theorem opposite_endpoints (s : Summary) :
    completedMean s.utilitySum (extremeCompletion s false).utilityChanges s.populationBlocks = s.gainHi ∧
    completedMean s.brierSum (extremeCompletion s false).brierChanges s.populationBlocks = s.brierLo := by
  simp [completedMean, extremeCompletion, Summary.gainHi, Summary.brierLo, lower, upper,
        sub_eq_add_neg]

theorem meets_iff_all_completions {s : Summary} {minGain maxBrier minSuccess : Rat}
    (valid : s.Valid) (nonneg : 0 ≤ minSuccess) :
    meets s minGain maxBrier minSuccess ↔ SafeForAllCompletions s minGain maxBrier minSuccess := by
  refine ⟨all_completions valid nonneg, ?_⟩
  intro anyCompletion
  have extreme := anyCompletion (extremeCompletion s true) (extreme_compatible s true)
  obtain ⟨g, b, r⟩ := adverse_endpoints s
  simpa only [g, b, r, meets] using extreme

end SciCert.Statistics.DecisionFrameBounds

#print axioms SciCert.Statistics.DecisionFrameBounds.paired_change_bounded
#print axioms SciCert.Statistics.DecisionFrameBounds.block_mean_bounded
#print axioms SciCert.Statistics.DecisionFrameBounds.bounds_all_completions
#print axioms SciCert.Statistics.DecisionFrameBounds.all_completions
#print axioms SciCert.Statistics.DecisionFrameBounds.meets_iff_all_completions
