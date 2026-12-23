import SciCert.Statistics.DecisionFrameEvidence
import SciCert.Statistics.UniformSubsetConfidence

/-! Finite-population gain inference for the complete registered cells and harnesses.
The kernel verifies the opened block scores. The coverage results condition on the
stated sampling law; they do not establish how a real draw was obtained. -/
namespace SciCert.Statistics.DecisionFrameConfidence

open DecisionFrameEvidence (Cell Row Analyzed)
open FiniteSamplingConfidence (lowerCount)

def wins (xs : List Rat) (margin : Rat) : Nat := xs.countP (fun v => decide (margin < v))

private theorem sum_with_wins {xs : List Rat} (margin : Rat)
    (bounded : DecisionFrameBounds.boundedChanges xs) :
    -(xs.length : Rat) + (wins xs margin : Rat) * (1 + margin) ≤ xs.sum := by
  induction xs with
  | nil => simp [wins]
  | cons x xs ih =>
    have old := ih (fun y hy => bounded y (by simp [hy]))
    have bot := (bounded x (by simp)).1
    by_cases winner : margin < x
    · simp [wins, winner, Nat.cast_add] at old ⊢
      linarith
    · simp [wins, winner, Nat.cast_add] at old ⊢
      linarith

def gainLower (s : DecisionFrameBounds.Summary) (observed lower : Nat) (margin : Rat) : Rat :=
  s.gainLo + (lower - observed : Nat) * (1 + margin) / s.populationBlocks

/-- Covered population win counts improve the worst-case sum by at least
one plus the win threshold for each additional unopened winning block. -/
theorem gain_on_coverage {s : DecisionFrameBounds.Summary} {c : DecisionFrameBounds.Completion}
    (compatible : c.Compatible s) {observed lower : Nat} {margin : Rat} (nonneg : 0 ≤ margin)
    (covered : lower ≤ observed + wins c.utilityChanges margin) :
    gainLower s observed lower margin ≤ DecisionFrameBounds.completedMean s.utilitySum c.utilityChanges s.populationBlocks := by
  have bound := sum_with_wins margin compatible.2.2.1
  rw [compatible.1] at bound
  have count : ((lower - observed : Nat) : Rat) ≤ (wins c.utilityChanges margin : Rat) :=
    by exact_mod_cast (show lower - observed ≤ wins c.utilityChanges margin by omega)
  have counts := mul_le_mul_of_nonneg_right count (show 0 ≤ 1 + margin by linarith)
  unfold gainLower DecisionFrameBounds.Summary.gainLo DecisionFrameBounds.lower DecisionFrameBounds.completedMean
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

structure Report where
  margin : Rat
  level : Rat
  observedWins : Nat
  lowerWins : Nat
  gainLower : Rat
  deriving DecidableEq

structure Trial where
  arm : Nat
  name : String
  population : Nat
  sample : Nat
  level : Rat
  deriving DecidableEq

def plan (cells : List Cell) (shares : List Rat) (alpha : Rat) (arms : Nat) : List Trial :=
  (List.range arms).flatMap fun arm => (cells.zip shares).map fun (c, s) =>
    ⟨arm, c.name, c.blocks.length, c.drawCount, (alpha / arms) * s⟩

def planOK (cells : List Cell) (shares : List Rat) (alpha : Rat) (arms : Nat) : Bool :=
  decide (0 < arms ∧ 0 < alpha ∧ alpha < 1 ∧ cells.length = shares.length ∧ shares.sum = 1) &&
  shares.all (fun s => decide (0 < s)) &&
  let trials := plan cells shares alpha arms
  trials.all (fun d => decide (d.sample ≤ d.population ∧ 0 ≤ d.level)) &&
    decide ((trials.map Trial.level).sum = alpha)

structure Observed where
  data : DecisionFrameBounds.Summary
  cell : Cell
  gains : List Rat
  level : Rat
  sampleFits : cell.drawCount ≤ data.populationBlocks
  validLevel : 0 ≤ level

def Observed.report (x : Observed) (m : Rat) : Report :=
  let w := wins x.gains m
  let l := lowerCount x.data.populationBlocks x.cell.drawCount w x.level
  ⟨m, x.level, w, l, gainLower x.data w l m⟩

private def observe (selected : List String) (rows : List Row) (analysis : Analyzed) (level : Rat) :
    Option Observed := do
  let c := analysis.cell
  let blocks := c.blocks.filter (fun b => selected.contains b.name)
  let groups ← blocks.mapM fun b => b.cases.mapM fun k => rows.find? (fun r => r.caseId == k)
  let gains := groups.map fun obs =>
    (obs.map fun r => r.candidateUtility - r.baseUtility).sum / (obs.length : Rat)
  let s := analysis.data
  guard (gains.length = c.drawCount ∧ s.populationBlocks = c.blocks.length ∧
    gains.sum = s.utilitySum ∧ s.missingBlocks = s.populationBlocks - c.drawCount)
  if h : c.drawCount ≤ s.populationBlocks ∧ 0 ≤ level then
    return ⟨s, c, gains, level, h.1, h.2⟩
  else failure

def reconstruct (cells : List Cell) (selected : List String) (rows : List Row)
    (shares : List Rat) (alpha : Rat) (arms : Nat) : Option (List Observed) := do
  let xs ← DecisionFrameEvidence.reconstruct cells selected rows
  guard (xs.map Analyzed.cell = cells)
  (xs.zip shares).mapM (fun (x, share) => observe selected rows x ((alpha / arms) * share))

def evaluate (cells : List Cell) (selected : List String) (rows : List Row)
    (shares : List Rat) (alpha margin : Rat) (arms : Nat) : Option (List Report) :=
  if planOK cells shares alpha arms && decide (0 ≤ margin ∧ margin < 1) then
    (reconstruct cells selected rows shares alpha arms).map (List.map (·.report margin))
  else none

/-- Validate each supplied lower count at the rejection boundary. Checking
both adjacent exact tails avoids scanning a large population in the kernel. -/
private def checkOne (x : Observed) (m : Rat) (r : Report) : Bool :=
  let w := wins x.gains m
  UniformSubsetConfidence.checkedLower x.data.populationBlocks x.cell.drawCount w r.lowerWins x.level &&
    decide (r = ⟨m, x.level, w, r.lowerWins, gainLower x.data w r.lowerWins m⟩)

private theorem checkOne_sound {x m r} (h : checkOne x m r = true) : x.report m = r := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
  have count := UniformSubsetConfidence.checkedLower_sound h.1
  simpa only [Observed.report, count] using h.2.symm

private def checkList (m : Rat) : List Observed → List Report → Bool
  | [], [] => true
  | x :: xs, r :: rs => checkOne x m r && checkList m xs rs
  | _, _ => false

private theorem checkList_sound {xs rs m} (h : checkList m xs rs = true) :
    xs.map (·.report m) = rs := by
  induction xs generalizing rs with
  | nil => cases rs <;> simp_all [checkList]
  | cons x xs ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      simp only [checkList, Bool.and_eq_true] at h
      simp [checkOne_sound h.1, ih h.2]

def checkReports (cells : List Cell) (selected : List String) (rows : List Row)
    (shares : List Rat) (alpha margin : Rat) (arms : Nat) (reports : List Report) : Bool :=
  planOK cells shares alpha arms && decide (0 ≤ margin ∧ margin < 1) &&
    match reconstruct cells selected rows shares alpha arms with
    | none => false
    | some xs => checkList margin xs reports

theorem checkReports_sound {cells selected rows shares alpha margin arms reports}
    (h : checkReports cells selected rows shares alpha margin arms reports = true) :
    evaluate cells selected rows shares alpha margin arms = some reports := by
  unfold evaluate
  unfold checkReports at h
  rw [Bool.and_eq_true] at h
  obtain ⟨valid, checked⟩ := h
  rw [if_pos valid]
  cases e : reconstruct cells selected rows shares alpha arms with
  | none => simp [e] at checked
  | some xs =>
    rw [e] at checked
    simp [checkList_sound checked]

/-- Arbitrary discrete joint law. Each outcome may encode different observations
under every harness, with no independence constraint between those observations. -/
def eventMass {Ω : Type*} (outcomes : List (Ω × Rat)) (event : Ω → Bool) : Rat :=
  (outcomes.map (fun (outcome, weight) => if event outcome then weight else 0)).sum

private theorem eventMass_union {Ω : Type*} (outcomes : List (Ω × Rat)) (p q : Ω → Bool)
    (positive : ∀ z ∈ outcomes, 0 ≤ z.2) :
    eventMass outcomes (fun w => p w || q w) ≤ eventMass outcomes p + eventMass outcomes q := by
  induction outcomes with
  | nil => simp [eventMass]
  | cons z zs ih =>
    have rest := ih (fun y hy => positive y (by simp [hy]))
    have weight := positive z (by simp)
    obtain ⟨w, v⟩ := z
    cases hp : p w <;> cases hq : q w <;> simp [eventMass, hp, hq] at rest weight ⊢ <;> linarith

theorem joint_failure_bound {Ω : Type*} (outcomes : List (Ω × Rat)) (trials : List Trial)
    (failure : Trial → Ω → Bool) (positive : ∀ z ∈ outcomes, 0 ≤ z.2)
    (localRisk : ∀ d ∈ trials, eventMass outcomes (failure d) ≤ d.level) :
    eventMass outcomes (fun w => trials.any (fun d => failure d w)) ≤ (trials.map Trial.level).sum := by
  induction trials with
  | nil => simp [eventMass]
  | cons d ds ih =>
    have head := localRisk d (by simp)
    have tail := ih (fun e he => localRisk e (by simp [he]))
    have union := eventMass_union outcomes (failure d) (fun w => ds.any (fun e => failure e w)) positive
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    linarith

/-- The pushforward of the common law onto each win count assigns every event its
hypergeometric mass. This statement contains no condition on pairs of counts. -/
def JointGuarantee (cells : List Cell) (shares : List Rat) (alpha : Rat) (arms : Nat) : Prop :=
  let trials := plan cells shares alpha arms
  ∀ {Ω : Type} (outcomes : List (Ω × Rat)) (observed : Trial → Ω → Nat) (K : Trial → Nat),
    (∀ z ∈ outcomes, 0 ≤ z.2) → eventMass outcomes (fun _ => true) = 1 →
    (∀ d ∈ trials, K d ≤ d.population) →
    (∀ d ∈ trials, ∀ event : Nat → Bool,
      eventMass outcomes (fun w => event (observed d w)) =
        (FiniteSamplingConfidence.eventCount d.population (K d) d.sample event : Rat) /
        FiniteSamplingConfidence.total d.population d.sample) →
    eventMass outcomes (fun w => trials.any fun d =>
      decide (K d < lowerCount d.population d.sample (observed d w) d.level)) ≤ alpha

private theorem joint_of_plan {cells shares alpha arms} (h : planOK cells shares alpha arms = true) :
    JointGuarantee cells shares alpha arms := by
  simp [planOK, Bool.and_eq_true] at h
  intro Ω outcomes observed K positive _norm hk marginals
  let t := plan cells shares alpha arms
  have bound := joint_failure_bound outcomes t
    (fun d w => decide (K d < lowerCount d.population d.sample (observed d w) d.level)) positive
  apply le_trans (bound ?_) h.2.2.le
  intro d hd
  have fit := h.2.1 d hd
  rw [marginals d hd (fun n => decide (K d < lowerCount d.population d.sample n d.level))]
  exact FiniteSamplingConfidence.coverage (hk d hd) fit.1 fit.2

def Guarantees (cells : List Cell) (selected : List String) (rows : List Row)
    (shares : List Rat) (alpha margin : Rat) (arms : Nat) (reports : List Report) : Prop :=
  planOK cells shares alpha arms = true ∧ 0 ≤ margin ∧
  ∃ xs, reconstruct cells selected rows shares alpha arms = some xs ∧ xs.map (·.report margin) = reports ∧
    ∀ x ∈ xs,
      (∀ {A : Type} [DecidableEq A] (population winners : Finset A), winners ⊆ population →
       population.card = x.data.populationBlocks →
       UniformSubsetConfidence.failureFraction population winners x.cell.drawCount x.level ≤ x.level) ∧
      (∀ c : DecisionFrameBounds.Completion, c.Compatible x.data →
       (x.report margin).lowerWins ≤ (x.report margin).observedWins + wins c.utilityChanges margin →
       (x.report margin).gainLower ≤ DecisionFrameBounds.completedMean x.data.utilitySum c.utilityChanges x.data.populationBlocks)

theorem sound {cells selected rows shares alpha margin arms reports}
    (h : evaluate cells selected rows shares alpha margin arms = some reports) :
    Guarantees cells selected rows shares alpha margin arms reports := by
  unfold evaluate at h
  split at h
  next guard =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at guard
    refine ⟨guard.1, guard.2.1, ?_⟩
    cases e : reconstruct cells selected rows shares alpha arms with
    | none => simp [e] at h
    | some xs =>
      simp [e] at h
      refine ⟨xs, rfl, h, ?_⟩
      intro x _
      constructor
      · intro A inst pop winners sub card
        exact UniformSubsetConfidence.uniform_subset_coverage pop winners _ _ sub (card ▸ x.sampleFits) x.validLevel
      · intro c compatible onEvent
        exact gain_on_coverage compatible guard.2.1 onEvent
  next => contradiction

theorem joint_from_frame {cells selected rows shares alpha margin arms reports}
    (h : Guarantees cells selected rows shares alpha margin arms reports) :
    JointGuarantee cells shares alpha arms := joint_of_plan h.1

private theorem eventMass_mono {Ω : Type} (outcomes : List (Ω × Rat)) (a b : Ω → Bool)
    (positive : ∀ z ∈ outcomes, 0 ≤ z.2) (imp : ∀ w, a w = true → b w = true) :
    eventMass outcomes a ≤ eventMass outcomes b := by
  induction outcomes with
  | nil => simp [eventMass]
  | cons z zs ih =>
    have rest := ih (fun y hy => positive y (by simp [hy]))
    have weight := positive z (by simp)
    obtain ⟨w, v⟩ := z
    by_cases ha : a w = true
    · have hb := imp w ha
      simpa [eventMass, ha, hb] using rest
    · cases hb : b w <;> simp [eventMass, ha, hb] at rest weight ⊢ <;> linarith

/-- The probability of any overstated mean gain across the entire registered
design is at most alpha for every joint draw with the specified marginals.
The unopened block scores may depend on the draw; each trial's full count
of winners is fixed across draws. -/
def JointGainGuarantee (cells : List Cell) (shares : List Rat) (alpha margin : Rat) (arms : Nat) : Prop :=
  let trials := plan cells shares alpha arms
  ∀ {Ω : Type} (outcomes : List (Ω × Rat)) (opened : Trial → Ω → Observed)
    (missing : Trial → Ω → DecisionFrameBounds.Completion) (K : Trial → Nat),
    (∀ z ∈ outcomes, 0 ≤ z.2) → eventMass outcomes (fun _ => true) = 1 →
    (∀ d ∈ trials, K d ≤ d.population) →
    (∀ d ∈ trials, ∀ w, let x := opened d w; let c := missing d w
      x.data.populationBlocks = d.population ∧ x.cell.drawCount = d.sample ∧ x.level = d.level ∧
      c.Compatible x.data ∧ K d = wins x.gains margin + wins c.utilityChanges margin) →
    (∀ d ∈ trials, ∀ event : Nat → Bool,
      eventMass outcomes (fun w => event (wins (opened d w).gains margin)) =
      (FiniteSamplingConfidence.eventCount d.population (K d) d.sample event : Rat) /
        FiniteSamplingConfidence.total d.population d.sample) →
    eventMass outcomes (fun w => trials.any fun d =>
      let x := opened d w
      let c := missing d w
      decide (DecisionFrameBounds.completedMean x.data.utilitySum c.utilityChanges x.data.populationBlocks <
        (x.report margin).gainLower)) ≤ alpha

theorem joint_gain_from_frame {cells selected rows shares alpha margin arms reports}
    (h : Guarantees cells selected rows shares alpha margin arms reports) :
    JointGainGuarantee cells shares alpha margin arms := by
  intro Ω outcomes opened missing K pos norm counts consistent marginals
  have covered := joint_from_frame h outcomes (fun d w => wins (opened d w).gains margin)
    K pos norm counts marginals
  apply le_trans (eventMass_mono _ _ _ pos ?_) covered
  intro w failure
  obtain ⟨d, hd, shortfall⟩ := List.any_eq_true.mp failure
  apply List.any_eq_true.mpr
  refine ⟨d, hd, decide_eq_true ?_⟩
  obtain ⟨pop, sample, level, compat, fixed⟩ := consistent d hd w
  by_contra! hur
  have event : (opened d w |>.report margin).lowerWins ≤
             wins (opened d w).gains margin + wins (missing d w).utilityChanges margin := by
    simpa only [Observed.report, pop, sample, level, ← fixed] using hur
  have bound := gain_on_coverage compat h.2.1 event
  exact (not_lt_of_ge bound) (of_decide_eq_true shortfall)

end SciCert.Statistics.DecisionFrameConfidence

#print axioms SciCert.Statistics.DecisionFrameConfidence.checkReports_sound
#print axioms SciCert.Statistics.DecisionFrameConfidence.gain_on_coverage
#print axioms SciCert.Statistics.DecisionFrameConfidence.joint_failure_bound
#print axioms SciCert.Statistics.DecisionFrameConfidence.sound
#print axioms SciCert.Statistics.DecisionFrameConfidence.joint_from_frame

#print axioms SciCert.Statistics.DecisionFrameConfidence.joint_gain_from_frame
