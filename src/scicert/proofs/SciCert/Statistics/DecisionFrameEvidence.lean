import SciCert.Statistics.DecisionFrameBounds

/-! Deterministic finite-frame reconstruction from a host-projected roster, draw
and opened normalized scores. Score production, the draw law, measurement
authority and eligibility are separate obligations of the campaign. -/
namespace SciCert.Statistics.DecisionFrameEvidence

structure Thresholds where
  gain : Rat
  brier : Rat
  success : Rat
  deriving DecidableEq

structure Block where
  name : String
  cases : List String
  deriving DecidableEq

structure Cell where
  name : String
  blocks : List Block
  drawCount : Nat
  thresholds : Thresholds
  deriving DecidableEq

structure Row where
  caseId : String
  baseUtility : Rat
  candidateUtility : Rat
  baseBrier : Rat
  candidateBrier : Rat
  informative : Bool
  criterionSatisfied : Bool
  abstained : Bool
  deriving DecidableEq

structure Report where
  gainLo : Rat
  gainHi : Rat
  brierLo : Rat
  brierHi : Rat
  successLo : Option Rat
  opportunities : Nat
  successes : Nat
  populationBlocks : Nat
  sampleBlocks : Nat
  gainOK : Bool
  brierOK : Bool
  informativeOK : Bool
  met : Bool
  deriving DecidableEq

def unitScore (v : Rat) : Bool := decide (0 ≤ v ∧ v ≤ 1)

def validRow (r : Row) : Bool :=
  [r.baseUtility, r.candidateUtility, r.baseBrier, r.candidateBrier].all unitScore

def informativeSuccess (r : Row) : Bool :=
  r.informative && r.criterionSatisfied && !r.abstained && decide (0 < r.candidateUtility)

private def blockMean (f : Row → Rat) (rows : List Row) : Rat :=
  (rows.map f).sum / (rows.length : Rat)

/-- The summary fields have concrete count witnesses from the selected complete blocks. -/
structure Analyzed where
  cell : Cell
  data : DecisionFrameBounds.Summary
  valid : data.Valid
  nonnegativeSuccess : 0 ≤ cell.thresholds.success

private def analyze (selected : List String) (rows : List Row) (cell : Cell) : Option Analyzed := do
  let t := cell.thresholds
  guard (0 ≤ t.gain ∧ t.gain ≤ 1 ∧ -1 ≤ t.brier ∧ t.brier ≤ 1 ∧ t.success ≤ 1)
  let opened := cell.blocks.filter (fun b => selected.contains b.name)
  guard (0 < cell.drawCount ∧ cell.drawCount = opened.length)
  let observations ← opened.mapM (fun b =>
    b.cases.mapM (fun name => rows.find? (fun r => r.caseId == name)))
  let observed := observations.flatten
  let s : DecisionFrameBounds.Summary := {
    utilitySum := (observations.map (blockMean (fun r => r.candidateUtility - r.baseUtility))).sum
    brierSum := (observations.map (blockMean (fun r => r.candidateBrier - r.baseBrier))).sum
    populationBlocks := cell.blocks.length
    missingBlocks := cell.blocks.length - opened.length
    observedSuccesses := observed.countP informativeSuccess
    observedOpportunities := observed.countP Row.informative
    missingCases := (cell.blocks.flatMap Block.cases).length - observed.length }
  if hv : s.Valid ∧ 0 ≤ cell.thresholds.success then
    return ⟨cell, s, hv.1, hv.2⟩
  else failure

/-- Match raw observations to the selected block roster before evaluating any threshold.
A case ID belongs to exactly one block. Each selected block opens all of its cases. -/
def reconstruct (cells : List Cell) (selected : List String) (rows : List Row) :
    Option (List Analyzed) := do
  let blocks := cells.flatMap Cell.blocks
  let names := blocks.map Block.name
  let cases := blocks.flatMap Block.cases
  let seen := rows.map Row.caseId
  let required := (blocks.filter (fun b => selected.contains b.name)).flatMap Block.cases
  guard (2 ≤ cells.length ∧ (cells.map Cell.name).Nodup)
  guard (names.Nodup ∧ cases.Nodup ∧ selected.Nodup ∧ seen.Nodup)
  guard (blocks.all (fun b => !b.cases.isEmpty))
  guard (selected.all names.contains && required.all seen.contains && seen.all required.contains)
  guard (rows.all validRow)
  cells.mapM (analyze selected rows)

def Analyzed.report (x : Analyzed) : Report :=
  let s := x.data
  let t := x.cell.thresholds
  ⟨s.gainLo, s.gainHi, s.brierLo, s.brierHi, s.successLo,
   s.observedOpportunities, s.observedSuccesses, s.populationBlocks, s.populationBlocks - s.missingBlocks,
   decide (t.gain ≤ s.gainLo), decide (s.brierHi ≤ t.brier),
   decide (DecisionFrameBounds.passesFraction t.success s.successLo), decide (DecisionFrameBounds.meets s t.gain t.brier t.success)⟩

def evaluate (cells : List Cell) (selected : List String) (rows : List Row) : Option (List Report) :=
  (reconstruct cells selected rows).map (List.map Analyzed.report)

/-- A completion may assign any normalized scores to every remaining case, grouped
in nonempty blocks. The inequalities do not require independence of the assignments. -/
def CaseCompletionFits (s : DecisionFrameBounds.Summary) (blocks : List (List Row)) : Prop :=
  blocks.length = s.missingBlocks ∧ blocks.flatten.length = s.missingCases ∧
    ∀ b ∈ blocks, 0 < b.length ∧ ∀ r ∈ b, validRow r = true

def caseCompletion (blocks : List (List Row)) : DecisionFrameBounds.Completion :=
  ⟨blocks.map (blockMean (fun r => r.candidateUtility - r.baseUtility)),
   blocks.map (blockMean (fun r => r.candidateBrier - r.baseBrier)),
   blocks.flatten.countP informativeSuccess, blocks.flatten.countP Row.informative⟩

private theorem boundedBlockMeans (blocks : List (List Row)) (before after : Row → Rat)
    (nonempty : ∀ b ∈ blocks, 0 < b.length)
    (normalized : ∀ b ∈ blocks, ∀ r ∈ b, (0 ≤ before r ∧ before r ≤ 1) ∧ (0 ≤ after r ∧ after r ≤ 1)) :
    DecisionFrameBounds.boundedChanges (blocks.map (blockMean (fun r => after r - before r))) := by
  intro q hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  unfold blockMean
  have changes : DecisionFrameBounds.boundedChanges (b.map (fun r => after r - before r)) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hv
    obtain ⟨pre, post⟩ := normalized b hb r hr
    exact DecisionFrameBounds.paired_change_bounded pre post
  simpa using DecisionFrameBounds.block_mean_bounded (xs := b.map (fun r => after r - before r))
    (by simpa using nonempty b hb) changes

theorem case_completion_compatible {s : DecisionFrameBounds.Summary} {blocks : List (List Row)}
    (h : CaseCompletionFits s blocks) : (caseCompletion blocks).Compatible s := by
  obtain ⟨nb, nc, hb⟩ := h
  have score (b) (b_mem : b ∈ blocks) (r) (r_mem : r ∈ b) (v : Rat)
      (member : v ∈ [r.baseUtility, r.candidateUtility, r.baseBrier, r.candidateBrier]) :
      0 ≤ v ∧ v ≤ 1 := by
    have all := List.all_eq_true.mp ((hb b b_mem).2 r r_mem)
    exact of_decide_eq_true (all v member)
  refine ⟨by simpa [caseCompletion] using nb, by simpa [caseCompletion] using nb, ?_, ?_, ?_, ?_⟩
  · exact boundedBlockMeans blocks Row.baseUtility Row.candidateUtility (fun b m => (hb b m).1)
      (fun b m r n => ⟨score b m r n _ (by simp), score b m r n _ (by simp)⟩)
  · exact boundedBlockMeans blocks Row.baseBrier Row.candidateBrier (fun b m => (hb b m).1)
      (fun b m r n => ⟨score b m r n _ (by simp), score b m r n _ (by simp)⟩)
  · apply List.countP_mono_left
    intro r _ success
    simp [informativeSuccess, Bool.and_eq_true] at success
    exact success.1.1.1
  · exact (List.countP_le_length (p := Row.informative) (l := blocks.flatten)).trans nc.le

/-- Every checked range applies to all completions with bounded paired differences;
for a cell marked as meeting its thresholds, the thresholds hold for all such completions. -/
def FrameGuarantees (cells : List Cell) (selected : List String) (rows : List Row)
    (reports : List Report) : Prop :=
  ∃ xs, reconstruct cells selected rows = some xs ∧ xs.map Analyzed.report = reports ∧
    ∀ x ∈ xs, (∀ blocks, CaseCompletionFits x.data blocks → (caseCompletion blocks).Compatible x.data) ∧
      DecisionFrameBounds.BoundsForAllCompletions x.data ∧
      (x.report.met = true ↔
        DecisionFrameBounds.SafeForAllCompletions x.data x.cell.thresholds.gain x.cell.thresholds.brier
          x.cell.thresholds.success)

theorem sound {cells : List Cell} {selected : List String} {rows : List Row} {reports : List Report}
    (h : evaluate cells selected rows = some reports) : FrameGuarantees cells selected rows reports := by
  unfold evaluate at h
  cases e : reconstruct cells selected rows with
  | none => simp [e] at h
  | some xs =>
    simp [e] at h
    refine ⟨xs, e, h, ?_⟩
    intro x _
    refine ⟨fun _ => case_completion_compatible, DecisionFrameBounds.bounds_all_completions x.valid, ?_⟩
    change decide (DecisionFrameBounds.meets _ _ _ _) = true ↔ _
    rw [decide_eq_true_eq]
    exact DecisionFrameBounds.meets_iff_all_completions x.valid x.nonnegativeSuccess

end SciCert.Statistics.DecisionFrameEvidence

#print axioms SciCert.Statistics.DecisionFrameEvidence.case_completion_compatible
#print axioms SciCert.Statistics.DecisionFrameEvidence.sound
