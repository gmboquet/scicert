import SciCert.UQ.CoupledPlannedWorlds

namespace SciCert.UQ.CoupledPlannedReleaseWorlds

open MeasureTheory Set
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedPredictiveMeasure (Masses)
open CalibratedForecastInstruments (Instrument)
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction WorldIntegrals)
open CoupledPosteriorPredictive (Registration)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledJointPredictionLaw (Coupling)
open CoupledJointPrediction (instruments jointMass)
open CoupledJointPredictionEvent (readingEvent)
open CoupledCensoredComparison (fittedLaw)
open CoupledCensoredReports (Rows rowMasses)

def outcomeBand (hit : Bool) (b : Band) : Band :=
  if hit then b else (1-b.2,1-b.1)

/-- Select the likelihood of the released bit from each original forecast;
a world without a fitted probability stays undefined on either outcome. -/
def observedView (hit : Bool) (v : CoupledPlannedWorlds.View) : CoupledCensoredComparison.View :=
  let first := v.firstProbability.map (outcomeBand hit)
  let second := v.secondProbability.map (outcomeBand hit)
  let zero := decide (v.firstKind = "zero-evidence" ∨ v.secondKind = "zero-evidence")
  ⟨first,second,CoupledCensoredComparison.verdict zero first second⟩

noncomputable section

variable {n : Nat} {w : World n} {held : List String} {is : List Instrument}

/-- Probability of the observed event under the fitted original history and
noise law. Only positive fitted evidence gives it a probability interpretation. -/
def observedProbability (m : ForecastModel w held) (c : Coupling is m.calibrated) (hit : Bool) : ℝ :=
  (fittedLaw m c).real (readingEvent m is hit)

structure WorldSound (m : ForecastModel w held) (c : Coupling is m.calibrated) (hit : Bool)
    (fit selected : Band) (reported : Option Band) : Prop where
  fitted : MassBound fit m.originalEvidence
  outcome : MassBound selected (jointMass m c hit)
  normalized : 0 < m.originalEvidence → IsProbabilityMeasure (fittedLaw m c) ∧
    observedProbability m c hit = jointMass m c hit / m.originalEvidence
  bounded : ∀ b, reported = some b → 0 < m.originalEvidence ∧ Contains b (observedProbability m c hit)
  unavailable : reported = none ↔ fit.1 ≤ 0

private theorem world_sound {m : ForecastModel w held} {c : Coupling is m.calibrated}
    {target fit : Band} {yes no : Masses} {inside : Option Band} {kind : String}
    (original : CoupledPlannedWorlds.WorldSound m c fit yes.evidence inside kind)
    (physics : CoupledPlannedExperiment.WorldBounds m c target fit yes no) (hit : Bool) :
    WorldSound m c hit fit (if hit then yes.evidence else no.evidence) (inside.map (outcomeBand hit)) := by
  have selected : MassBound (if hit then yes.evidence else no.evidence) (jointMass m c hit) := by
    cases hit with
    | false => exact (physics.outcome false).1
    | true => exact (physics.outcome true).1
  have nonnegative : 0 ≤ jointMass m c hit :=
    (show (0 : ℝ) ≤ (((if hit then yes.evidence else no.evidence).1 : ℚ) : ℝ) by
      exact_mod_cast selected.nonnegative).trans selected.lower
  have normalized (pos : 0 < m.originalEvidence) :
      IsProbabilityMeasure (fittedLaw m c) ∧ observedProbability m c hit = jointMass m c hit / m.originalEvidence := by
    refine ⟨(original.normalized pos).1,?_⟩
    rw [observedProbability,Measure.real,fittedLaw,Measure.smul_apply,smul_eq_mul,
      physics.totalMeasure,physics.outcomeMeasure hit,ENNReal.toReal_mul,ENNReal.toReal_inv,
      ENNReal.toReal_ofReal pos.le,ENNReal.toReal_ofReal nonnegative,div_eq_mul_inv,mul_comm]
  refine ⟨original.fitted,selected,normalized,?_,?_⟩
  · intro B published
    obtain ⟨b,built,eq⟩ := Option.map_eq_some_iff.mp published
    obtain ⟨positive,bound⟩ := original.bounded b built
    subst B
    refine ⟨positive,?_⟩
    cases hit with
    | true => exact bound
    | false =>
      have offset : jointMass m c false = m.originalEvidence - jointMass m c true := by
        linarith only [physics.partition]
      have actual : observedProbability m c false = 1 - CoupledPlannedWorlds.insideProbability m c := by
        rw [(normalized positive).2,(original.normalized positive).2,offset,sub_div,div_self positive.ne']
      rw [actual]
      simpa only [outcomeBand,Bool.false_eq_true,if_false,Contains,Rat.cast_sub,Rat.cast_one] using
        And.intro (sub_le_sub_left bound.2 1) (sub_le_sub_left bound.1 1)
  · rw [← original.unavailable]
    cases inside <;> simp

private theorem zero_kind {m : ForecastModel w held} {c : Coupling is m.calibrated}
    {base selected : Band} {reported : Option Band} {kind : String}
    (h : CoupledPlannedWorlds.WorldSound m c base selected reported kind)
    (fromOriginal : kind = CoupledPlannedWorlds.bandKind (decide (base.2 = 0)) reported) :
    kind = "zero-evidence" ↔ base.2 = 0 := by
  rw [fromOriginal]
  by_cases zero : base.2 = 0
  · have missing : reported = none := h.unavailable.mpr (by
      exact_mod_cast h.fitted.lower.trans (h.fitted.zero_of_upper zero).le)
    simp [missing,CoupledPlannedWorlds.bandKind,zero]
  · cases reported with
    | none => simp [CoupledPlannedWorlds.bandKind,zero]
    | some b => by_cases same : b.1 = b.2 <;> simp [CoupledPlannedWorlds.bandKind,zero,same]

private def fit (r : WorldIntegrals) : Band := r.integral.masses.evidence

private def selectedMass (inside outside : Rows) (r : WorldIntegrals) (hit : Bool) : Band :=
  if hit then (rowMasses inside r).evidence else (rowMasses outside r).evidence

/-- The pair remains bound to its original world and law pins. The verdict is
about the observed binary reading likelihood conditional on the previous fit. -/
def Sound (s : Reconstruction) (lookup : String → String → Option (World n))
    (qs : List Registration) (widths : List ℚ) (inside outside : Rows) (pair : String × String)
    (v : CoupledPlannedWorlds.View) (hit : Bool) : Prop :=
  let o := observedView hit v
  pair.1 ≠ pair.2 ∧ ∃ a ∈ s.worlds, ∃ b ∈ s.worlds, a.name = pair.1 ∧ b.name = pair.2 ∧
    (∀ r ∈ [a,b], ∃ w, lookup r.name r.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
       CoupledPosteriorCanonical.IsCanonical w s.withheld m.toWorldModel ∧
       Nonempty (Coupling (instruments qs widths) m.calibrated)) ∧
    ∀ w₁, lookup a.name a.lawPin = some w₁ → ∀ (m₁ : ForecastModel w₁ s.withheld)
      (c₁ : Coupling (instruments qs widths) m₁.calibrated),
    ∀ w₂, lookup b.name b.lawPin = some w₂ → ∀ (m₂ : ForecastModel w₂ s.withheld)
      (c₂ : Coupling (instruments qs widths) m₂.calibrated),
      WorldSound m₁ c₁ hit (fit a) (selectedMass inside outside a hit) o.firstProbability ∧
      WorldSound m₂ c₂ hit (fit b) (selectedMass inside outside b hit) o.secondProbability ∧
      CoupledCensoredComparison.OrderSound o (jointMass m₁ c₁ hit) m₁.originalEvidence
        (jointMass m₂ c₂ hit) m₂.originalEvidence

variable {s : Reconstruction} {lookup : String → String → Option (World n)}
  {qs : List Registration} {widths : List ℚ} {inside outside : Rows}

theorem reconstructed_observed {pair : String × String} {v : CoupledPlannedWorlds.View}
    (planned : CoupledPlannedWorlds.Sound s lookup qs widths inside outside pair v) (hit : Bool)
    (experiment : CoupledPlannedExperiment.Sound s lookup qs widths inside outside) :
    Sound s lookup qs widths inside outside pair v hit := by
  obtain ⟨distinct,a,ma,b,mb,na,nb,_,bounds⟩ := planned
  refine ⟨distinct,a,ma,b,mb,na,nb,?_,?_⟩
  · intro r hr
    apply experiment.canonical r
    rcases List.mem_cons.mp hr with same | rest
    · simpa [same] using ma
    · have same : r = b := List.mem_singleton.mp rest
      simpa [same] using mb
  intro w₁ wa m₁ c₁ w₂ wb m₂ c₂
  obtain ⟨first,second,_,issued⟩ := bounds w₁ wa m₁ c₁ w₂ wb m₂ c₂
  have firstFit := world_sound first (experiment.worldBounds a ma w₁ wa m₁ c₁) hit
  have secondFit := world_sound second (experiment.worldBounds b mb w₂ wb m₂ c₂) hit
  refine ⟨firstFit,secondFit,?_⟩
  have firstZero : v.firstKind = "zero-evidence" ↔ (fit a).2 = 0 :=
    zero_kind first (by rw [issued] <;> rfl)
  have secondZero : v.secondKind = "zero-evidence" ↔ (fit b).2 = 0 :=
    zero_kind second (by rw [issued] <;> rfl)
  have firstBound (B) (given : (observedView hit v).firstProbability = some B) :
      0 < m₁.originalEvidence ∧ Contains B (jointMass m₁ c₁ hit / m₁.originalEvidence) := by
    obtain ⟨pos,contained⟩ := firstFit.bounded B given
    exact ⟨pos,(firstFit.normalized pos).2 ▸ contained⟩
  have secondBound (B) (given : (observedView hit v).secondProbability = some B) :
      0 < m₂.originalEvidence ∧ Contains B (jointMass m₂ c₂ hit / m₂.originalEvidence) := by
    obtain ⟨pos,contained⟩ := secondFit.bounded B given
    exact ⟨pos,(secondFit.normalized pos).2 ▸ contained⟩
  have nonnegative : 0 ≤ jointMass m₁ c₁ hit :=
    (show (0 : ℝ) ≤ ((selectedMass inside outside a hit).1 : ℝ) by
      exact_mod_cast firstFit.outcome.nonnegative).trans firstFit.outcome.lower
  have order := CoupledCensoredComparison.order_sound firstFit.fitted secondFit.fitted nonnegative firstBound secondBound
  simpa only [observedView,firstZero,secondZero] using order

#print axioms reconstructed_observed

end
end SciCert.UQ.CoupledPlannedReleaseWorlds
