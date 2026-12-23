import SciCert.Statistics.Risk

/-! Measurable joint calibration/prediction semantics on one arbitrary
probability space. Selection is valid only inside a finite family whose bad
events have simultaneous marginal bounds on that same law. No independence,
fixed-selector, or product-of-marginals premise is introduced. -/
namespace SciCert.Statistics.JointCalibration
open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- An actual probability law on an already declared measurable space. -/
structure Law (Ω : Type*) [MeasurableSpace Ω] where
  measure : Measure Ω
  isProbability : IsProbabilityMeasure measure

/-- A total measurable execution procedure, not just a realized report. -/
structure Procedure (Ω R : Type*) [MeasurableSpace Ω] [MeasurableSpace R] where
  execute : Ω → R
  measurable_execute : Measurable execute

/-- A measurable good event; its complement is the failure event. -/
structure Event (Ω : Type*) [MeasurableSpace Ω] where
  good : Set Ω
  measurable : MeasurableSet good

def Event.bad {Ω : Type*} [MeasurableSpace Ω] (event : Event Ω) : Set Ω := event.goodᶜ

/-- Coverage events are measurable predicates of the complete procedure output. -/
def Procedure.event {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (procedure : Procedure Ω R) (good : Set R) (measurable : MeasurableSet good) : Event Ω where
  good := procedure.execute ⁻¹' good
  measurable := procedure.measurable_execute measurable

/-- The event after data-dependent selection. The selector is part of the world;
no fixed-procedure coverage statement is silently reused. -/
def selectedGood {Ω ι : Type*} [MeasurableSpace Ω]
    (family : ι → Event Ω) (choose : Ω → ι) : Set Ω :=
  {ω | ω ∈ (family (choose ω)).good}

theorem measurable_selectedGood {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (family : ι → Event Ω) (choose : Ω → ι)
    (fibers : ∀ i, MeasurableSet {ω | choose ω = i}) : MeasurableSet (selectedGood family choose) := by
  have equality : selectedGood family choose =
      ⋃ i, {ω | choose ω = i} ∩ (family i).good := by
    ext ω
    simp only [selectedGood, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro selected
      exact ⟨choose ω, rfl, selected⟩
    · rintro ⟨i, chosen, good⟩
      simpa [chosen] using good
  rw [equality]
  exact MeasurableSet.iUnion (fun i => (fibers i).inter (family i).measurable)

/-- Package a measurable selected event for composition with another event. -/
def select {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (family : ι → Event Ω) (choose : Ω → ι)
    (fibers : ∀ i, MeasurableSet {ω | choose ω = i}) : Event Ω where
  good := selectedGood family choose
  measurable := measurable_selectedGood family choose fibers

/-- Two marginal bad-event bounds on one arbitrary probability law imply joint
coverage. Arbitrary correlation and shared world-specific bias are retained. -/
theorem joint_coverage {Ω : Type*} [MeasurableSpace Ω]
    (law : Law Ω) (calibration prediction : Event Ω) (calibrationRisk predictionRisk : ℝ)
    (calibration_budget : Risk.Bound law.measure calibration.bad calibrationRisk)
    (prediction_budget : Risk.Bound law.measure prediction.bad predictionRisk) :
    1 - calibrationRisk - predictionRisk ≤ law.measure.real (calibration.good ∩ prediction.good) := by
  letI := law.isProbability
  have partition := measureReal_add_measureReal_compl (μ := law.measure)
    (calibration.measurable.inter prediction.measurable)
  have union := Risk.union law.measure calibration_budget prediction_budget
  have complement : (calibration.good ∩ prediction.good)ᶜ = calibration.bad ∪ prediction.bad :=
    Set.compl_inter calibration.good prediction.good
  rw [← complement] at union
  rw [measureReal_univ_eq_one] at partition
  have uncapped : min (1 : ℝ) (calibrationRisk + predictionRisk) ≤ calibrationRisk + predictionRisk :=
    min_le_right _ _
  linarith [union.bound]

/-- Selection consumes the simultaneous family union budget supplied by
`Risk.selected`; it does not multiply marginal coverages or assume that the
selected procedure was fixed before seeing the data. -/
theorem selected_calibration_coverage {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (law : Law Ω) (family : ι → Event Ω) (choose : Ω → ι)
    (fibers : ∀ i, MeasurableSet {ω | choose ω = i}) (familyRisk : ι → ℝ)
    (family_budget : ∀ i, Risk.Bound law.measure (family i).bad (familyRisk i))
    (prediction : Event Ω) (predictionRisk : ℝ)
    (prediction_budget : Risk.Bound law.measure prediction.bad predictionRisk) :
    1 - min 1 (∑ i, familyRisk i) - predictionRisk ≤
      law.measure.real (selectedGood family choose ∩ prediction.good) := by
  letI := law.isProbability
  let selected := select family choose fibers
  have raw := Risk.selected law.measure (fun i => (family i).bad) familyRisk family_budget choose
  have selected_budget : Risk.Bound law.measure selected.bad (min 1 (∑ i, familyRisk i)) := by
    simpa [selected, select, Event.bad, selectedGood] using raw
  exact joint_coverage law selected prediction _ predictionRisk selected_budget prediction_budget

#print axioms measurable_selectedGood
#print axioms joint_coverage
#print axioms selected_calibration_coverage

end SciCert.Statistics.JointCalibration
