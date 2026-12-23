import SciCert.Statistics.JointCalibration

/-! Dependence-safe composition of time-uniform procedures, measurable stopping,
finite-family selection, prediction, and execution failure on one common law.
No independence, fixed-stopping, or conditioning-on-success premise is used. -/
namespace SciCert.Statistics.AdaptiveComposition
open MeasureTheory ProbabilityTheory
open scoped BigOperators
open SciCert.Statistics.JointCalibration

/-- The good event obtained by evaluating a time-indexed family at a stopping
rule. The rule is a function of the same world as every procedure. -/
def stoppedGood {Ω : Type*} [MeasurableSpace Ω]
    (family : ℕ → Event Ω) (τ : Ω → ℕ) : Set Ω :=
  selectedGood family τ

/-- Countably many measurable stopping fibers make the stopped event measurable.
A time-uniform risk premise is still required; measurability alone gives no
coverage. -/
theorem measurable_stoppedGood {Ω : Type*} [MeasurableSpace Ω]
    (family : ℕ → Event Ω) (τ : Ω → ℕ)
    (fibers : ∀ n, MeasurableSet {ω | τ ω = n}) : MeasurableSet (stoppedGood family τ) := by
  have equality : stoppedGood family τ = ⋃ n, {ω | τ ω = n} ∩ (family n).good := by
    ext ω
    simp only [stoppedGood, selectedGood, Set.mem_setOf_eq, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · intro stopped
      exact ⟨τ ω, rfl, stopped⟩
    · rintro ⟨n, stoppedAt, good⟩
      simpa [stoppedAt] using good
  rw [equality]
  exact MeasurableSet.iUnion (fun n => (fibers n).inter (family n).measurable)

/-- Package a measurably stopped procedure for further event composition. -/
def stop {Ω : Type*} [MeasurableSpace Ω]
    (family : ℕ → Event Ω) (τ : Ω → ℕ)
    (fibers : ∀ n, MeasurableSet {ω | τ ω = n}) : Event Ω where
  good := stoppedGood family τ
  measurable := measurable_stoppedGood family τ fibers

/-- A bound on the bad event at some time applies at the selected stopping time.
This is the event-level content used by confidence sequences; a fixed-time bound
would not justify this theorem. -/
theorem stopped_budget {Ω : Type*} [MeasurableSpace Ω]
    (law : Law Ω) (family : ℕ → Event Ω) (τ : Ω → ℕ)
    (fibers : ∀ n, MeasurableSet {ω | τ ω = n}) (risk : ℝ)
    (uniform : Risk.Bound law.measure {ω | ∃ n, ω ∈ (family n).bad} risk) :
    Risk.Bound law.measure (stop family τ fibers).bad risk := by
  letI := law.isProbability
  refine ⟨(measureReal_mono ?_).trans uniform.bound⟩
  intro ω stopped
  exact ⟨τ ω, stopped⟩

/-- Compose measurable stopping, post-selection calibration, prediction, and
execution failure on one arbitrary probability law. Each calibration family
member must have a time-uniform bound. The execution good event is conjoined,
not conditioned on, so failed executions remain in the probability space and
pay their explicit risk allocation. Arbitrary dependence is retained. -/
theorem stopped_selected_failure_coverage {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (law : Law Ω) (family : ι → ℕ → Event Ω) (τ : ι → Ω → ℕ)
    (stopping_fibers : ∀ i n, MeasurableSet {ω | τ i ω = n})
    (choose : Ω → ι) (selector_fibers : ∀ i, MeasurableSet {ω | choose ω = i})
    (familyRisk : ι → ℝ)
    (uniform : ∀ i, Risk.Bound law.measure {ω | ∃ n, ω ∈ (family i n).bad} (familyRisk i))
    (prediction execution : Event Ω) (predictionRisk executionRisk : ℝ)
    (prediction_budget : Risk.Bound law.measure prediction.bad predictionRisk)
    (execution_budget : Risk.Bound law.measure execution.bad executionRisk) :
    1 - min 1 (∑ i, familyRisk i) - min 1 (predictionRisk + executionRisk) ≤
      law.measure.real
        (selectedGood (fun i => stop (family i) (τ i) (stopping_fibers i)) choose ∩
          (prediction.good ∩ execution.good)) := by
  letI := law.isProbability
  let stopped := fun i => stop (family i) (τ i) (stopping_fibers i)
  let safe : Event Ω := {
    good := prediction.good ∩ execution.good
    measurable := prediction.measurable.inter execution.measurable
  }
  have stopped_budgets : ∀ i, Risk.Bound law.measure (stopped i).bad (familyRisk i) := by
    intro i
    exact stopped_budget law (family i) (τ i) (stopping_fibers i) (familyRisk i) (uniform i)
  have safe_budget : Risk.Bound law.measure safe.bad (min 1 (predictionRisk + executionRisk)) := by
    simpa [safe, Event.bad, Set.compl_inter] using
      (Risk.union law.measure prediction_budget execution_budget)
  simpa [stopped, safe] using
    (selected_calibration_coverage law stopped choose selector_fibers familyRisk stopped_budgets
      safe (min 1 (predictionRisk + executionRisk)) safe_budget)

#print axioms measurable_stoppedGood
#print axioms stopped_budget
#print axioms stopped_selected_failure_coverage

end SciCert.Statistics.AdaptiveComposition
