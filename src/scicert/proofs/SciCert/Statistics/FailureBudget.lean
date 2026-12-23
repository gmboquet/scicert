import SciCert.Statistics.InputBridge
import SciCert.Statistics.Risk

namespace SciCert.Statistics.FailureBudget
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory SciCert.General

structure Claim where
  bridge : InputBridge.Claim
  lawRisk : ℚ
  inputRisk : ℚ
  executionRisk : ℚ
  totalRisk : ℚ
  deriving DecidableEq
def Claim.allocated (c : Claim) : ℚ :=
  min 1 (c.bridge.report.procedure.base.statistics.risk+c.lawRisk+c.inputRisk+c.executionRisk)
def Valid (c : Claim) : Prop :=
  0 ≤ c.lawRisk ∧ c.lawRisk ≤ 1 ∧ 0 ≤ c.inputRisk ∧ c.inputRisk ≤ 1 ∧
  0 ≤ c.executionRisk ∧ c.executionRisk ≤ 1 ∧ c.allocated ≤ c.totalRisk ∧ c.totalRisk ≤ 1 ∧ 0 ≤ c.totalRisk
instance (c : Claim) : Decidable (Valid c) := by unfold Valid Claim.allocated; infer_instance

structure ApplicationConditions (c : Claim) (valid : c.bridge.report.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ideal actual : Ω → MeanReport.Sample c.bridge.report) (T : Ω → MeanReport.Output c.bridge.report)
    (inputBad executionBad : Set Ω) : Prop where
  ideal_measurable : Measurable ideal
  law_domination : ∀ E : Set (MeanReport.Sample c.bridge.report), MeasurableSet E →
    μ.real (ideal ⁻¹' E) ≤ (UniformBox.samples _ valid _).real E+(c.lawRisk : ℝ)
  actual_measurable : Measurable actual
  input_risk : Risk.Bound μ inputBad (c.inputRisk : ℝ)
  execution_risk : Risk.Bound μ executionBad (c.executionRisk : ℝ)
  input_enclosure : ∀ ω, ω ∉ inputBad → ∀ i k,
    |(actual ω i).val k-(ideal ω i).val k| ≤ (c.bridge.error k : ℝ)
  execution_measurable : Measurable (fun ω => (T ω).value)
  execution_enclosure : ∀ ω, ω ∉ executionBad →
    |(T ω).value-MeanReport.predictor c.bridge.report (actual ω)| ≤ (c.bridge.report.executionError : ℝ)

def Coverage (c : Claim) : Prop :=
  ∃ (valid : c.bridge.report.procedure.base.family.model.Valid)
      (defined : c.bridge.report.procedure.base.family.model.Defined),
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ideal actual : Ω → MeanReport.Sample c.bridge.report) (T : Ω → MeanReport.Output c.bridge.report)
      (inputBad executionBad : Set Ω),
      ApplicationConditions c valid μ ideal actual T inputBad executionBad →
      μ.real {ω | ¬ ((T ω).value-c.bridge.radius ≤ (UniformBox.mean _ valid defined).value ∧
        (UniformBox.mean _ valid defined).value ≤ (T ω).value+c.bridge.radius)} ≤ (c.totalRisk : ℝ)

theorem coverage (c : Claim) (valid : Valid c) (proof : c.bridge.denotation) : Coverage c := by
  obtain ⟨modelValid,defined,bound⟩ := proof.2.1.2.1
  refine ⟨modelValid,defined,?_⟩
  intro Ω _ μ _ ideal actual T inputBad executionBad conditions
  let target := (UniformBox.mean c.bridge.report.procedure.base.family.model modelValid defined).value
  let radius : ℝ := c.bridge.report.procedure.base.statistics.totalRadius
  let bad : Set (MeanReport.Sample c.bridge.report) :=
    {z | ¬ (MeanReport.predictor c.bridge.report z-radius ≤ target ∧ target ≤ MeanReport.predictor c.bridge.report z+radius)}
  have measurableBad : MeasurableSet bad :=
    ((measurableSet_le ((MeanReport.measurable_predictor c.bridge.report).sub_const _) measurable_const).inter
      (measurableSet_le measurable_const ((MeanReport.measurable_predictor c.bridge.report).add_const _))).compl
  have sourceBound : Risk.Bound μ (ideal ⁻¹' bad)
      ((c.bridge.report.procedure.base.statistics.risk : ℝ)+(c.lawRisk : ℝ)) :=
    ⟨(conditions.law_domination bad measurableBad).trans (add_le_add_right bound _)⟩
  have inclusion : {ω | ¬ ((T ω).value-c.bridge.radius ≤ target ∧ target ≤ (T ω).value+c.bridge.radius)} ⊆
      ideal ⁻¹' bad ∪ inputBad ∪ executionBad := by
    intro ω failure
    by_cases inputFailure : ω ∈ inputBad
    · exact Or.inl (Or.inr inputFailure)
    by_cases executionFailure : ω ∈ executionBad
    · exact Or.inr executionFailure
    left; left
    intro inside
    apply failure
    have inputShift := MeanReport.average_enclosure proof.2.1.1.2.1
      (fun i => (c.bridge.report.procedure.base.family.report (actual ω i)).value)
      (fun i => (c.bridge.report.procedure.base.family.report (ideal ω i)).value)
      (c.bridge.shift : ℝ) (fun i => InputBridge.predictor_error _ proof.2.1.1 _ _
        (conditions.input_enclosure ω inputFailure i))
    have execution := conditions.execution_enclosure ω executionFailure
    have combined := (abs_sub_le (T ω).value (MeanReport.predictor c.bridge.report (actual ω))
      (MeanReport.predictor c.bridge.report (ideal ω))).trans (add_le_add execution inputShift)
    have error := abs_le.mp combined
    have budget : radius+(c.bridge.report.executionError : ℝ)+(c.bridge.shift : ℝ) ≤ (c.bridge.radius : ℝ) := by
      have a := proof.2.1.1.2.2.2.2.2.2.2.2.2.1
      have b := proof.1.2
      have ar : (c.bridge.report.procedure.base.statistics.totalRadius : ℝ)+(c.bridge.report.executionError : ℝ) ≤
          (c.bridge.report.radius : ℝ) := by exact_mod_cast a
      have br : (c.bridge.report.radius : ℝ)+(c.bridge.shift : ℝ) ≤ (c.bridge.radius : ℝ) := by exact_mod_cast b
      change (c.bridge.report.procedure.base.statistics.totalRadius : ℝ)+_+_ ≤ _
      linarith
    constructor <;> linarith [inside.1,inside.2,error.1,error.2]
  have transferred := Risk.transfer μ _ _ _ _ _ _ _ sourceBound conditions.input_risk conditions.execution_risk inclusion
  have allocated : min (1 : ℝ)
      ((c.bridge.report.procedure.base.statistics.risk : ℝ)+(c.lawRisk : ℝ)+(c.inputRisk : ℝ)+(c.executionRisk : ℝ)) ≤
      (c.totalRisk : ℝ) := by exact_mod_cast valid.2.2.2.2.2.2.1
  exact transferred.bound.trans allocated

/-- The threshold event uses an actual normalized Lebesgue law, not an asserted
producer Bernoulli parameter. -/
theorem unit_threshold (q : ℚ) (nonnegative : 0 ≤ q) (small : q ≤ 1) :
    UniformBox.unitLaw.real {u : I | (u : ℝ) ≤ (q : ℝ)} = (q : ℝ) :=
  UniformUnit.threshold_mass _ (by exact_mod_cast nonnegative) (by exact_mod_cast small)

abbrev Noise (c : Claim) := InputBridge.NoiseSample c.bridge × I
noncomputable def noiseLaw (c : Claim) : Measure (Noise c) :=
  (InputBridge.noiseLaw c.bridge).prod UniformBox.unitLaw
instance (c : Claim) : IsProbabilityMeasure (noiseLaw c) := by unfold noiseLaw; infer_instance
def idealInputs (c : Claim) (valid : c.bridge.report.procedure.base.family.model.Valid) (u : Noise c) :=
  InputBridge.idealInputs c.bridge valid u.1
noncomputable def actualInputs (c : Claim) (valid : c.bridge.report.procedure.base.family.model.Valid)
    (positive : 0 < c.bridge.grid) (u : Noise c) := InputBridge.actualInputs c.bridge valid positive u.1
def fault (c : Claim) : Set (Noise c) := {u | (u.2 : ℝ) ≤ (c.executionRisk : ℝ)}
theorem measurable_fault (c : Claim) : MeasurableSet (fault c) :=
  measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const
noncomputable def reported (c : Claim) (valid : c.bridge.report.procedure.base.family.model.Valid)
    (positive : 0 < c.bridge.grid) (u : Noise c) : MeanReport.Output c.bridge.report :=
  by
  classical
  exact ⟨if u ∈ fault c then MeanReport.predictor c.bridge.report (actualInputs c valid positive u)+1
    else MeanReport.predictor c.bridge.report (actualInputs c valid positive u)⟩

theorem fault_risk (c : Claim) (valid : Valid c) : (noiseLaw c).real (fault c) = (c.executionRisk : ℝ) := by
  change ((InputBridge.noiseLaw c.bridge).prod UniformBox.unitLaw).real
    (Prod.snd ⁻¹' {u : I | (u : ℝ) ≤ (c.executionRisk : ℝ)}) = _
  rw [← map_measureReal_apply measurable_snd (measurableSet_le measurable_subtype_coe measurable_const),
    (measurePreserving_snd (μ := InputBridge.noiseLaw c.bridge) (ν := UniformBox.unitLaw)).map_eq]
  exact unit_threshold _ valid.2.2.2.2.1 valid.2.2.2.2.2.1

theorem canonical_conditions (c : Claim) (valid : Valid c) (proof : c.bridge.denotation)
    (modelValid : c.bridge.report.procedure.base.family.model.Valid) :
    ApplicationConditions c modelValid (noiseLaw c) (idealInputs c modelValid)
      (actualInputs c modelValid proof.1.1) (reported c modelValid proof.1.1) ∅ (fault c) := by
  classical
  have old := InputBridge.canonical_conditions c.bridge proof.2.1.1 modelValid proof.1.1
  have idealMeas : Measurable (idealInputs c modelValid) := old.ideal_measurable.comp measurable_fst
  have actualMeas : Measurable (actualInputs c modelValid proof.1.1) := old.actual_measurable.comp measurable_fst
  have joint : (noiseLaw c).map (idealInputs c modelValid) = UniformBox.samples _ modelValid _ := by
    change ((InputBridge.noiseLaw c.bridge).prod UniformBox.unitLaw).map
      (InputBridge.idealInputs c.bridge modelValid ∘ Prod.fst) = _
    rw [← Measure.map_map old.ideal_measurable measurable_fst,
      (measurePreserving_fst (μ := InputBridge.noiseLaw c.bridge) (ν := UniformBox.unitLaw)).map_eq]
    exact old.ideal_joint_law
  refine ⟨idealMeas,?_,actualMeas,?_,⟨le_of_eq (fault_risk c valid)⟩,?_,?_,?_⟩
  · intro E measurableE
    rw [← map_measureReal_apply idealMeas measurableE,joint]
    exact le_add_of_nonneg_right (by exact_mod_cast valid.1)
  · constructor
    simpa using (show (0 : ℝ) ≤ (c.inputRisk : ℝ) by exact_mod_cast valid.2.2.1)
  · intro u _ i k
    simpa [actualInputs,idealInputs,InputBridge.actualInputs,InputBridge.idealInputs,InputBridge.Claim.error] using
      InputBridge.input_error _ modelValid c.bridge.grid proof.1.1 (u.1 i) k
  · exact (((MeanReport.measurable_predictor c.bridge.report).comp actualMeas).add_const 1).ite
      (measurable_fault c) ((MeanReport.measurable_predictor c.bridge.report).comp actualMeas)
  · intro u safe
    change |(if u ∈ fault c then _ else _)-_| ≤ _
    rw [if_neg safe,sub_self,abs_zero]
    exact_mod_cast proof.2.1.1.2.2.2.2.2.2.1

def CanonicalCoverage (c : Claim) : Prop :=
  ∃ (positive : 0 < c.bridge.grid) (valid : c.bridge.report.procedure.base.family.model.Valid)
      (defined : c.bridge.report.procedure.base.family.model.Defined),
    (noiseLaw c).real {u | ¬ ((reported c valid positive u).value-c.bridge.radius ≤
      (UniformBox.mean _ valid defined).value ∧ (UniformBox.mean _ valid defined).value ≤
      (reported c valid positive u).value+c.bridge.radius)} ≤ (c.totalRisk : ℝ)

theorem canonical_coverage (c : Claim) (valid : Valid c) (proof : c.bridge.denotation) : CanonicalCoverage c := by
  obtain ⟨modelValid,defined,bound⟩ := coverage c valid proof
  exact ⟨proof.1.1,modelValid,defined,bound (noiseLaw c) (idealInputs c modelValid)
    (actualInputs c modelValid proof.1.1) (reported c modelValid proof.1.1) ∅ (fault c) (canonical_conditions c valid proof modelValid)⟩

def Claim.denotation (c : Claim) : Prop := Valid c ∧ c.bridge.denotation ∧ Coverage c ∧ CanonicalCoverage c
theorem compose (c : Claim) (valid : Valid c) (proof : c.bridge.denotation) : c.denotation :=
  ⟨valid,proof,coverage c valid proof,canonical_coverage c valid proof⟩

#print axioms coverage
#print axioms unit_threshold
#print axioms measurable_fault
#print axioms fault_risk
#print axioms canonical_conditions
#print axioms canonical_coverage
#print axioms compose
end SciCert.Statistics.FailureBudget
