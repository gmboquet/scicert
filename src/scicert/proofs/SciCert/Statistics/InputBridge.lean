import SciCert.Statistics.MeanReport

/-! Coupled ideal and quantized inputs. The actual discrete law is a pushforward
of the ideal noise law, not asserted equal to a continuous uniform measure. -/
namespace SciCert.Statistics.InputBridge
open scoped BigOperators unitInterval
open MeasureTheory ProbabilityTheory SciCert.General

/-- The standard floor measurability argument (also in Mathlib's
MeasureTheory/Function/Floor), using the already pinned imported closure. -/
theorem measurable_floor : Measurable (Int.floor : ℝ → ℤ) :=
  measurable_to_countable (fun x => by
    simpa only [Int.preimage_floor_singleton] using measurableSet_Ico)

noncomputable def quantize (g : Nat) (positive : 0 < g) (u : I) : I :=
  ⟨(⌊(u : ℝ)*(g : ℝ)⌋ : ℝ)/(g : ℝ), by
    have gp : (0 : ℝ) < g := by exact_mod_cast positive
    have lower : (0 : ℝ) ≤ (⌊(u : ℝ)*(g : ℝ)⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg u.property.1 gp.le)
    have upper := (Int.floor_le ((u : ℝ)*(g : ℝ))).trans
      (mul_le_of_le_one_left gp.le u.property.2)
    exact ⟨div_nonneg lower gp.le,(div_le_one gp).mpr upper⟩⟩

theorem measurable_quantize (g : Nat) (positive : 0 < g) : Measurable (quantize g positive) := by
  apply Measurable.subtype_mk
  have castMeasurable : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
  exact (castMeasurable.comp (measurable_floor.comp (measurable_subtype_coe.mul_const (g : ℝ)))).div_const _

theorem quantize_error (g : Nat) (positive : 0 < g) (u : I) :
    |((quantize g positive u : I) : ℝ)-(u : ℝ)| ≤ 1/(g : ℝ) := by
  have gp : (0 : ℝ) < g := by exact_mod_cast positive
  have lo := Int.floor_le ((u : ℝ)*(g : ℝ))
  have hi := Int.lt_floor_add_one ((u : ℝ)*(g : ℝ))
  change |(⌊(u : ℝ)*(g : ℝ)⌋ : ℝ)/(g : ℝ)-(u : ℝ)| ≤ _
  rw [abs_le]
  have upper : (u : ℝ) ≤ (⌊(u : ℝ)*(g : ℝ)⌋ : ℝ)/(g : ℝ)+1/(g : ℝ) := by
    rw [← add_div]
    exact (le_div_iff₀ gp).mpr hi.le
  have lower : (⌊(u : ℝ)*(g : ℝ)⌋ : ℝ)/(g : ℝ) ≤ (u : ℝ) :=
    (div_le_iff₀ gp).mpr lo
  constructor
  · linarith
  · linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) gp.le]

theorem quantize_grid (g : Nat) (positive : 0 < g) (u : I) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ (g : ℤ) ∧ (quantize g positive u : ℝ) = (j : ℝ)/(g : ℝ) := by
  refine ⟨⌊(u : ℝ)*(g : ℝ)⌋,Int.floor_nonneg.mpr (mul_nonneg u.property.1 (Nat.cast_nonneg _)),?_,rfl⟩
  have h := (Int.floor_le ((u : ℝ)*(g : ℝ))).trans
    (mul_le_of_le_one_left (Nat.cast_nonneg g) u.property.2)
  exact_mod_cast h

structure Claim where
  report : MeanReport.Claim
  grid : Nat
  radius : ℚ
  deriving DecidableEq

def Claim.error (c : Claim) (k : AffineFamily.Coefficient c.report.procedure.base.family.model) : ℚ :=
  (c.report.procedure.base.family.model.upper k-c.report.procedure.base.family.model.lower k)/(c.grid : ℚ)
def Claim.shift (c : Claim) : ℚ :=
  ∑ k, |c.report.procedure.base.family.coefficient k| * c.error k
def Claim.inflated (c : Claim) : MeanReport.Claim :=
  {c.report with executionError := c.report.executionError+c.shift, radius := c.radius}
def Valid (c : Claim) : Prop := 0 < c.grid ∧ c.report.radius+c.shift ≤ c.radius
instance (c : Claim) : Decidable (Valid c) := by unfold Valid; infer_instance

theorem error_nonnegative (c : Claim) (record : MeanReport.Valid c.report)
    (k : AffineFamily.Coefficient c.report.procedure.base.family.model) : 0 ≤ c.error k := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sub_nonneg.mpr (record.1.1.2.2.2.2.2.1 k)
theorem shift_nonnegative (c : Claim) (record : MeanReport.Valid c.report) : 0 ≤ c.shift :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (error_nonnegative c record k))

theorem inflated_valid (c : Claim) (valid : Valid c) (record : MeanReport.Valid c.report) :
    MeanReport.Valid c.inflated := by
  have sp := shift_nonnegative c record
  obtain ⟨f,n,il,rows,vl,box,ep,errors,center,budget,rp⟩ := record
  refine ⟨f,n,il,rows,vl,box,?_,?_,center,?_,?_⟩
  · change 0 ≤ c.report.executionError+c.shift
    linarith
  · intro i
    exact (errors i).trans (le_add_of_nonneg_right sp)
  · change c.report.procedure.base.statistics.totalRadius+(c.report.executionError+c.shift) ≤ c.radius
    linarith [valid.2]
  · change 0 ≤ c.radius
    linarith [valid.2]

noncomputable def quantizedInput (m : AffineFamily.Model) (valid : m.Valid)
    (g : Nat) (positive : 0 < g) (u : UniformBox.Noise m) : m.Input :=
  UniformBox.input m valid (fun k => quantize g positive (u k))
theorem measurable_quantizedInput (m : AffineFamily.Model) (valid : m.Valid)
    (g : Nat) (positive : 0 < g) : Measurable (quantizedInput m valid g positive) :=
  (UniformBox.measurable_input m valid).comp
    (measurable_pi_lambda _ (fun k => (measurable_quantize g positive).comp (measurable_pi_apply k)))

theorem input_error (m : AffineFamily.Model) (valid : m.Valid) (g : Nat) (positive : 0 < g)
    (u : UniformBox.Noise m) (k : AffineFamily.Coefficient m) :
    |(quantizedInput m valid g positive u).val k-(UniformBox.input m valid u).val k| ≤
      ((m.upper k : ℝ)-(m.lower k : ℝ))/(g : ℝ) := by
  have width : (0 : ℝ) ≤ (m.upper k : ℝ)-(m.lower k : ℝ) := by
    exact_mod_cast sub_nonneg.mpr (valid.2.2.2.2.2.1 k)
  change |((m.lower k : ℝ)+((m.upper k : ℝ)-(m.lower k : ℝ))*(quantize g positive (u k) : ℝ)) -
    ((m.lower k : ℝ)+((m.upper k : ℝ)-(m.lower k : ℝ))*(u k : ℝ))| ≤ _
  calc
    _ = |(m.upper k : ℝ)-(m.lower k : ℝ)| * |(quantize g positive (u k) : ℝ)-(u k : ℝ)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ ((m.upper k : ℝ)-(m.lower k : ℝ))*(1/(g : ℝ)) := by
      rw [abs_of_nonneg width]
      exact mul_le_mul_of_nonneg_left (quantize_error g positive (u k)) width
    _ = _ := by ring

theorem predictor_error (c : Claim) (record : MeanReport.Valid c.report)
    (actual ideal : c.report.procedure.base.family.model.Input)
    (enclosed : ∀ k, |actual.val k-ideal.val k| ≤ (c.error k : ℝ)) :
    |(c.report.procedure.base.family.report actual).value -
      (c.report.procedure.base.family.report ideal).value| ≤ (c.shift : ℝ) := by
  simp only [AffineFamily.Claim.report]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  calc
    _ ≤ ∑ k, |(actual.val k-ideal.val k) * (c.report.procedure.base.family.coefficient k : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |(c.report.procedure.base.family.coefficient k : ℝ)| * (c.error k : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (enclosed k) (abs_nonneg _)
    _ = _ := by simp [Claim.shift]

structure ApplicationConditions (c : Claim) (valid : c.report.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ideal actual : Ω → MeanReport.Sample c.report) (T : Ω → MeanReport.Output c.report) : Prop where
  ideal_measurable : Measurable ideal
  ideal_joint_law : μ.map ideal = UniformBox.samples c.report.procedure.base.family.model valid c.report.procedure.base.statistics.count
  actual_measurable : Measurable actual
  input_enclosure : ∀ᵐ ω ∂μ, ∀ i k, |(actual ω i).val k-(ideal ω i).val k| ≤ (c.error k : ℝ)
  execution_measurable : Measurable (fun ω => (T ω).value)
  execution_bound : ∀ᵐ ω ∂μ, |(T ω).value-MeanReport.predictor c.report (actual ω)| ≤ (c.report.executionError : ℝ)

theorem transport_conditions (c : Claim) (record : MeanReport.Valid c.report)
    (valid : c.report.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ideal actual : Ω → MeanReport.Sample c.report) (T : Ω → MeanReport.Output c.report)
    (conditions : ApplicationConditions c valid μ ideal actual T) :
    MeanReport.ApplicationConditions c.inflated valid μ ideal T := by
  refine ⟨conditions.ideal_measurable,conditions.ideal_joint_law,conditions.execution_measurable,?_⟩
  filter_upwards [conditions.input_enclosure,conditions.execution_bound] with ω inputs execution
  have shift := MeanReport.average_enclosure record.2.1
    (fun i => (c.report.procedure.base.family.report (actual ω i)).value)
    (fun i => (c.report.procedure.base.family.report (ideal ω i)).value)
    (c.shift : ℝ) (fun i => predictor_error c record _ _ (inputs i))
  change |(T ω).value-MeanReport.predictor c.report (ideal ω)| ≤ ((c.report.executionError+c.shift : ℚ) : ℝ)
  rw [Rat.cast_add]
  exact (abs_sub_le _ (MeanReport.predictor c.report (actual ω)) _).trans (add_le_add execution shift)

abbrev NoiseSample (c : Claim) := MeanReport.Count c.report → UniformBox.Noise c.report.procedure.base.family.model
noncomputable def noiseLaw (c : Claim) : Measure (NoiseSample c) := Measure.pi (fun _ => UniformBox.noiseLaw _)
instance (c : Claim) : IsProbabilityMeasure (noiseLaw c) := by unfold noiseLaw; infer_instance
def idealInputs (c : Claim) (valid : c.report.procedure.base.family.model.Valid) (u : NoiseSample c) :
    MeanReport.Sample c.report := fun i => UniformBox.input _ valid (u i)
noncomputable def actualInputs (c : Claim) (valid : c.report.procedure.base.family.model.Valid)
    (positive : 0 < c.grid) (u : NoiseSample c) : MeanReport.Sample c.report :=
  fun i => quantizedInput _ valid c.grid positive (u i)

theorem measurable_actualInputs (c : Claim) (valid : c.report.procedure.base.family.model.Valid)
    (positive : 0 < c.grid) : Measurable (actualInputs c valid positive) :=
  measurable_pi_lambda _ (fun i => (measurable_quantizedInput _ valid c.grid positive).comp (measurable_pi_apply i))
noncomputable def actualLaw (c : Claim) (valid : c.report.procedure.base.family.model.Valid)
    (positive : 0 < c.grid) : Measure (MeanReport.Sample c.report) :=
  (noiseLaw c).map (actualInputs c valid positive)
instance (c : Claim) (valid : c.report.procedure.base.family.model.Valid) (positive : 0 < c.grid) :
    IsProbabilityMeasure (actualLaw c valid positive) :=
  Measure.isProbabilityMeasure_map (measurable_actualInputs c valid positive).aemeasurable

theorem canonical_conditions (c : Claim) (record : MeanReport.Valid c.report)
    (valid : c.report.procedure.base.family.model.Valid) (positive : 0 < c.grid) :
    ApplicationConditions c valid (noiseLaw c) (idealInputs c valid) (actualInputs c valid positive)
      (fun u => ⟨MeanReport.predictor c.report (actualInputs c valid positive u)⟩) := by
  have idealMeasurable : Measurable (idealInputs c valid) :=
    measurable_pi_lambda _ (fun i => (UniformBox.measurable_input _ valid).comp (measurable_pi_apply i))
  have actualMeasurable : Measurable (actualInputs c valid positive) :=
    measurable_pi_lambda _ (fun i => (measurable_quantizedInput _ valid c.grid positive).comp (measurable_pi_apply i))
  refine ⟨idealMeasurable,?_,actualMeasurable,?_,(MeanReport.measurable_predictor c.report).comp actualMeasurable,?_⟩
  · exact Measure.pi_map_pi (fun _ => (UniformBox.measurable_input _ valid).aemeasurable)
  · apply Filter.Eventually.of_forall
    intro u i k
    simpa [Claim.error] using input_error _ valid c.grid positive (u i) k
  · apply Filter.Eventually.of_forall
    intro u
    simpa using (show (0 : ℝ) ≤ (c.report.executionError : ℝ) by exact_mod_cast record.2.2.2.2.2.2.1)

def CoupledCoverage (c : Claim) : Prop :=
  ∃ (valid : c.report.procedure.base.family.model.Valid) (defined : c.report.procedure.base.family.model.Defined),
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ideal actual : Ω → MeanReport.Sample c.report) (T : Ω → MeanReport.Output c.report),
      ApplicationConditions c valid μ ideal actual T →
      μ.real {ω | ¬ ((T ω).value-c.radius ≤ (UniformBox.mean _ valid defined).value ∧
        (UniformBox.mean _ valid defined).value ≤ (T ω).value+c.radius)} ≤
        (c.report.procedure.base.statistics.risk : ℝ)

theorem coupled_coverage (c : Claim) (valid : Valid c) (proof : c.report.denotation) : CoupledCoverage c := by
  obtain ⟨modelValid,defined,coverage⟩ := MeanReport.application_coverage c.inflated
    (inflated_valid c valid proof.1) proof.2.1
  refine ⟨modelValid,defined,?_⟩
  intro Ω _ μ _ ideal actual T conditions
  exact coverage μ ideal T (transport_conditions c proof.1 modelValid μ ideal actual T conditions)

def CanonicalCoverage (c : Claim) : Prop :=
  ∃ (positive : 0 < c.grid) (valid : c.report.procedure.base.family.model.Valid)
      (defined : c.report.procedure.base.family.model.Defined),
    (noiseLaw c).real {u | ¬ (MeanReport.predictor c.report (actualInputs c valid positive u)-c.radius ≤
      (UniformBox.mean _ valid defined).value ∧ (UniformBox.mean _ valid defined).value ≤
      MeanReport.predictor c.report (actualInputs c valid positive u)+c.radius)} ≤
        (c.report.procedure.base.statistics.risk : ℝ)

theorem canonical_coverage (c : Claim) (valid : Valid c) (proof : c.report.denotation) : CanonicalCoverage c := by
  obtain ⟨modelValid,defined,coverage⟩ := coupled_coverage c valid proof
  exact ⟨valid.1,modelValid,defined,coverage (noiseLaw c) (idealInputs c modelValid)
    (actualInputs c modelValid valid.1) _ (canonical_conditions c proof.1 modelValid valid.1)⟩

def GridLawCoverage (c : Claim) : Prop :=
  ∃ (positive : 0 < c.grid) (valid : c.report.procedure.base.family.model.Valid)
      (defined : c.report.procedure.base.family.model.Defined),
    (actualLaw c valid positive).real {x | ¬ (MeanReport.predictor c.report x-c.radius ≤
      (UniformBox.mean _ valid defined).value ∧ (UniformBox.mean _ valid defined).value ≤
      MeanReport.predictor c.report x+c.radius)} ≤ (c.report.procedure.base.statistics.risk : ℝ)
theorem grid_law_coverage (c : Claim) (valid : Valid c) (proof : c.report.denotation) : GridLawCoverage c := by
  obtain ⟨positive,modelValid,defined,bound⟩ := canonical_coverage c valid proof
  refine ⟨positive,modelValid,defined,?_⟩
  rw [actualLaw, map_measureReal_apply (measurable_actualInputs c modelValid positive)]
  · exact bound
  · exact ((measurableSet_le ((MeanReport.measurable_predictor c.report).sub_const _) measurable_const).inter
      (measurableSet_le measurable_const ((MeanReport.measurable_predictor c.report).add_const _))).compl

def Claim.denotation (c : Claim) : Prop := Valid c ∧ c.report.denotation ∧
  c.inflated.denotation ∧ CoupledCoverage c ∧ CanonicalCoverage c ∧ GridLawCoverage c
theorem compose (c : Claim) (valid : Valid c) (proof : c.report.denotation) : c.denotation :=
  ⟨valid,proof,MeanReport.compose c.inflated (inflated_valid c valid proof.1) proof.2.1,
    coupled_coverage c valid proof,canonical_coverage c valid proof,grid_law_coverage c valid proof⟩

#print axioms measurable_floor
#print axioms quantize_grid
#print axioms quantize_error
#print axioms measurable_quantize
#print axioms error_nonnegative
#print axioms shift_nonnegative
#print axioms inflated_valid
#print axioms measurable_quantizedInput
#print axioms input_error
#print axioms predictor_error
#print axioms transport_conditions
#print axioms canonical_conditions
#print axioms coupled_coverage
#print axioms canonical_coverage
#print axioms measurable_actualInputs
#print axioms grid_law_coverage
#print axioms compose
end SciCert.Statistics.InputBridge
