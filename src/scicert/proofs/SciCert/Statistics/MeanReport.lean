import SciCert.Statistics.UniformBox

/-! Source-bound observed arithmetic and typed application of model/law coverage.
An observed record is not a proof of its acquisition law. In particular, bounds
checked at recorded inputs do not prove a uniform bound for a random execution.
-/
namespace SciCert.Statistics.MeanReport
open scoped BigOperators
open MeasureTheory ProbabilityTheory SciCert.General
open SciCert.Scientific.Measures

structure Claim where
  procedure : UniformBox.Claim
  inputs : List (List ℚ)
  values : List ℚ
  executionError : ℚ
  center : ℚ
  radius : ℚ
  deriving DecidableEq

abbrev Count (c : Claim) := Fin c.procedure.base.statistics.count
abbrev Input (c : Claim) := c.procedure.base.family.model.Input
abbrev Output (c : Claim) := Value c.procedure.base.family.model.outputType ℝ
abbrev Sample (c : Claim) := Count c → Input c
def Claim.coordinate (c : Claim) (i : Count c)
    (k : AffineFamily.Coefficient c.procedure.base.family.model) : ℚ :=
  ((c.inputs[i.val]?.getD [])[k.val]?.getD 0)
def Claim.observed (c : Claim) (i : Count c) : ℚ := c.values[i.val]?.getD 0
def Claim.predicted (c : Claim) (i : Count c) : ℚ :=
  c.procedure.base.family.model.qoi.offset +
    ∑ k, c.coordinate i k * c.procedure.base.family.coefficient k

def Valid (c : Claim) : Prop :=
  c.procedure.base.family.Valid ∧ 0 < c.procedure.base.statistics.count ∧
  c.inputs.length = c.procedure.base.statistics.count ∧
  (∀ row ∈ c.inputs, row.length = c.procedure.base.family.model.rhs.length) ∧
  c.values.length = c.procedure.base.statistics.count ∧
  (∀ i k, c.procedure.base.family.model.lower k ≤ c.coordinate i k ∧
    c.coordinate i k ≤ c.procedure.base.family.model.upper k) ∧
  0 ≤ c.executionError ∧ (∀ i, |c.observed i - c.predicted i| ≤ c.executionError) ∧
  c.center = (∑ i, c.observed i) / (c.procedure.base.statistics.count : ℚ) ∧
  c.procedure.base.statistics.totalRadius + c.executionError ≤ c.radius ∧ 0 ≤ c.radius
instance (c : Claim) : Decidable (Valid c) := by unfold Valid; infer_instance

def recordedInput (c : Claim) (valid : Valid c) (i : Count c) : Input c :=
  ⟨fun k => (c.coordinate i k : ℝ), by
    intro k
    constructor
    · change (c.procedure.base.family.model.lower k : ℝ) ≤ (c.coordinate i k : ℝ)
      exact_mod_cast (valid.2.2.2.2.2.1 i k).1
    · change (c.coordinate i k : ℝ) ≤ (c.procedure.base.family.model.upper k : ℝ)
      exact_mod_cast (valid.2.2.2.2.2.1 i k).2⟩

def recordedOutput (c : Claim) (i : Count c) : Output c := ⟨(c.observed i : ℝ)⟩

noncomputable def average {n : Nat} (v : Fin n → ℝ) : ℝ := (∑ i, v i)/(n : ℝ)
noncomputable def predictor (c : Claim) (z : Sample c) : ℝ :=
  average (fun i => (c.procedure.base.family.report (z i)).value)

theorem measurable_predictor (c : Claim) : Measurable (predictor c) := by
  unfold predictor average AffineFamily.Claim.report
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  apply measurable_const.add
  apply Finset.measurable_sum
  intro k _
  exact ((measurable_pi_apply k).comp
    (measurable_subtype_coe.comp (measurable_pi_apply i))).mul_const _

theorem average_enclosure {n : Nat} (positive : 0 < n) (a b : Fin n → ℝ) (e : ℝ)
    (bound : ∀ i, |a i-b i| ≤ e) : |average a-average b| ≤ e := by
  have npos : (0 : ℝ) < n := by exact_mod_cast positive
  have sumBound : |∑ i, (a i-b i)| ≤ (n : ℝ)*e := by
    calc
      _ ≤ ∑ i, |a i-b i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin n, e := Finset.sum_le_sum (fun i _ => bound i)
      _ = _ := by simp
  unfold average
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos npos]
  exact (div_le_iff₀ npos).mpr (by nlinarith [sumBound])

theorem predicted_real (c : Claim) (z : Sample c) (i : Count c)
    (same : ∀ k, (z i).val k = (c.coordinate i k : ℝ)) :
    (c.procedure.base.family.report (z i)).value = (c.predicted i : ℝ) := by
  simp only [AffineFamily.Claim.report, Claim.predicted, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul, same]

theorem recorded_execution (c : Claim) (valid : Valid c) (i : Count c) :
    |(recordedOutput c i).value - (c.procedure.base.family.report (recordedInput c valid i)).value| ≤
      (c.executionError : ℝ) := by
  rw [predicted_real c (recordedInput c valid) i (fun _ => rfl)]
  change |(c.observed i : ℝ) - (c.predicted i : ℝ)| ≤ (c.executionError : ℝ)
  exact_mod_cast valid.2.2.2.2.2.2.2.1 i

theorem recorded_center (c : Claim) (valid : Valid c) :
    average (fun i => (recordedOutput c i).value) = (c.center : ℝ) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) valid.2.2.2.2.2.2.2.2.1
  simpa [average, recordedOutput] using h.symm

/-- Mathematical conditions for applying this procedure to an acquisition on
any probability space. The joint law concerns all n inputs, not their marginal
laws separately. Execution control holds almost surely over the procedure,
not just at one submitted record. -/
structure ApplicationConditions (c : Claim) (valid : c.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Sample c) (T : Ω → Output c) : Prop where
  input_measurable : Measurable Z
  joint_law : μ.map Z = UniformBox.samples c.procedure.base.family.model valid c.procedure.base.statistics.count
  execution_measurable : Measurable (fun ω => (T ω).value)
  execution_bound : ∀ᵐ ω ∂μ, |(T ω).value-predictor c (Z ω)| ≤ (c.executionError : ℝ)

theorem conditions_of_observation_bounds (c : Claim) (valid : Valid c)
    (modelValid : c.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Sample c)
    (Y : Count c → Ω → Output c) (inputMeasurable : Measurable Z)
    (jointLaw : μ.map Z = UniformBox.samples c.procedure.base.family.model modelValid c.procedure.base.statistics.count)
    (measurableY : ∀ i, Measurable (fun ω => (Y i ω).value))
    (execution : ∀ i, ∀ᵐ ω ∂μ,
      |(Y i ω).value-(c.procedure.base.family.report (Z ω i)).value| ≤ (c.executionError : ℝ)) :
    ApplicationConditions c modelValid μ Z (fun ω => ⟨average (fun i => (Y i ω).value)⟩) := by
  refine ⟨inputMeasurable,jointLaw,?_,?_⟩
  · exact (Finset.measurable_sum _ (fun i _ => measurableY i)).div_const _
  · have allErrors : ∀ᵐ ω ∂μ, ∀ i,
        |(Y i ω).value-(c.procedure.base.family.report (Z ω i)).value| ≤ (c.executionError : ℝ) :=
      (ae_all_iff).mpr execution
    filter_upwards [allErrors] with ω errors
    exact average_enclosure valid.2.1 _ _ _ errors

/-- A correct joint input law cannot excuse an execution that is systematically
outside its declared error budget. Observed arithmetic cannot discharge this
condition for such a procedure. -/
theorem shifted_execution_rejected (c : Claim) (valid : c.procedure.base.family.model.Valid)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → Sample c) (small : c.executionError < 1) :
    ¬ ApplicationConditions c valid μ Z (fun ω => ⟨predictor c (Z ω)+1⟩) := by
  intro conditions
  obtain ⟨ω, error⟩ := conditions.execution_bound.exists
  have strict : (c.executionError : ℝ) < 1 := by exact_mod_cast small
  have wrong : |predictor c (Z ω)+1-predictor c (Z ω)| = 1 := by simp
  change |predictor c (Z ω)+1-predictor c (Z ω)| ≤ (c.executionError : ℝ) at error
  rw [wrong] at error
  linarith

def RecordBinding (c : Claim) {Ω : Type} (Z : Ω → Sample c)
    (Y : Count c → Ω → Output c) (ω : Ω) : Prop :=
  (∀ i k, (Z ω i).val k = (c.coordinate i k : ℝ)) ∧
  (∀ i, (Y i ω).value = (c.observed i : ℝ))

theorem canonical_binding (c : Claim) (valid : Valid c) :
    RecordBinding c (fun _ : _root_.Unit => recordedInput c valid)
      (fun i _ => recordedOutput c i) () := ⟨fun _ _ => rfl, fun _ => rfl⟩

def ObservedRule (c : Claim) : Prop :=
  ∀ {Ω : Type} (Z : Ω → Sample c) (Y : Count c → Ω → Output c) (ω : Ω),
    RecordBinding c Z Y ω →
    average (fun i => (Y i ω).value) = (c.center : ℝ) ∧
    (∀ i, |(Y i ω).value-(c.procedure.base.family.report (Z ω i)).value| ≤
      (c.executionError : ℝ)) ∧
    ∀ target : Output c,
      ((c.center : ℝ)-(c.radius : ℝ) ≤ target.value ∧
        target.value ≤ (c.center : ℝ)+(c.radius : ℝ)) ↔
      (average (fun i => (Y i ω).value)-(c.radius : ℝ) ≤ target.value ∧
        target.value ≤ average (fun i => (Y i ω).value)+(c.radius : ℝ))

theorem observed_rule (c : Claim) (valid : Valid c) : ObservedRule c := by
  intro Ω Z Y ω same
  have center : average (fun i => (Y i ω).value) = (c.center : ℝ) := by
    simpa only [same.2,recordedOutput] using recorded_center c valid
  refine ⟨center, ?_, ?_⟩
  · intro i
    rw [same.2, predicted_real c (Z ω) i (same.1 i)]
    exact_mod_cast valid.2.2.2.2.2.2.2.1 i
  · intro target
    rw [center]

def ApplicationCoverage (c : Claim) : Prop :=
  ∃ (valid : c.procedure.base.family.model.Valid) (defined : c.procedure.base.family.model.Defined),
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → Sample c) (T : Ω → Output c), ApplicationConditions c valid μ Z T →
      μ.real {ω | ¬ ((T ω).value-(c.radius : ℝ) ≤
        (UniformBox.mean c.procedure.base.family.model valid defined).value ∧
        (UniformBox.mean c.procedure.base.family.model valid defined).value ≤
          (T ω).value+(c.radius : ℝ))} ≤ (c.procedure.base.statistics.risk : ℝ)

theorem application_coverage (c : Claim) (valid : Valid c)
    (coverage : c.procedure.denotation) : ApplicationCoverage c := by
  obtain ⟨modelValid, defined, bound⟩ := coverage
  refine ⟨modelValid, defined, ?_⟩
  intro Ω _ μ _ Z T conditions
  let target := (UniformBox.mean c.procedure.base.family.model modelValid defined).value
  let baseRadius : ℝ := c.procedure.base.statistics.totalRadius
  let bad : Set (Sample c) := {z | ¬ (predictor c z-baseRadius ≤ target ∧ target ≤ predictor c z+baseRadius)}
  have badMeasurable : MeasurableSet bad := by
    exact ((measurableSet_le ((measurable_predictor c).sub_const _) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_predictor c).add_const _))).compl
  have inherited : μ.real (Z ⁻¹' bad) ≤ (c.procedure.base.statistics.risk : ℝ) := by
    rw [← map_measureReal_apply conditions.input_measurable badMeasurable, conditions.joint_law]
    exact bound
  have inclusion : ∀ᵐ ω ∂μ,
      ω ∈ {ω | ¬ ((T ω).value-c.radius ≤ target ∧ target ≤ (T ω).value+c.radius)} →
      ω ∈ Z ⁻¹' bad := by
    filter_upwards [conditions.execution_bound] with ω execution
    intro failure inside
    apply failure
    have error := abs_le.mp execution
    have budget : baseRadius+(c.executionError : ℝ) ≤ (c.radius : ℝ) := by
      change (c.procedure.base.statistics.totalRadius : ℝ)+(c.executionError : ℝ) ≤ (c.radius : ℝ)
      exact_mod_cast valid.2.2.2.2.2.2.2.2.2.1
    constructor <;> linarith [inside.1,inside.2,error.1,error.2]
  apply le_trans ?_ inherited
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  exact measure_mono_ae inclusion

def Claim.denotation (c : Claim) : Prop := Valid c ∧ c.procedure.denotation ∧
  ObservedRule c ∧ ApplicationCoverage c

theorem compose (c : Claim) (valid : Valid c) (coverage : c.procedure.denotation) : c.denotation :=
  ⟨valid,coverage,observed_rule c valid,application_coverage c valid coverage⟩

#print axioms measurable_predictor
#print axioms average_enclosure
#print axioms predicted_real
#print axioms recorded_execution
#print axioms recorded_center
#print axioms canonical_binding
#print axioms conditions_of_observation_bounds
#print axioms shifted_execution_rejected
#print axioms observed_rule
#print axioms application_coverage
#print axioms compose
end SciCert.Statistics.MeanReport
