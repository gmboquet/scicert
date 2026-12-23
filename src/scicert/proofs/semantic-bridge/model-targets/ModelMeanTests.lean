import ModelMean
import BernoulliMeanTests
import ModelTargetRegistry
import ModelTargetSyntax

namespace SciCert.Scientific.ModelTargets
open SciCert.Scientific.Objects SciCert.Scientific.Shared
open SciCert.Scientific.SymbolicStatistics
set_option maxRecDepth 10000

private def lit (s : String) (q : Rat) (spelling : rational? s=some q) : RationalLiteral :=
  ⟨s,q,rational_sound spelling⟩
private def low := lit "-1/12" (-1/12) (by decide +kernel)
private def high := lit "11/60" (11/60) (by decide +kernel)
private def reportRange := lit "3/25" (3/25) (by decide +kernel)
private def zero := lit "0/1" 0 (by decide +kernel)

def modelPair : ModelPair :=
  ⟨OutputGoal.ofData (IntervalOutput.exampleData false),OutputGoal.ofData (IntervalOutput.exampleData true)⟩
def modelGoal : ModelMeanGoal := ⟨modelPair,4096,symbolicGoal.radius,symbolicGoal.risk⟩
def modelWitness : MeanWitness := ⟨low,high,symbolicWitness.samplingRadius,2⟩
def modelCertificate : ModelMeanCertificate modelGoal modelWitness :=
  (certifyModelMean modelGoal modelWitness).get (by decide +kernel)

theorem actual_model_mean_without_exact_ideal_inputs : modelMeanMeaning modelGoal :=
  modelCertificate.meaning ⟨certificate_meaning (IntervalOutput.exampleCertificate false),
    certificate_meaning (IntervalOutput.exampleCertificate true)⟩

def actual_model_common_proof (context : StatisticalProgram.Context) :
    Logic.ProofDAG (ModelProgram.registry context) (.atom (.modelMean modelGoal)) [] :=
  ModelProgram.transportProof modelCertificate
    (.registered (.output (IntervalOutput.exampleCertificate false)))
    (.registered (.output (IntervalOutput.exampleCertificate true)))

theorem actual_model_common_conclusion (context : StatisticalProgram.Context) (world : Claims.World) :
    Logic.meaning (ModelProgram.atomMeaning context) (.atom (.modelMean modelGoal)) world :=
  (actual_model_common_proof context).closed world

theorem numerical_budget_required :
    (certifyModelMean {modelGoal with radius:=symbolicWitness.samplingRadius} modelWitness).isNone=true := by decide +kernel

/- 3/25 contains the reported 1/10 but excludes the continuum value1/8.
   A declared report range cannot justify a bound on the ideal model. -/
theorem report_range_is_not_model_range :
    (certifyModelMean modelGoal {modelWitness with lower:=zero,upper:=reportRange}).isNone=true := by decide +kernel

theorem no_empty_sampling :
    (certifyModelMean {modelGoal with count:=0} modelWitness).isNone=true := by decide +kernel
theorem no_zero_risk_by_this_rule :
    (certifyModelMean {modelGoal with risk:=zero} modelWitness).isNone=true := by decide +kernel
theorem no_fake_exponential :
    (certifyModelMean modelGoal {modelWitness with degree:=0}).isNone=true := by decide +kernel
theorem no_path_enumeration_at_large_count :
    (certifyModelMean {modelGoal with count:=1000000000} modelWitness).isSome=true := by decide +kernel

theorem invalid_model_has_no_defined_output : ¬ModelWellDefined ⟨[],[],[],[]⟩ := by
  rintro ⟨q,⟨context,u,weak,value⟩,unique⟩
  have impossible := context.shape.nonempty
  simp [OutputModel.cells] at impossible

theorem arbitrary_total_default_is_not_existence :
    modelOutput ⟨[],[],[],[]⟩=0 ∧ ¬ModelWellDefined ⟨[],[],[],[]⟩ := by
  refine ⟨?_,invalid_model_has_no_defined_output⟩
  rw [modelOutput,dif_neg invalid_model_has_no_defined_output]

theorem changing_numerics_does_not_change_scientific_target
    (g : OutputGoal) (candidate : List RationalLiteral) (energy tolerance report : RationalLiteral) :
    modelValue {g with candidate:=candidate,energyUpper:=energy,outputUpper:=tolerance,reported:=report}=modelValue g :=
  modelValue_numeric_fields_invariant g candidate energy tolerance report

theorem old_literal_target_goal_is_not_a_model_target_goal :
    (decodeModelMean (meanValue symbolicGoal)).isNone=true := by decide +kernel

theorem model_goal_codec_roundtrip : decodeModelMean (modelMeanValue modelGoal)=some modelGoal :=
  decodeModelMean_complete modelGoal

#print axioms modelCertificate
#print axioms actual_model_mean_without_exact_ideal_inputs
#print axioms actual_model_common_proof
#print axioms actual_model_common_conclusion
#print axioms numerical_budget_required
#print axioms report_range_is_not_model_range
#print axioms no_empty_sampling
#print axioms no_zero_risk_by_this_rule
#print axioms no_fake_exponential
#print axioms no_path_enumeration_at_large_count
#print axioms invalid_model_has_no_defined_output
#print axioms arbitrary_total_default_is_not_existence
#print axioms changing_numerics_does_not_change_scientific_target
#print axioms old_literal_target_goal_is_not_a_model_target_goal
#print axioms model_goal_codec_roundtrip
end SciCert.Scientific.ModelTargets
