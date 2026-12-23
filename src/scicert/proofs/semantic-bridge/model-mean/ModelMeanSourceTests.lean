import ModelMeanProgram
import ModelMeanTests

namespace SciCert.Scientific.ModelMeanSource
open SciCert.Scientific.ModelTargets SciCert.Scientific.Shared
set_option maxRecDepth 10000

def sourceExample : Program :=
  ⟨modelGoal,IntervalOutput.exampleData false,IntervalOutput.exampleData true,modelWitness⟩
def sourceCertificate : ProgramCertificate sourceExample :=
  (certifyProgram sourceExample).get (by decide +kernel)

theorem actual_source_model_mean : modelMeanMeaning sourceExample.goal := sourceCertificate.meaning
theorem actual_source_common_mean (context : StatisticalProgram.Context) (world : Claims.World) :
    Logic.meaning (ModelProgram.atomMeaning context) (.atom (.modelMean sourceExample.goal)) world :=
  sourceCertificate.common_conclusion context world

theorem source_codec_roundtrip : decodeProgram (programValue sourceExample)=some sourceExample :=
  decodeProgram_complete sourceExample

theorem different_output_witness_cannot_satisfy_goal :
    (certifyProgram {sourceExample with one:=IntervalOutput.exampleData false}).isNone=true := by decide +kernel
theorem swapped_output_witnesses_cannot_satisfy_goal :
    (certifyProgram {sourceExample with zero:=IntervalOutput.exampleData true,one:=IntervalOutput.exampleData false}).isNone=true := by decide +kernel
theorem empty_sampling_rejected :
    (certifyProgram {sourceExample with goal:={sourceExample.goal with count:=0}}).isNone=true := by decide +kernel
theorem invalid_exponential_rejected :
    (certifyProgram {sourceExample with witness:={sourceExample.witness with degree:=0}}).isNone=true := by decide +kernel
theorem numerical_budget_required :
    (certifyProgram {sourceExample with goal:={sourceExample.goal with radius:=sourceExample.witness.samplingRadius}}).isNone=true := by decide +kernel

#print axioms sourceCertificate
#print axioms actual_source_model_mean
#print axioms actual_source_common_mean
#print axioms source_codec_roundtrip
#print axioms different_output_witness_cannot_satisfy_goal
#print axioms swapped_output_witnesses_cannot_satisfy_goal
#print axioms empty_sampling_rejected
#print axioms invalid_exponential_rejected
#print axioms numerical_budget_required
end SciCert.Scientific.ModelMeanSource
