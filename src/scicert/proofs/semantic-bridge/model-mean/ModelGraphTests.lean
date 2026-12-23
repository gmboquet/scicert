import ModelGraphProgram
import ModelMeanSourceTests

namespace SciCert.Scientific.ModelGraph
open SciCert.Wire SciCert.Scientific.ModelTargets SciCert.Scientific.Shared
set_option maxRecDepth 10000

private def certificateRef (digest : String) (valid : Graph.digestSyntax digest=true) : Ref "certificate" :=
  ⟨⟨digest,"certificate","0.5"⟩,valid,rfl,rfl⟩
private def zeroRef := certificateRef ("sha256:"++String.mk (List.replicate 64 '0')) (by decide +kernel)
private def oneRef := certificateRef ("sha256:"++String.mk (List.replicate 64 '1')) (by decide +kernel)
private def meanRef := certificateRef ("sha256:"++String.mk (List.replicate 64 '2')) (by decide +kernel)

def graphExample : ProgramData := ⟨none,[
  ⟨zeroRef,.atom (.modelOutput modelGoal.pair.zero),.output (IntervalOutput.exampleData false)⟩,
  ⟨oneRef,.atom (.modelOutput modelGoal.pair.one),.output (IntervalOutput.exampleData true)⟩,
  ⟨meanRef,.atom (.modelMean modelGoal),.mean modelWitness zeroRef oneRef⟩],[meanRef]⟩
def graphRequest : Request := ⟨0,meanRef,.atom (.modelMean modelGoal)⟩
def graphCertificate : ProgramCertificate graphExample graphRequest none :=
  (certifyProgram graphExample graphRequest none).get (by decide +kernel)

theorem graph_empty_effects : graphCertificate.selected.assumptions=[] := by decide +kernel

theorem actual_graph_model_mean (world : Claims.World) :
    Logic.meaning (ModelProgram.atomMeaning graphCertificate.context) (.atom (.modelMean modelGoal)) world :=
  let selected : Logic.ProofDAG (ModelProgram.registry graphCertificate.context) graphCertificate.selected.claim [] :=
    graph_empty_effects ▸ graphCertificate.selected.proof
  let proof : Logic.ProofDAG (ModelProgram.registry graphCertificate.context) (.atom (.modelMean modelGoal)) [] :=
    Eq.mp (congrArg (fun claim => Logic.ProofDAG (ModelProgram.registry graphCertificate.context) claim [])
      graphCertificate.conclusion) selected
  proof.closed world

theorem graph_codec_roundtrip : decodeProgram 256 (programValue graphExample)=some graphExample := by decide +kernel
theorem graph_request_roundtrip : decodeRequest 256 (requestValue graphRequest)=some graphRequest := by decide +kernel

theorem swapped_outputs_rejected :
    (certifyProgram {graphExample with nodes:=graphExample.nodes.map (fun node =>
      if node.reference=meanRef then {node with rule:=.mean modelWitness oneRef zeroRef} else node)} graphRequest none).isNone=true := by decide +kernel
theorem false_mean_witness_rejected :
    (certifyProgram {graphExample with nodes:=graphExample.nodes.map (fun node =>
      if node.reference=meanRef then {node with rule:=.mean {modelWitness with degree:=0} zeroRef oneRef} else node)} graphRequest none).isNone=true := by decide +kernel
theorem outside_request_rejected :
    (certifyProgram graphExample {graphRequest with claim:=.atom (.modelOutput modelGoal.pair.zero)} none).isNone=true := by decide +kernel
theorem missing_model_goal_rejected :
    (certifyProgram {graphExample with nodes:=graphExample.nodes.map (fun node =>
      if node.reference=meanRef then {node with claim:=.atom (.modelMean {modelGoal with radius:=modelWitness.samplingRadius})} else node)}
      {graphRequest with claim:=.atom (.modelMean {modelGoal with radius:=modelWitness.samplingRadius})} none).isNone=true := by decide +kernel

#print axioms graphCertificate
#print axioms actual_graph_model_mean
#print axioms graph_codec_roundtrip
#print axioms graph_request_roundtrip
#print axioms graph_empty_effects
#print axioms swapped_outputs_rejected
#print axioms false_mean_witness_rejected
#print axioms outside_request_rejected
#print axioms missing_model_goal_rejected
end SciCert.Scientific.ModelGraph
