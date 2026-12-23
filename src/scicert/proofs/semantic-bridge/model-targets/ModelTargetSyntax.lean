import ModelMean
import BernoulliMeanSyntax

namespace SciCert.Scientific.ModelTargets
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Shared

def modelDescriptorValue (m : OutputModel) : Json := .object [
  ("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",literalListValue m.coefficient),
  ("load",literalListValue m.load),("mesh",literalListValue m.mesh),
  ("profile",.string "poisson-interval-normalized-energy/0.1"),("weights",literalListValue m.weights)]
def extractModelDescriptor : Json → Option OutputModel
  | .object [("boundary",.string "homogeneous-dirichlet/v1"),("coefficient",coefficient),
      ("load",load),("mesh",mesh),("profile",.string "poisson-interval-normalized-energy/0.1"),("weights",weights)] => do
      some ⟨← decodeLiteralList coefficient,← decodeLiteralList load,← decodeLiteralList mesh,← decodeLiteralList weights⟩
  | _ => none
def decodeModelDescriptor := Graph.checkedDecode extractModelDescriptor modelDescriptorValue (fun _ => True)
theorem decodeModelDescriptor_source {input model} (accepted : decodeModelDescriptor input=some model) :
    input=modelDescriptorValue model := (Graph.checkedDecode_sound accepted).1
theorem decodeModelDescriptor_complete (model : OutputModel) :
    decodeModelDescriptor (modelDescriptorValue model)=some model := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [extractModelDescriptor,modelDescriptorValue,literalList_complete]

def modelPairValue (p : ModelPair) : Json := .object [("one",p.one.value),("zero",p.zero.value)]
def extractModelPair : Json → Option ModelPair
  | .object [("one",one),("zero",zero)] => do some ⟨← decodeOutputGoal zero,← decodeOutputGoal one⟩
  | _ => none
def decodeModelPair := Graph.checkedDecode extractModelPair modelPairValue (fun _ => True)
theorem decodeModelPair_source {input pair} (accepted : decodeModelPair input=some pair) : input=modelPairValue pair :=
  (Graph.checkedDecode_sound accepted).1
theorem decodeModelPair_complete (pair : ModelPair) : decodeModelPair (modelPairValue pair)=some pair := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp [extractModelPair,modelPairValue,decodeOutputGoal_complete]

def modelMeanValue (g : ModelMeanGoal) : Json := .object [
  ("count",.integer (.ofNat g.count)),("law",.string "bernoulli-product/v1"),("pair",modelPairValue g.pair),
  ("parameter_scope",.string "unit-interval-real/v1"),("procedure",.string "reported-output-mean/v1"),
  ("radius",literalValue g.radius),("risk",literalValue g.risk),
  ("target",.string "well-defined-model-output-expectation/v1")]
def extractModelMean : Json → Option ModelMeanGoal
  | .object [("count",.integer (.ofNat count)),("law",.string "bernoulli-product/v1"),("pair",pair),
      ("parameter_scope",.string "unit-interval-real/v1"),("procedure",.string "reported-output-mean/v1"),
      ("radius",radius),("risk",risk),("target",.string "well-defined-model-output-expectation/v1")] => do
      some ⟨← decodeModelPair pair,count,← decodeLiteral radius,← decodeLiteral risk⟩
  | _ => none
def decodeModelMean := Graph.checkedDecode extractModelMean modelMeanValue (fun _ => True)
theorem decodeModelMean_source {input goal} (accepted : decodeModelMean input=some goal) : input=modelMeanValue goal :=
  (Graph.checkedDecode_sound accepted).1
theorem decodeModelMean_complete (goal : ModelMeanGoal) : decodeModelMean (modelMeanValue goal)=some goal := by
  apply Graph.checkedDecode_complete _ rfl trivial
  simp only [modelMeanValue,extractModelMean,decodeModelPair_complete,decodeLiteral_complete]
  rfl

#print axioms decodeModelDescriptor_source
#print axioms decodeModelDescriptor_complete
#print axioms decodeModelPair_source
#print axioms decodeModelPair_complete
#print axioms decodeModelMean_source
#print axioms decodeModelMean_complete
end SciCert.Scientific.ModelTargets
