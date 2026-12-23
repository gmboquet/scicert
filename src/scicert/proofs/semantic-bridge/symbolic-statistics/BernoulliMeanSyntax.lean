import BernoulliMeanClaims

namespace SciCert.Scientific.SymbolicStatistics
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Shared

def pairValue (p : PairGoal) : Json := .object [
  ("ideal_one",literalValue p.idealOne),("ideal_zero",literalValue p.idealZero),
  ("one",p.one.value),("zero",p.zero.value)]
def extractPair : Json → Option PairGoal
  | .object [("ideal_one",idealOne),("ideal_zero",idealZero),("one",one),("zero",zero)] => do
      some ⟨← decodeOutputGoal zero,← decodeOutputGoal one,← decodeLiteral idealZero,← decodeLiteral idealOne⟩
  | _ => none
def decodePair := Graph.checkedDecode extractPair pairValue (fun _ => True)
theorem decodePair_source {input goal} (accepted : decodePair input=some goal) : input=pairValue goal :=
  (Graph.checkedDecode_sound accepted).1

def meanValue (g : MeanGoal) : Json := .object [
  ("count",.integer g.count),("law",.string "bernoulli-product/v1"),("pair",pairValue g.pair),
  ("parameter_scope",.string "unit-interval-real/v1"),("procedure",.string "reported-output-mean/v1"),
  ("radius",literalValue g.radius),("risk",literalValue g.risk)]
def extractMean : Json → Option MeanGoal
  | .object [("count",.integer (.ofNat count)),("law",.string "bernoulli-product/v1"),("pair",pair),
      ("parameter_scope",.string "unit-interval-real/v1"),("procedure",.string "reported-output-mean/v1"),
      ("radius",radius),("risk",risk)] => do
      some ⟨← decodePair pair,count,← decodeLiteral radius,← decodeLiteral risk⟩
  | _ => none
def decodeMean := Graph.checkedDecode extractMean meanValue (fun _ => True)
theorem decodeMean_source {input goal} (accepted : decodeMean input=some goal) : input=meanValue goal :=
  (Graph.checkedDecode_sound accepted).1

def meanWitnessValue (w : MeanWitness) : Json := .object [
  ("degree",.integer w.degree),("lower",literalValue w.lower),
  ("sampling_radius",literalValue w.samplingRadius),("upper",literalValue w.upper)]
def extractMeanWitness : Json → Option MeanWitness
  | .object [("degree",.integer (.ofNat degree)),("lower",lower),("sampling_radius",radius),("upper",upper)] => do
      some ⟨← decodeLiteral lower,← decodeLiteral upper,← decodeLiteral radius,degree⟩
  | _ => none
def decodeMeanWitness := Graph.checkedDecode extractMeanWitness meanWitnessValue (fun _ => True)
theorem decodeMeanWitness_source {input witness} (accepted : decodeMeanWitness input=some witness) : input=meanWitnessValue witness :=
  (Graph.checkedDecode_sound accepted).1

#print axioms decodePair_source
#print axioms decodeMean_source
#print axioms decodeMeanWitness_source
end SciCert.Scientific.SymbolicStatistics
