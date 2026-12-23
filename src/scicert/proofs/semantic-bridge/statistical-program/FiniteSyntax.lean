import StatisticalTransport
import CommonProgram

namespace SciCert.Scientific.FiniteStatistics
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.IntervalFEM SciCert.Scientific.Shared

def lawValue (p : LawData) : Json := .object [("outcomes",.integer p.outcomes),("probabilities",matrixValue p.probabilities)]
def extractLaw : Json → Option LawData
  | .object [("outcomes",.integer (.ofNat outcomes)),("probabilities",probabilities)] => do
      some ⟨outcomes,← decodeMatrixValue probabilities⟩
  | _ => none
def decodeLaw := Graph.checkedDecode extractLaw lawValue (fun _ => True)
theorem decodeLaw_source {input law} (accepted : decodeLaw input=some law) : input=lawValue law :=
  (Graph.checkedDecode_sound accepted).1

def natListValue (values : List Nat) : Json := .array (values.map (fun n => .integer n))
def extractNat : Json → Option Nat | .integer (.ofNat n) => some n | _ => none
def extractNats : Json → Option (List Nat) | .array ns => ns.mapM extractNat | _ => none

def coverageValue (p : CoverageGoal) : Json := .object [("estimates",literalListValue p.estimates),("law",lawValue p.law),
  ("radii",literalListValue p.radii),("risk",literalValue p.risk),("scope",natListValue p.selected),("targets",literalListValue p.targets)]
def extractCoverage : Json → Option CoverageGoal
  | .object [("estimates",estimates),("law",law),("radii",radii),("risk",risk),("scope",scope),("targets",targets)] => do
      some ⟨← decodeLaw law,← extractNats scope,← decodeLiteralList estimates,← decodeLiteralList targets,← decodeLiteralList radii,← decodeLiteral risk⟩
  | _ => none
def decodeCoverage := Graph.checkedDecode extractCoverage coverageValue (fun _ => True)
theorem decodeCoverage_source {input goal} (accepted : decodeCoverage input=some goal) : input=coverageValue goal :=
  (Graph.checkedDecode_sound accepted).1

def familyValue (p : FamilyGoal) : Json := .object [("ideal",literalListValue p.ideal),("outputs",.array (p.outputs.map OutputGoal.value))]
def extractFamily : Json → Option FamilyGoal
  | .object [("ideal",ideal),("outputs",.array outputs)] => do some ⟨← outputs.mapM decodeOutputGoal,← decodeLiteralList ideal⟩
  | _ => none
def decodeFamily := Graph.checkedDecode extractFamily familyValue (fun _ => True)
theorem decodeFamily_source {input goal} (accepted : decodeFamily input=some goal) : input=familyValue goal :=
  (Graph.checkedDecode_sound accepted).1

#print axioms decodeLaw_source
#print axioms decodeCoverage_source
#print axioms decodeFamily_source
end SciCert.Scientific.FiniteStatistics
