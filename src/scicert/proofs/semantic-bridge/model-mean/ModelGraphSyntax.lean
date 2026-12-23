import ModelTargetSyntax
import ModelTargetRegistry
import ExtendedSyntax

namespace SciCert.Scientific.ModelGraph
open SciCert.Wire SciCert.Scientific.Objects

structure Ref (kind : String) where
  raw : Graph.Ref
  digest : Graph.digestSyntax raw.digest=true
  expectedKind : raw.kind=kind
  version : raw.version="0.5"
  deriving DecidableEq

def refValue {kind} (reference : Ref kind) : Json := Graph.refValue reference.raw
def extractRef (kind : String) : Json → Option (Ref kind)
  | .object [("digest",.string digest),("kind",.string actual),("schema_version",.string version)] =>
      if hd : Graph.digestSyntax digest=true then
        if hk : actual=kind then
          if hv : version="0.5" then some ⟨⟨digest,actual,version⟩,hd,hk,hv⟩ else none
        else none
      else none
  | _ => none
def decodeRef (kind : String) := Graph.checkedDecode (extractRef kind) refValue (fun _ => True)
theorem decodeRef_source {kind input reference} (accepted : decodeRef kind input=some reference) : input=refValue reference :=
  (Graph.checkedDecode_sound accepted).1
theorem decodeRef_complete {kind} (reference : Ref kind) : decodeRef kind (refValue reference)=some reference := by
  apply Graph.checkedDecode_complete _ rfl trivial
  rcases reference with ⟨⟨digest,actual,version⟩,hd,hk,hv⟩
  simp only [refValue,Graph.refValue,extractRef,dif_pos hd,dif_pos hk,dif_pos hv]

def liftBase : StatisticalProgram.Formula → ModelProgram.Formula :=
  fun claim => ModelProgram.lift (SymbolicProgram.lift claim)

def formulaValue : ModelProgram.Formula → Json
  | .atom (.base (.base a)) => StatisticalProgram.formulaValue (.atom a)
  | .atom (.base (.mean goal)) => .object [("goal",SymbolicStatistics.meanValue goal),("profile",.string "symbolic-mean/v1"),("tag",.string "atom")]
  | .atom (.modelOutput goal) => .object [("goal",goal.value),("profile",.string "model-output/v1"),("tag",.string "atom")]
  | .atom (.modelMean goal) => .object [("goal",ModelTargets.modelMeanValue goal),("profile",.string "model-mean/v1"),("tag",.string "atom")]
  | .truth => .object [("tag",.string "true")]
  | .falsity => .object [("tag",.string "false")]
  | .conjunction p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "and")]
  | .implication p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "implies")]

def extractFormula : Nat → Json → Option ModelProgram.Formula
  | 0,_ => none
  | fuel+1,input => match input with
    | .object [("goal",goal),("profile",.string "model-output/v1"),("tag",.string "atom")] =>
        (fun g => .atom (.modelOutput g)) <$> Shared.decodeOutputGoal goal
    | .object [("goal",goal),("profile",.string "symbolic-mean/v1"),("tag",.string "atom")] =>
        (fun g => .atom (.base (.mean g))) <$> SymbolicStatistics.decodeMean goal
    | .object [("goal",goal),("profile",.string "model-mean/v1"),("tag",.string "atom")] =>
        (fun g => .atom (.modelMean g)) <$> ModelTargets.decodeModelMean goal
    | .object [("tag",.string "true")] => some .truth
    | .object [("tag",.string "false")] => some .falsity
    | .object [("left",p),("right",q),("tag",.string "and")] => do
        some (.conjunction (← extractFormula fuel p) (← extractFormula fuel q))
    | .object [("left",p),("right",q),("tag",.string "implies")] => do
        some (.implication (← extractFormula fuel p) (← extractFormula fuel q))
    | input => do
        let .atom a ← StatisticalProgram.decodeFormula 1 input | none
        some (.atom (.base (.base a)))

def decodeFormula (fuel : Nat) := Graph.checkedDecode (extractFormula fuel) formulaValue (fun _ => True)
theorem decodeFormula_source {fuel input formula} (accepted : decodeFormula fuel input=some formula) : input=formulaValue formula :=
  (Graph.checkedDecode_sound accepted).1

theorem liftBase_source (claim : StatisticalProgram.Formula) :
    formulaValue (liftBase claim)=StatisticalProgram.formulaValue claim := by
  induction claim with
  | atom a => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b =>
    change formulaValue (.conjunction (liftBase p) (liftBase q))=_
    simp only [formulaValue,StatisticalProgram.formulaValue,a,b]
  | implication p q a b =>
    change formulaValue (.implication (liftBase p) (liftBase q))=_
    simp only [formulaValue,StatisticalProgram.formulaValue,a,b]

#print axioms decodeRef_source
#print axioms decodeRef_complete
#print axioms decodeFormula_source
#print axioms liftBase_source
end SciCert.Scientific.ModelGraph
