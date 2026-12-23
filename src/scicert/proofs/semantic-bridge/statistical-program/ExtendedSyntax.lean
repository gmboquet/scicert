import ExtendedRegistry

namespace SciCert.Scientific.StatisticalProgram
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.FiniteStatistics

def refValue {kind} (r : Ref04 kind) : Json := Graph.refValue r.raw
def extractRef (kind : String) : Json → Option (Ref04 kind)
  | .object [("digest",.string digest),("kind",.string actual),("schema_version",.string version)] =>
      if hd : Graph.digestSyntax digest=true then
        if hk : actual=kind then
          if hv : version="0.4" then some ⟨⟨digest,actual,version⟩,hd,hk,hv⟩ else none
        else none
      else none
  | _ => none
def decodeRef (kind : String) := Graph.checkedDecode (extractRef kind) refValue (fun _ => True)
theorem decodeRef_source {kind input reference} (accepted : decodeRef kind input=some reference) : input=refValue reference :=
  (Graph.checkedDecode_sound accepted).1

def formulaValue : Formula → Json
  | .atom (.base a) => Shared.formulaValue (.atom a)
  | .atom (.coverage p) => .object [("goal",coverageValue p),("profile",.string "finite-coverage/v1"),("tag",.string "atom")]
  | .atom (.family p) => .object [("goal",familyValue p),("profile",.string "interval-output-family/v1"),("tag",.string "atom")]
  | .truth => .object [("tag",.string "true")]
  | .falsity => .object [("tag",.string "false")]
  | .conjunction p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "and")]
  | .implication p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "implies")]

def extractFormula : Nat → Json → Option Formula
  | 0,_ => none
  | fuel+1,input => match input with
    | .object [("goal",g),("profile",.string "finite-coverage/v1"),("tag",.string "atom")] =>
        (fun p => .atom (.coverage p)) <$> decodeCoverage g
    | .object [("goal",g),("profile",.string "interval-output-family/v1"),("tag",.string "atom")] =>
        (fun p => .atom (.family p)) <$> decodeFamily g
    | .object [("tag",.string "true")] => some .truth
    | .object [("tag",.string "false")] => some .falsity
    | .object [("left",p),("right",q),("tag",.string "and")] => do some (.conjunction (← extractFormula fuel p) (← extractFormula fuel q))
    | .object [("left",p),("right",q),("tag",.string "implies")] => do some (.implication (← extractFormula fuel p) (← extractFormula fuel q))
    | input => do
        let .atom a ← Shared.decodeFormula 1 input | none
        some (.atom (.base a))

def decodeFormula (fuel : Nat) := Graph.checkedDecode (extractFormula fuel) formulaValue (fun _ => True)
theorem decodeFormula_source {fuel input formula} (accepted : decodeFormula fuel input=some formula) : input=formulaValue formula :=
  (Graph.checkedDecode_sound accepted).1

theorem lift_source (p : Shared.Formula) : formulaValue (lift p)=Shared.formulaValue p := by
  induction p with
  | atom a => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => simp only [lift,formulaValue,Shared.formulaValue,a,b]
  | implication p q a b => simp only [lift,formulaValue,Shared.formulaValue,a,b]

#print axioms decodeRef_source
#print axioms decodeFormula_source
#print axioms lift_source
end SciCert.Scientific.StatisticalProgram
