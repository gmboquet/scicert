import CommonRegistry

namespace SciCert.Scientific.Shared
open SciCert.Wire SciCert.Scientific.Objects

def ref03Value {kind} (reference : Ref03 kind) : Json := Graph.refValue reference.raw
def extractRef03 (kind : String) : Json → Option (Ref03 kind)
  | .object [("digest",.string digest),("kind",.string actual),("schema_version",.string version)] =>
      if hd : Graph.digestSyntax digest=true then
        if hk : actual=kind then
          if hv : version="0.3" then some ⟨⟨digest,actual,version⟩,hd,hk,hv⟩ else none
        else none
      else none
  | _ => none
def decodeRef03 (kind : String) := Graph.checkedDecode (extractRef03 kind) ref03Value (fun _ => True)
theorem decodeRef03_source {kind input reference} (accepted : decodeRef03 kind input=some reference) : input=ref03Value reference :=
  (Graph.checkedDecode_sound accepted).1
theorem decodeRef03_complete {kind} (reference : Ref03 kind) : decodeRef03 kind (ref03Value reference)=some reference := by
  apply Graph.checkedDecode_complete _ rfl trivial
  rcases reference with ⟨⟨digest,actual,version⟩,hd,hk,hv⟩
  simp only [ref03Value,Graph.refValue,extractRef03,dif_pos hd,dif_pos hk,dif_pos hv]

def formulaValue : Formula → Json
  | .atom (.output goal) => .object [("goal",goal.value),("profile",.string "interval-output/v1"),("tag",.string "atom")]
  | .atom (.legacyStatement reference) => .object [("reference",refJson reference),("tag",.string "legacy-statement")]
  | .atom (.legacyAssumption reference) => .object [("reference",refJson reference),("tag",.string "legacy-assumption")]
  | .truth => .object [("tag",.string "true")]
  | .falsity => .object [("tag",.string "false")]
  | .conjunction p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "and")]
  | .implication p q => .object [("left",formulaValue p),("right",formulaValue q),("tag",.string "implies")]

def extractFormula : Nat → Json → Option Formula
  | 0,_ => none
  | fuel+1,input => match input with
    | .object [("goal",goal),("profile",.string "interval-output/v1"),("tag",.string "atom")] =>
        (fun g => .atom (.output g)) <$> decodeOutputGoal goal
    | .object [("reference",reference),("tag",.string "legacy-statement")] =>
        (fun r => .atom (.legacyStatement r)) <$> decodeTypedRef "statement" reference
    | .object [("reference",reference),("tag",.string "legacy-assumption")] =>
        (fun r => .atom (.legacyAssumption r)) <$> decodeTypedRef "assumption" reference
    | .object [("tag",.string "true")] => some .truth
    | .object [("tag",.string "false")] => some .falsity
    | .object [("left",p),("right",q),("tag",.string "and")] => do
        some (.conjunction (← extractFormula fuel p) (← extractFormula fuel q))
    | .object [("left",p),("right",q),("tag",.string "implies")] => do
        some (.implication (← extractFormula fuel p) (← extractFormula fuel q))
    | _ => none

def decodeFormula (fuel : Nat) := Graph.checkedDecode (extractFormula fuel) formulaValue (fun _ => True)
theorem decodeFormula_source {fuel input formula} (accepted : decodeFormula fuel input=some formula) : input=formulaValue formula :=
  (Graph.checkedDecode_sound accepted).1

def formulaHeight : Formula → Nat
  | .atom _ | .truth | .falsity => 1
  | .conjunction p q | .implication p q => max (formulaHeight p) (formulaHeight q)+1

theorem extractFormula_complete (claim : Formula) (fuel : Nat) (enough : formulaHeight claim≤fuel) :
    extractFormula fuel (formulaValue claim)=some claim := by
  induction claim generalizing fuel with
  | atom a =>
      cases fuel with
      | zero => simp [formulaHeight] at enough
      | succ fuel => cases a <;> simp [extractFormula,formulaValue,decodeOutputGoal_complete,decodeTypedRef_complete]
  | truth => cases fuel <;> simp_all [formulaHeight,extractFormula,formulaValue]
  | falsity => cases fuel <;> simp_all [formulaHeight,extractFormula,formulaValue]
  | conjunction p q left right =>
      cases fuel with
      | zero => simp [formulaHeight] at enough
      | succ fuel =>
        have a : formulaHeight p≤fuel := by simp only [formulaHeight] at enough;omega
        have b : formulaHeight q≤fuel := by simp only [formulaHeight] at enough;omega
        simp [extractFormula,formulaValue,left fuel a,right fuel b]
  | implication p q left right =>
      cases fuel with
      | zero => simp [formulaHeight] at enough
      | succ fuel =>
        have a : formulaHeight p≤fuel := by simp only [formulaHeight] at enough;omega
        have b : formulaHeight q≤fuel := by simp only [formulaHeight] at enough;omega
        simp [extractFormula,formulaValue,left fuel a,right fuel b]

theorem decodeFormula_complete (claim : Formula) (fuel : Nat) (enough : formulaHeight claim≤fuel) :
    decodeFormula fuel (formulaValue claim)=some claim :=
  Graph.checkedDecode_complete (extractFormula_complete claim fuel enough) rfl trivial

#print axioms decodeRef03_source
#print axioms decodeRef03_complete
#print axioms decodeFormula_source
#print axioms extractFormula_complete
#print axioms decodeFormula_complete
end SciCert.Scientific.Shared
