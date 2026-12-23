import RootComposition
import PrimitiveRules

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

/- The callback is compiled verifier recursion, never producer code. -/
def buildPremises {entries unique approval}
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions)) :
    (refs : List (TypedRef "certificate")) →
    Option ((assumptions : List (TypedRef "assumption")) × PremiseDAG entries unique approval refs assumptions)
  | [] => some ⟨[],.nil⟩
  | reference::rest => do
    let first ← build reference
    let tail ← buildPremises build rest
    some ⟨_,.cons first.2 tail.2⟩

def buildCut {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) (assumptionRef : TypedRef "assumption")
    (replacementRef sourceRef : TypedRef "certificate") (witness : view.witness = .cut assumptionRef replacementRef sourceRef) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) := do
  let hypothesis ← readAssumption fuel entries assumptionRef
  if _authority : assumptionAdmissible hypothesis = true then
    let sourceView ← readCertificate fuel entries approval sourceRef
    let replacementView ← readCertificate fuel entries approval replacementRef
    if sourceOutput : view.header.payload.value.conclusion = sourceView.header.payload.value.conclusion then
      if replacementOutput : replacementView.header.payload.value.conclusion = hypothesis.object.payload.value.statement then
        let source ← build sourceRef
        let replacement ← build replacementRef
        some ⟨_,.cut view assumptionRef hypothesis sourceView replacementView witness sourceOutput replacementOutput source.2 replacement.2⟩
      else none
    else none
  else none

def buildInference {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) := do
  if notCut : isCut view.witness = false then
    let proof ← certifyPrimitive fuel unique view
    let validated ← buildPremises build view.header.payload.value.premises
    let active ← buildPremises build view.active
    some ⟨_,.inference view validated.2 active.2 notCut proof.down⟩
  else none

def buildProof {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval) :
    Nat → (reference : TypedRef "certificate") →
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions)
  | 0,_ => none
  | fuel+1,reference => do
    let view ← readCertificate (fuel+1) entries approval reference
    match witness : view.witness with
    | .cut assumption replacement source => buildCut (fuel+1) (buildProof unique approval fuel) view assumption replacement source witness
    | _ => buildInference (fuel+1) (buildProof unique approval fuel) view

def certifyRoot (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) := do
  let selected ← readSelectedCertificate bytes limits selector inventory depth fuel
  let proof ← buildProof selected.source.unique approval fuel selected.reference
  let validated ← buildPremises (buildProof selected.source.unique approval fuel) (rootCertificateRefs selected.source.view.order)
  some ⟨selected,proof.1,proof.2,validated.1,validated.2⟩

theorem certifyRoot_sound {bytes limits selector inventory depth fuel approval root}
    (_ : certifyRoot bytes limits selector inventory depth fuel approval = some root) (world : World)
    (holds : AssumptionsHold root.selected.source.unique root.assumptions world) :
    statementMeaning root.selected.source.unique root.selected.conclusion world := scientificRoot_conclusion root world holds

#print axioms buildPremises
#print axioms buildCut
#print axioms buildInference
#print axioms buildProof
#print axioms certifyRoot_sound
end SciCert.Scientific.Roots
