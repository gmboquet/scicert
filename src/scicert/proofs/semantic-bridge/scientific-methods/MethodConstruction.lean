import EnclosureMeanRules
import PhysicalDecisionRules
import CanonicalCoverageEvent
import EventImplicationRule
import EventUnionRule

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots

/- An owned registry dispatcher. There is no producer-supplied function pointer,
   module name or plugin implementation in the certificate format. -/
def certifyMethod {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) : Option (PLift (RuleLemma unique approval view)) :=
  match view.witness with
  | .residual candidate model residual rhs stability => certifyResidual fuel unique view model candidate rhs residual stability
  | .coordinate candidate coordinate error model source => certifyCoordinate fuel unique view model candidate coordinate error source
  | .enclosure candidate error model source => certifyEnclosure fuel unique view model candidate error source
  | .mean experiment enclosure procedure tail => certifyMean fuel unique view experiment procedure enclosure tail
  | .physical coverage discrepancy bound procedure => certifyPhysical fuel unique view procedure coverage discrepancy bound
  | .falseAcceptance coverage threshold => certifyDecision unique view coverage threshold
  | .coverageEvent coverage event => certifyCoverageEvent fuel unique view coverage event
  | .eventImplication destination implication source => certifyEventImplication fuel unique view destination implication source
  | .eventUnion atoms => certifyEventUnion fuel unique view atoms
  | _ => certifyPrimitive fuel unique view

def buildMethodInference {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) := do
  if notCut : isCut view.witness = false then
    let proof ← certifyMethod fuel unique view
    let validated ← buildPremises build view.header.payload.value.premises
    let active ← buildPremises build view.active
    some ⟨_,.inference view validated.2 active.2 notCut proof.down⟩
  else none

def buildMethodProof {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval) :
    Nat → (reference : TypedRef "certificate") →
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions)
  | 0,_ => none
  | fuel+1,reference => do
    let view ← readCertificate (fuel+1) entries approval reference
    match witness : view.witness with
    | .cut assumption replacement source => buildCut (fuel+1) (buildMethodProof unique approval fuel) view assumption replacement source witness
    | _ => buildMethodInference (fuel+1) (buildMethodProof unique approval fuel) view

def certifyMethodRoot (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) := do
  let selected ← readSelectedCertificate bytes limits selector inventory depth fuel
  let proof ← buildMethodProof selected.source.unique approval fuel selected.reference
  let validated ← buildPremises (buildMethodProof selected.source.unique approval fuel) (rootCertificateRefs selected.source.view.order)
  some ⟨selected,proof.1,proof.2,validated.1,validated.2⟩

theorem certifyMethodRoot_sound {bytes limits selector inventory depth fuel approval root}
    (_ : certifyMethodRoot bytes limits selector inventory depth fuel approval = some root) (world : World)
    (holds : AssumptionsHold root.selected.source.unique root.assumptions world) :
    statementMeaning root.selected.source.unique root.selected.conclusion world := scientificRoot_conclusion root world holds

#print axioms certifyMethod
#print axioms buildMethodInference
#print axioms buildMethodProof
#print axioms certifyMethodRoot_sound
end SciCert.Scientific.Methods
