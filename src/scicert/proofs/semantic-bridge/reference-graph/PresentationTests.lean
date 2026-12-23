import CanonicalPresentation
import GraphTests
namespace SciCert.Wire.Graph
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/- Representation specimens: these synthetic object IDs do not claim hashes or
   mathematical validity. A canonical presentation is not a new authority. -/
def forkRoot : Entry := {testRoot with object:=⟨"statement","0.2",.object
  [("dependencies",.array [refValue (entryRef testLeaf),refValue (entryRef testOther)])]⟩}
def forkPacket : Packet := ⟨[forkRoot,testLeaf,testOther],[entryRef forkRoot],[]⟩
def forkSelector : RootSelector := ⟨0,entryRef forkRoot⟩
def forkWitnessA : RootWitness := ⟨[entryRef testLeaf,entryRef testOther,entryRef forkRoot],
  [(entryRef forkRoot,[]),(entryRef testLeaf,[entryRef testLeaf]),(entryRef testOther,[entryRef testOther])],
  [(entryRef testLeaf,0),(entryRef testOther,0),(entryRef forkRoot,1)]⟩
def forkWitnessB : RootWitness := {forkWitnessA with order:=[entryRef testOther,entryRef testLeaf,entryRef forkRoot]}
def forkViewA : RootView := ⟨forkPacket,forkSelector,forkWitnessA.order,[testLeaf,testOther,forkRoot],hashRequests [testLeaf,testOther,forkRoot]⟩
def forkViewB : RootView := ⟨forkPacket,forkSelector,forkWitnessB.order,[testOther,testLeaf,forkRoot],hashRequests [testOther,testLeaf,forkRoot]⟩

theorem fork_first_topological_witness_accepts : checkRoot forkPacket forkSelector forkWitnessA=some forkWitnessA.order := by rfl

theorem fork_second_topological_witness_accepts : checkRoot forkPacket forkSelector forkWitnessB=some forkWitnessB.order := by rfl

theorem fork_internal_orders_differ : forkWitnessA.order ≠ forkWitnessB.order := by decide

theorem fork_canonical_presentations_equal : canonicalPresentation forkViewA=canonicalPresentation forkViewB := by rfl

theorem presentation_uses_digest_order : (canonicalPresentation forkViewA).presentationOrder=
    [entryRef testLeaf,entryRef forkRoot,entryRef testOther] := by rfl

theorem presentation_is_not_a_dependency_schedule :
    checkRoot forkPacket forkSelector {forkWitnessA with order:=(canonicalPresentation forkViewA).presentationOrder}=none := by rfl

theorem presentation_ignores_inventory_order :
    canonicalPresentation {forkViewA with packet:={forkPacket with objects:=forkPacket.objects.reverse}}=
    canonicalPresentation forkViewA := by rfl

theorem canonical_view_does_not_confirm_hashes :
    ¬ HashesConfirmed (fun _ => "not-a-sha256-result") (canonicalPresentation forkViewA).requests := by
  intro confirmed
  have wrong := confirmed (hashRequest testLeaf) (by decide +kernel)
  have different : "not-a-sha256-result" ≠ testLeaf.digest := by decide
  exact different wrong

theorem a_valid_graph_can_reject_an_invalid_witness :
    checkRoot forkPacket forkSelector {forkWitnessA with order:=[]}=none ∧
    checkRoot forkPacket forkSelector forkWitnessA=some forkWitnessA.order := by constructor <;> rfl

#print axioms fork_first_topological_witness_accepts
#print axioms fork_second_topological_witness_accepts
#print axioms fork_internal_orders_differ
#print axioms fork_canonical_presentations_equal
#print axioms presentation_uses_digest_order
#print axioms presentation_is_not_a_dependency_schedule
#print axioms presentation_ignores_inventory_order
#print axioms canonical_view_does_not_confirm_hashes
#print axioms a_valid_graph_can_reject_an_invalid_witness
end SciCert.Wire.Graph
