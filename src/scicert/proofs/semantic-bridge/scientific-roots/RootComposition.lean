import SelectedRoot
import CertificateCalculus

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

def rootCertificateRefs (order : List Graph.Ref) : List (TypedRef "certificate") :=
  order.filterMap (fun r => decodeTypedRef "certificate" (Graph.refValue r))

theorem rootCertificateRefs_complete (order : List Graph.Ref) (reference : TypedRef "certificate")
    (member : reference.raw ∈ order) : reference ∈ rootCertificateRefs order := by
  exact List.mem_filterMap.mpr ⟨reference.raw,member,decodeTypedRef_complete reference⟩

/- This is the proof-bearing root boundary. Merely parsing a selected source,
   certificate header or witness cannot construct this type. A registered-rule
   builder must supply a finite ProofDAG with discharged RuleLemmas. The current
   wire decoder remains readSelectedCertificate: a syntax/type result only. -/
structure ScientificRoot (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth : Nat) (approval : EnvironmentApproval) where
  selected : SelectedCertificateSyntax bytes limits selector inventory depth
  assumptions : List (TypedRef "assumption")
  proof : ProofDAG selected.source.view.packet.objects selected.source.unique approval selected.reference assumptions
  validationAssumptions : List (TypedRef "assumption")
  validatedClosure : PremiseDAG selected.source.view.packet.objects selected.source.unique approval
    (rootCertificateRefs selected.source.view.order) validationAssumptions

theorem scientificRoot_conclusion {bytes limits selector inventory depth approval}
    (root : ScientificRoot bytes limits selector inventory depth approval) (world : World)
    (holds : AssumptionsHold root.selected.source.unique root.assumptions world) :
    statementMeaning root.selected.source.unique root.selected.conclusion world := by
  obtain ⟨view,proof⟩ := root.proof.sound world holds
  have headers := boundObject_unique root.selected.source.unique view.header root.selected.header
  have references := congrArg (fun h => h.payload.value.conclusion) headers
  exact (statementMeaning_refs_equal root.selected.source.unique world view.conclusion root.selected.conclusion references).mp proof

theorem scientificRoot_original_bytes {bytes limits selector inventory depth approval}
    (root : ScientificRoot bytes limits selector inventory depth approval) :
    Graph.decodePacketBytes bytes limits = .ok root.selected.source.view.packet ∧
    root.selected.source.view.packet.roots[selector.index]? = some root.selected.reference.raw ∧
    root.selected.reference.raw = selector.expected ∧
    Graph.AdmissibleRoot root.selected.source.view.packet selector depth := by
  have facts := selectedCertificate_original_root root.selected
  exact ⟨facts.1,facts.2.1,root.selected.requested,facts.2.2.1⟩

theorem scientificRoot_without_assumptions {bytes limits selector inventory depth approval}
    (root : ScientificRoot bytes limits selector inventory depth approval) (empty : root.assumptions = [])
    (world : World) : statementMeaning root.selected.source.unique root.selected.conclusion world := by
  apply scientificRoot_conclusion root world
  intro reference member
  rw [empty] at member
  cases member

#print axioms scientificRoot_conclusion
#print axioms scientificRoot_original_bytes
#print axioms scientificRoot_without_assumptions
#print axioms rootCertificateRefs_complete
end SciCert.Scientific.Roots
