import GeneratedView
import PresentationTests
namespace SciCert.Wire.Graph
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

/- Synthetic representation graphs; no actual object hashes or scientific
   acceptance are asserted by these fixtures. -/
theorem generated_leaf_and_parent_accept :
    checkRoot testPacket testSelector (generateRootWitnessFast testPacket.objects testSelector.expected)=
      some (generatedOrder testPacket.objects testSelector.expected) :=
  checkRoot_generated_fast (checked_root_admissible selected_root_graph_accepts)

theorem generated_fork_accepts :
    checkRoot forkPacket forkSelector (generateRootWitnessFast forkPacket.objects forkSelector.expected)=
      some (generatedOrder forkPacket.objects forkSelector.expected) :=
  checkRoot_generated_fast (checked_root_admissible fork_first_topological_witness_accepts)

theorem root_dag_semantics_has_no_witness_field : RootDag forkPacket forkSelector :=
  (checked_root_admissible fork_first_topological_witness_accepts).toRootDag

theorem cardinality_bound_accepts_all_fork_paths :
    checkRoot forkPacket forkSelector (generateRootWitnessFast forkPacket.objects forkSelector.expected) forkPacket.objects.length=
      some (generatedOrder forkPacket.objects forkSelector.expected) :=
  every_finite_root_dag_has_fast_witness root_dag_semantics_has_no_witness_field

theorem generated_depth_does_not_silently_raise_one :
    checkRoot forkPacket forkSelector (generateRootWitnessFast forkPacket.objects forkSelector.expected) 1=none := by rfl

theorem cached_generator_really_computes_same_witness :
    generateRootWitnessFast forkPacket.objects forkSelector.expected=generateRootWitness forkPacket.objects forkSelector.expected := by
  exact generateRootWitnessFast_eq _ _

theorem generator_repairs_missing_manual_order :
    checkRoot forkPacket forkSelector {forkWitnessA with order:=[]}=none ∧
    (checkRoot forkPacket forkSelector (generateRootWitnessFast forkPacket.objects forkSelector.expected)).isSome=true := by
  constructor
  · rfl
  · rw [generated_fork_accepts]; rfl

theorem bounded_search_terminates_on_a_cycle :
    (discoverReferencePath [testRoot,testCycleLeaf] (entryRef testRoot) (entryRef testOther))=none := by rfl

theorem generated_cyclic_graph_is_not_admitted :
    checkRoot {testPacket with objects:=[testRoot,testCycleLeaf,testOther]} testSelector
      (generateRootWitnessFast [testRoot,testCycleLeaf,testOther] testSelector.expected)=none := by rfl

theorem missing_child_cannot_disappear_from_generated_witness :
    checkRoot {testPacket with objects:=[testRoot,testOther]} testSelector
      (generateRootWitnessFast [testRoot,testOther] testSelector.expected)=none := by rfl


theorem unique_edges_keep_distinct_reference_metadata :
    uniqueAdjacency (fun _ : Ref => some [entryRef testLeaf,⟨testLeaf.digest,"matrix","0.2"⟩]) (entryRef testRoot)=
      some [entryRef testLeaf,⟨testLeaf.digest,"matrix","0.2"⟩] := by rfl

theorem unique_edges_remove_only_repeated_complete_refs :
    uniqueAdjacency (fun _ : Ref => some [entryRef testLeaf,entryRef testLeaf,entryRef testRoot,entryRef testLeaf]) (entryRef testRoot)=
      some [entryRef testLeaf,entryRef testRoot] := by rfl

#print axioms unique_edges_keep_distinct_reference_metadata
#print axioms unique_edges_remove_only_repeated_complete_refs

#print axioms generated_leaf_and_parent_accept
#print axioms generated_fork_accepts
#print axioms root_dag_semantics_has_no_witness_field
#print axioms cardinality_bound_accepts_all_fork_paths
#print axioms generated_depth_does_not_silently_raise_one
#print axioms cached_generator_really_computes_same_witness
#print axioms generator_repairs_missing_manual_order
#print axioms bounded_search_terminates_on_a_cycle
#print axioms generated_cyclic_graph_is_not_admitted
#print axioms missing_child_cannot_disappear_from_generated_witness
end SciCert.Wire.Graph
