import ObjectExperiments

namespace SciCert.Scientific.Objects
open SciCert.Wire

/- Standalone scientific-object query. This does not claim the queried object is
   a declared certificate root, prove root closure/inventory, or qualify a bundle.
   The separate graph/root checker retains those exact acceptance obligations. -/
structure PacketObject (bytes : List UInt8) (limits : Limits) (kind : String)
    (View : (entries : List Graph.Entry) → TypedRef kind → Type) (reference : TypedRef kind) where
  packet : Graph.Packet
  original : Graph.decodePacketBytes bytes limits = .ok packet
  unique : Graph.UniqueEntries packet.objects
  view : View packet.objects reference

def resolvePacketObject {kind View} (resolver : ∀ entries reference, Option (View entries reference))
    (bytes : List UInt8) (limits : Limits) (reference : TypedRef kind) : Option (PacketObject bytes limits kind View reference) :=
  match h : Graph.decodePacketBytes bytes limits with
  | .error _ => none
  | .ok packet => if unique : Graph.UniqueEntries packet.objects then do
    let view ← resolver packet.objects reference
    some ⟨packet,h,unique,view⟩
    else none

theorem packetObject_actual_bytes {bytes limits kind View reference}
    (result : PacketObject bytes limits kind View reference) :
    Graph.decodePacketBytes bytes limits = .ok result.packet ∧ Graph.UniqueEntries result.packet.objects :=
  ⟨result.original,result.unique⟩

theorem packet_model_rhs_exact_extent {bytes limits reference}
    (result : PacketObject bytes limits "model" ModelView reference) :
    result.view.rhs.object.payload.value.values.length = result.view.matrix.space.payload.value.dimension.val :=
  model_rhs_extent result.unique result.view

theorem procedure_candidate_extent {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) :
    p.candidate.object.payload.value.values.length = p.experiment.model.matrix.space.payload.value.dimension.val := by
  have spaceEqual := boundObject_value_unique unique p.candidate.space p.experiment.model.matrix.space
    (congrArg TypedRef.raw p.sameSpace)
  rw [← spaceEqual]
  exact p.candidate.extent

#print axioms packetObject_actual_bytes
#print axioms packet_model_rhs_exact_extent
#print axioms procedure_candidate_extent
end SciCert.Scientific.Objects
