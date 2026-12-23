import SciCert.FEM.SourceWitness
import SciCert.Wire.Fields

/-! Independent strict decoding of original FEM packet/request bytes. The
mathematical claim is fixed by the separately decoded model and candidate;
finite witness checks prove that actual claim rather than a host JSON echo. -/
namespace SciCert.FEM.Source.Wire
open SciCert.Wire SciCert.Wire.Fields

def decodeModel (bits d : Nat) (value : Value) : Option Model := do
  if d≠1 ∧ d≠2 then none else do
    let fields ← object? ["dimension","coordinate_system","points","cells","loads","diffusion"] value
    let dimension ← natural? 3 (← field? fields "dimension")
    if dimension≠d+1 then none else do
      literal? "normalized-cartesian/v1" (← field? fields "coordinate_system")
      let points ← array? (array? (rational? bits)) (← field? fields "points")
      let cells ← array? (array? (natural? 100000)) (← field? fields "cells")
      let loads ← array? (rational? bits) (← field? fields "loads")
      let diffusion ← rational? bits (← field? fields "diffusion")
      some ⟨points,cells,loads,diffusion⟩

def decodeCandidate (bits : Nat) (value : Value) : Option Candidate := do
  let fields ← object? ["nodal_values"] value
  some ⟨← array? (rational? bits) (← field? fields "nodal_values")⟩

def decodePlane (bits : Nat) (value : Value) : Option Plane := do
  let fields ← object? ["normal","level"] value
  some ⟨← array? (rational? bits) (← field? fields "normal"),← rational? bits (← field? fields "level")⟩

def decodeGeometry (bits : Nat) (value : Value) : Option Geometry := do
  let fields ← object? ["separations","mates","permutations","boundary_separations","slab"] value
  let separations ← array? (array? (decodePlane bits)) (← field? fields "separations")
  let mates ← array? (natural? 1000000) (← field? fields "mates")
  let permutations ← array? (array? (natural? 3)) (← field? fields "permutations")
  let boundary ← array? (array? (decodePlane bits)) (← field? fields "boundary_separations")
  let slab ← object? ["lower","upper"] (← field? fields "slab")
  let lower ← rational? bits (← field? slab "lower")
  let upper ← rational? bits (← field? slab "upper")
  some ⟨separations,mates,permutations,boundary,lower,upper⟩

def decodeWitness (bits : Nat) (value : Value) : Option Witness := do
  let fields ← object? ["geometry","gradients","conormals","flux_constants","flux_drifts","energy_radius"] value
  let geometry ← decodeGeometry bits (← field? fields "geometry")
  let gradients ← array? (array? (rational? bits)) (← field? fields "gradients")
  let conormals ← array? (array? (rational? bits)) (← field? fields "conormals")
  let constants ← array? (array? (rational? bits)) (← field? fields "flux_constants")
  let drifts ← array? (rational? bits) (← field? fields "flux_drifts")
  let radius ← rational? bits (← field? fields "energy_radius")
  some ⟨geometry,gradients,conormals,constants,drifts,radius⟩

structure Packet where
  model : Model
  candidate : Candidate
  witness : Witness
  deriving DecidableEq

def decodePacket (bits d : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format","model","candidate","witness"] value
  literal? "scicert-fem-energy-certificate/0.1" (← field? fields "format")
  some ⟨← decodeModel bits d (← field? fields "model"),
    ← decodeCandidate bits (← field? fields "candidate"),← decodeWitness bits (← field? fields "witness")⟩

def decodeClaim (bits d : Nat) (value : Value) : Option Claim := do
  let fields ← object? ["format","model","candidate","energy_radius"] value
  literal? "scicert-fem-energy-claim/0.1" (← field? fields "format")
  some ⟨← decodeModel bits d (← field? fields "model"),
    ← decodeCandidate bits (← field? fields "candidate"),← rational? bits (← field? fields "energy_radius")⟩

def Meaning (packet request : List UInt8) (limits : Limits) (bits d : Nat) (requested : Claim) : Prop :=
  ∃ source goal data,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket bits d source=some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim bits d goal=some requested ∧ data.model=requested.model ∧ data.candidate=requested.candidate ∧
    data.witness.Valid data.model data.candidate d ∧ data.witness.radius≤requested.radius

structure OriginalCertificate (packet request : List UInt8) (limits : Limits) (bits d : Nat)
    (requested : Claim) where
  data : Packet
  packet_decoded : decodeBytes (decodePacket bits d) packet limits=some data
  request_decoded : decodeBytes (decodeClaim bits d) request limits=some requested
  exact_model : data.model=requested.model
  exact_candidate : data.candidate=requested.candidate
  numeric_valid : data.witness.Valid data.model data.candidate d
  radius_widening : data.witness.radius≤requested.radius

theorem OriginalCertificate.source_meaning {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested := by
  obtain ⟨source,grammar,resources,decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal,goalGrammar,goalResources,goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source,goal,certificate.data,grammar,resources,decoded,goalGrammar,goalResources,goalDecoded,
    certificate.exact_model,certificate.exact_candidate,certificate.numeric_valid,certificate.radius_widening⟩

theorem meaning_sound {packet request limits bits d requested}
    (meaning : Meaning packet request limits bits d requested) : requested.Holds d := by
  obtain ⟨_,_,data,_,_,_,_,_,_,model,candidate,valid,widening⟩ := meaning
  simpa only [model,candidate] using Witness.sound valid widening

theorem OriginalCertificate.sound {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested ∧ requested.Holds d :=
  ⟨certificate.source_meaning,meaning_sound certificate.source_meaning⟩

#print axioms SciCert.FEM.Source.Wire.OriginalCertificate.source_meaning
#print axioms SciCert.FEM.Source.Wire.meaning_sound
#print axioms SciCert.FEM.Source.Wire.OriginalCertificate.sound
end SciCert.FEM.Source.Wire
