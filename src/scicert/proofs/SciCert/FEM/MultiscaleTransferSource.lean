import SciCert.FEM.MultiscaleRT0
import SciCert.FEM.AnisotropicSourceWire

/-! Strict original-byte decoding for the bounded P1/RT0 component-exchange
profile. A finite packet is accepted only when the original bytes decode to
exactly that packet and its independently computed native predicate is true. -/
namespace SciCert.FEM.MultiscaleTransfer.Source

open SciCert.Wire SciCert.Wire.Fields SciCert.FEM.AnisotropicSource
open SciCert.FEM.MultiscaleTransfer

def decodeVec (bits : Nat) (value : Value) : Option Vec2 := do
  let entries ← array? (rational? bits) value
  match entries with
  | [x,y] => some ⟨x,y⟩
  | _ => none

def decodeSegment (bits : Nat) (value : Value) : Option Segment := do
  let fields ← object? ["vertices"] value
  let vertices ← array? (decodeVec bits) (← field? fields "vertices")
  match vertices with
  | [first,second] => some ⟨first,second⟩
  | _ => none

def decodeBudget (bits : Nat) (value : Value) : Option ComponentBudget := do
  let fields ← object? ["production","consumption","storage","other_outflow"] value
  some ⟨← rational? bits (← field? fields "production"),
    ← rational? bits (← field? fields "consumption"),
    ← rational? bits (← field? fields "storage"),
    ← rational? bits (← field? fields "other_outflow")⟩

def decodeNodalValues (bits : Nat) (value : Value) : Option NodalValues := do
  let entries ← array? (rational? bits) value
  match entries with
  | [first,second,third] => some ⟨first,second,third⟩
  | _ => none

def decodeRT0Flux (bits : Nat) (value : Value) : Option ReferenceRT0Flux := do
  let fields ← object? ["constant","drift"] value
  some ⟨← decodeVec bits (← field? fields "constant"),
    ← rational? bits (← field? fields "drift")⟩

def decodeRT0Cell (bits : Nat) (value : Value) : Option RT0Cell := do
  let fields ← object? ["vertices","candidate_nodal_values","diffusion","rt0_flux",
    "load","energy_per_mass"] value
  let vertices ← array? (decodeVec bits) (← field? fields "vertices")
  match vertices with
  | [p0,p1,p2] =>
    some ⟨⟨p0,p1,p2⟩,← decodeNodalValues bits (← field? fields "candidate_nodal_values"),
      ← AnisotropicSource.Wire.decodeMaterial bits (← field? fields "diffusion"),
      ← decodeRT0Flux bits (← field? fields "rt0_flux"),
      ← rational? bits (← field? fields "load"),
      ← rational? bits (← field? fields "energy_per_mass")⟩
  | _ => none

def decodeComponent (bits : Nat) (value : Value) : Option Component := do
  let fields ← object? ["facets","rt0_cells","mass_budget","energy_budget"] value
  some ⟨← array? (decodeSegment bits) (← field? fields "facets"),
    ← array? (decodeRT0Cell bits) (← field? fields "rt0_cells"),
    ← decodeBudget bits (← field? fields "mass_budget"),
    ← decodeBudget bits (← field? fields "energy_budget")⟩

def decodeInterval (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let entries ← array? (rational? bits) value
  match entries with
  | [lower,upper] => some (lower,upper)
  | _ => none

def decodeVertices (bits : Nat) (value : Value) : Option (Vec2 × Vec2) := do
  let entries ← array? (decodeVec bits) value
  match entries with
  | [first,second] => some (first,second)
  | _ => none

def decodeFlux (bits : Nat) (value : Value) : Option Flux := do
  let fields ← object? ["left","right"] value
  some ⟨← rational? bits (← field? fields "left"),
    ← rational? bits (← field? fields "right")⟩

def decodeExchange (bits : Nat) (value : Value) : Option Exchange := do
  let fields ← object? ["left_facet","right_facet","left_interval","right_interval",
    "overlap_vertices","overlap_measure_squared","mass","energy"] value
  some ⟨← natural? 127 (← field? fields "left_facet"),
    ← natural? 127 (← field? fields "right_facet"),
    ← decodeInterval bits (← field? fields "left_interval"),
    ← decodeInterval bits (← field? fields "right_interval"),
    ← decodeVertices bits (← field? fields "overlap_vertices"),
    ← rational? bits (← field? fields "overlap_measure_squared"),
    ← decodeFlux bits (← field? fields "mass"),
    ← decodeFlux bits (← field? fields "energy")⟩

def decodeComponents (bits : Nat) (value : Value) : Option (Component × Component) := do
  let components ← array? (decodeComponent bits) value
  match components with
  | [left,right] => some (left,right)
  | _ => none

def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format","components","exchanges"] value
  literal? "scicert-multiscale-transfer/0.2" (← field? fields "format")
  let components ← decodeComponents bits (← field? fields "components")
  some ⟨components.1,components.2,← array? (decodeExchange bits) (← field? fields "exchanges")⟩

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

def Closure (bits : Nat) (packet : List UInt8) (limits : Limits) : Prop :=
  ∃ data, decodeBytes (decodePacket bits) packet limits = some data ∧ FiniteValid data

structure OriginalCertificate (bits : Nat) (packet : List UInt8) (limits : Limits) where
  data : Packet
  packet_decoded : decodeBytes (decodePacket bits) packet limits = some data
  numeric_valid : FiniteValid data

theorem OriginalCertificate.closure {bits packet limits}
    (certificate : OriginalCertificate bits packet limits) : Closure bits packet limits :=
  ⟨certificate.data,certificate.packet_decoded,certificate.numeric_valid⟩

def PDEClosure (bits : Nat) (packet : List UInt8) (limits : Limits) : Prop :=
  ∃ data, decodeBytes (decodePacket bits) packet limits = some data ∧
    FiniteValid data ∧ PacketRT0Semantics data

theorem OriginalCertificate.pde_closure {bits packet limits}
    (certificate : OriginalCertificate bits packet limits) : PDEClosure bits packet limits :=
  ⟨certificate.data,certificate.packet_decoded,certificate.numeric_valid,
    packet_rt0_semantics certificate.data⟩

def Meaning (bits : Nat) (packet : List UInt8) (limits : Limits) : Prop :=
  ∃ source data,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket bits source = some data ∧ FiniteValid data

theorem OriginalCertificate.source_meaning {bits packet limits}
    (certificate : OriginalCertificate bits packet limits) : Meaning bits packet limits := by
  obtain ⟨source,grammar,resources,decode⟩ := decodeBytes_sound certificate.packet_decoded
  exact ⟨source,certificate.data,grammar,resources,decode,certificate.numeric_valid⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.closure
#print axioms OriginalCertificate.pde_closure
#print axioms OriginalCertificate.source_meaning

end SciCert.FEM.MultiscaleTransfer.Source
