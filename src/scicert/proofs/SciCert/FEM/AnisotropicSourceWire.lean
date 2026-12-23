import SciCert.FEM.AnisotropicSource

/-! Strict original-byte schema and separate request correspondence for the
bounded multi-cell 2D constant-SPD/affine-positive-scalar RT0 finite replay.
Unsupported shapes and excessive finite resources fail decoding; there is no
host-normalised substitute for packet or request bytes. -/
namespace SciCert.FEM.AnisotropicSource.Wire
open SciCert.Wire SciCert.Wire.Fields SciCert.FEM.AnisotropicSource

def null? : Value → Option Unit
  | .null => some ()
  | _ => none

def decodeVec (bits : Nat) (value : Value) : Option Vec2 := do
  let entries ← array? (rational? bits) value
  match entries with
  | [x,y] => some ⟨x,y⟩
  | _ => none

def decodeMaterial (bits : Nat) (value : Value) : Option Mat2 := do
  let fields ← object? ["kind","tensor"] value
  literal? "constant-symmetric-tensor/v1" (← field? fields "kind")
  let rows ← array? (array? (rational? bits)) (← field? fields "tensor")
  match rows with
  | [[a,b],[c,d]] => some ⟨a,b,c,d⟩
  | _ => none

def decodeAffineVertex (bits : Nat) (value : Value) : Option (Nat × ℚ) := do
  let fields ← object? ["vertex","value"] value
  some ⟨← natural? 1_000_000 (← field? fields "vertex"),← rational? bits (← field? fields "value")⟩

def decodeAffineMaterial (bits : Nat) (value : Value) : Option AffineScalar := do
  let fields ← object? ["kind","vertices","coercivity_lower","coercivity_upper"] value
  literal? "affine-positive-scalar/v1" (← field? fields "kind")
  let vertices ← array? (decodeAffineVertex bits) (← field? fields "vertices")
  match vertices with
  | [(v0,a0),(v1,a1),(v2,a2)] =>
    some ⟨⟨v0,v1,v2⟩,⟨a0,a1,a2⟩,
      ← rational? bits (← field? fields "coercivity_lower"),
      ← rational? bits (← field? fields "coercivity_upper")⟩
  | _ => none

def decodeCellMaterial (bits : Nat) (value : Value) : Option Material :=
  (do some (Material.constant (← decodeMaterial bits value))) <|>
    (do some (Material.affine (← decodeAffineMaterial bits value)))

def decodeCell (value : Value) : Option CellIndices := do
  let entries ← array? (natural? 1_000_000) value
  match entries with
  | [v0,v1,v2] => some ⟨v0,v1,v2⟩
  | _ => none

def decodeBoundaryKind (value : Value) : Option BoundaryKind :=
  match value with
  | .string "dirichlet/v1" => some BoundaryKind.dirichlet
  | .string "neumann/v1" => some BoundaryKind.neumann
  | _ => none

def decodeBoundary (value : Value) : Option BoundaryRecord := do
  let fields ← object? ["vertices","kind","unit"] value
  let vertices ← array? (natural? 1_000_000) (← field? fields "vertices")
  let pair ← match vertices with
    | [first,second] => some (first,second)
    | _ => none
  let kind ← decodeBoundaryKind (← field? fields "kind")
  let unit ← array? (natural? 0) (← field? fields "unit")
  if unit.length=7 then some ⟨pair.1,pair.2,kind⟩ else none

def decodeMesh (bits : Nat) (value : Value) : Option Mesh := do
  let fields ← object? ["format","dimension","vertices","elements","diffusion","shape_regularity","boundaries"] value
  literal? "scicert-fem-certificate/0.2" (← field? fields "format")
  let dimension ← natural? 2 (← field? fields "dimension")
  if dimension≠2 then none else do
    let vertices ← array? (decodeVec bits) (← field? fields "vertices")
    let elements ← array? decodeCell (← field? fields "elements")
    let materials ← array? (decodeCellMaterial bits) (← field? fields "diffusion")
    let boundaries ← array? decodeBoundary (← field? fields "boundaries")
    if elements.length=0 ∨ maxCells<elements.length ∨ maxVertices<vertices.length ∨
        maxBoundaryRecords<boundaries.length ∨ materials.length≠elements.length then none else do
      some ⟨vertices,elements,materials,← rational? bits (← field? fields "shape_regularity"),boundaries⟩

def decodeCandidate (bits : Nat) (value : Value) : Option (List ℚ) :=
  array? (rational? bits) value

def decodeDirichletRecord (bits : Nat) (value : Value) : Option DirichletRecord := do
  let fields ← object? ["vertex","value"] value
  some ⟨← natural? 1_000_000 (← field? fields "vertex"),← rational? bits (← field? fields "value")⟩

def decodeDirichlet (bits : Nat) (value : Value) : Option (List DirichletRecord) := do
  let records ← array? (decodeDirichletRecord bits) value
  if maxDirichletRecords<records.length then none else some records

def decodeModel (bits : Nat) (mesh load candidate dirichlet : Value) : Option Model := do
  some ⟨← decodeMesh bits mesh,← array? (rational? bits) load,
    ← decodeCandidate bits candidate,← decodeDirichlet bits dirichlet⟩

def decodeFlux (bits : Nat) (value : Value) : Option Flux := do
  let fields ← object? ["offset","scale"] value
  some ⟨← decodeVec bits (← field? fields "offset"),← rational? bits (← field? fields "scale")⟩

def decodeEnergyDual (bits : Nat) (value : Value) : Option EnergyDual := do
  let fields ← object? ["kind","offset","weights","dual_constant_bound","output_radius"] value
  literal? "cellwise-constant-energy-dual/v1" (← field? fields "kind")
  some ⟨← rational? bits (← field? fields "offset"),
    ← array? (decodeVec bits) (← field? fields "weights"),
    ← rational? bits (← field? fields "dual_constant_bound"),
    ← rational? bits (← field? fields "output_radius")⟩

def decodeQoi (bits : Nat) (value : Value) : Option (Option EnergyDual) :=
  match value with
  | .null => some none
  | _ => do some (some (← decodeEnergyDual bits value))

def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format","mesh","load","candidate_nodal_values","dirichlet_values","flux","energy_error_bound","qoi"] value
  literal? "scicert-equilibrated-flux-certificate/0.2" (← field? fields "format")
  some ⟨← decodeModel bits (← field? fields "mesh") (← field? fields "load")
      (← field? fields "candidate_nodal_values") (← field? fields "dirichlet_values"),
    ← array? (decodeFlux bits) (← field? fields "flux"),
    ← rational? bits (← field? fields "energy_error_bound"),
    ← decodeQoi bits (← field? fields "qoi")⟩

def decodeRequest (bits : Nat) (value : Value) : Option Request := do
  let fields ← object? ["format","mesh","load","candidate_nodal_values","dirichlet_values","energy_error_bound","qoi"] value
  literal? "scicert-equilibrated-flux-request/0.1" (← field? fields "format")
  some ⟨← decodeModel bits (← field? fields "mesh") (← field? fields "load")
    (← field? fields "candidate_nodal_values") (← field? fields "dirichlet_values"),
    ← rational? bits (← field? fields "energy_error_bound"),
    ← decodeQoi bits (← field? fields "qoi")⟩

def Meaning (packet request : List UInt8) (limits : Limits) (bits : Nat) (requested : Request) : Prop :=
  ∃ source goal data,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket bits source=some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeRequest bits goal=some requested ∧ data.model=requested.model ∧
    data.qoi=requested.qoi ∧ FiniteValid data ∧ data.energyRadius≤requested.energyRadius

structure OriginalCertificate (packet request : List UInt8) (limits : Limits) (bits : Nat)
    (requested : Request) where
  data : Packet
  packet_decoded : decodeBytes (decodePacket bits) packet limits=some data
  request_decoded : decodeBytes (decodeRequest bits) request limits=some requested
  exact_model : data.model=requested.model
  exact_qoi : data.qoi=requested.qoi
  numeric_valid : FiniteValid data
  radius_widening : data.energyRadius≤requested.energyRadius

theorem OriginalCertificate.source_meaning {packet request limits bits requested}
    (certificate : OriginalCertificate packet request limits bits requested) :
    Meaning packet request limits bits requested := by
  obtain ⟨source,grammar,resources,decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal,goalGrammar,goalResources,goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source,goal,certificate.data,grammar,resources,decoded,goalGrammar,goalResources,goalDecoded,
    certificate.exact_model,certificate.exact_qoi,certificate.numeric_valid,certificate.radius_widening⟩

theorem meaning_sound {packet request limits bits requested}
    (meaning : Meaning packet request limits bits requested) :
    0≤requested.energyRadius ∧ ∃ data, data.model=requested.model ∧ data.qoi=requested.qoi ∧
      residualSquared data≤requested.energyRadius^2 ∧ QoIBound data := by
  obtain ⟨_,_,data,_,_,_,_,_,_,model,qoi,valid,widening⟩ := meaning
  have bound := requested_residual_bound valid widening
  exact ⟨bound.1,data,model,qoi,bound.2,finite_qoi_bound valid⟩

theorem OriginalCertificate.sound {packet request limits bits requested}
    (certificate : OriginalCertificate packet request limits bits requested) :
    Meaning packet request limits bits requested ∧
      0≤requested.energyRadius ∧ residualSquared certificate.data≤requested.energyRadius^2 ∧
      QoIBound certificate.data := by
  have bound := requested_residual_bound certificate.numeric_valid certificate.radius_widening
  exact ⟨certificate.source_meaning,bound.1,bound.2,finite_qoi_bound certificate.numeric_valid⟩

#print axioms SciCert.FEM.AnisotropicSource.Wire.OriginalCertificate.source_meaning
#print axioms SciCert.FEM.AnisotropicSource.Wire.meaning_sound
#print axioms SciCert.FEM.AnisotropicSource.Wire.OriginalCertificate.sound
end SciCert.FEM.AnisotropicSource.Wire
