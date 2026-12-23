import SciCert.General.SolverSource
import SciCert.General.IEEEResidual

/-! Additive original-byte finite-IEEE residual-enclosure path.  The established
legacy solver decoder and certificate are imported unchanged. -/
namespace SciCert.General.SolverSource
open SciCert.Wire SciCert.Wire.Fields SciCert.General.LinearSystem

structure SourcePacket where
  linear : Packet
  residualEnclosure : IEEEResidual.Enclosure
  magnitudeEnclosures : Option (List IEEEResidual.Enclosure)
  deriving DecidableEq

def ValidMagnitudes (linear : Packet) (format : IEEEResidual.Format)
    (bounds : List IEEEResidual.Enclosure) : Prop :=
  IEEEResidual.ValidMagnitudes format
    (List.ofFn fun i : Index linear.approximation => |residual linear.approximation i|)
    bounds linear.residualUpper

instance (linear : Packet) (format : IEEEResidual.Format)
    (bounds : List IEEEResidual.Enclosure) : Decidable (ValidMagnitudes linear format bounds) := by
  unfold ValidMagnitudes
  infer_instance

def ValidArithmetic (packet : SourcePacket) : Prop :=
  packet.residualEnclosure.Valid packet.linear.residualUpper ∧
  match packet.magnitudeEnclosures with
  | none => True
  | some bounds => ValidMagnitudes packet.linear packet.residualEnclosure.format bounds

instance (packet : SourcePacket) : Decidable (ValidArithmetic packet) := by
  unfold ValidArithmetic
  split <;> infer_instance

def decodeIEEEPacket (bits : Nat) (value : Value) : Option SourcePacket := do
  let fields ← object? ["format", "operator", "rhs", "candidate", "stability", "residual",
    "arithmetic", "preconditioner", "error_channels", "qoi", "resource_bounds"] value
  literal? "scicert-solver-certificate/0.1" (← field? fields "format")
  let approximation ← decodeApproximation bits fields
  let stability ← decodeStability bits (← field? fields "stability")
  let residual ← object? ["norm", "upper"] (← field? fields "residual")
  literal? "euclidean/v1" (← field? residual "norm")
  let upper ← rational? bits (← field? residual "upper")
  let rawArithmetic ← field? fields "arithmetic"
  let .object entries := rawArithmetic | none
  let magnitudeMode ← match ← field? entries "outward_rounding" with
    | .string "finite-ieee-enclosure/v1" => some false
    | .string "finite-ieee-residual-magnitudes/v1" => some true
    | _ => none
  let arithmetic ← object? (["model", "outward_rounding", "residual_upper_enclosure"] ++
    if magnitudeMode then ["residual_magnitude_enclosures"] else []) rawArithmetic
  literal? "exact-rational/v1" (← field? arithmetic "model")
  let enclosure ← IEEEResidual.decodeEnclosure (← field? arithmetic "residual_upper_enclosure")
  let components ← if magnitudeMode then do
    let rows ← array? IEEEResidual.decodeEnclosure (← field? arithmetic "residual_magnitude_enclosures")
    some (some rows)
  else some none
  decodePreconditioner (← field? fields "preconditioner")
  decodeErrorChannels bits (← field? fields "error_channels")
  decodeResourceBounds (← field? fields "resource_bounds")
  some ⟨⟨approximation, stability, upper⟩, enclosure, components⟩

def IEEEMeaning (packet request : List UInt8) (limits : Limits) (bits : Nat) (requested : Claim) : Prop :=
  ∃ source goal data eta,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeIEEEPacket bits source = some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim bits goal = some requested ∧ data.linear.approximation = requested.approximation ∧
    Valid data.linear eta requested.radius ∧ ValidArithmetic data

structure IEEEOriginalCertificate (packet request : List UInt8) (limits : Limits)
    (bits : Nat) (requested : Claim) where
  data : SourcePacket
  eta : ℚ
  packet_decoded : decodeBytes (decodeIEEEPacket bits) packet limits = some data
  request_decoded : decodeBytes (decodeClaim bits) request limits = some requested
  exact_problem : data.linear.approximation = requested.approximation
  numeric_valid : Valid data.linear eta requested.radius
  arithmetic_valid : ValidArithmetic data

theorem IEEEOriginalCertificate.source_meaning {packet request limits bits requested}
    (certificate : IEEEOriginalCertificate packet request limits bits requested) :
    IEEEMeaning packet request limits bits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal, goalGrammar, goalResources, goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source, goal, certificate.data, certificate.eta, grammar, resources, decoded,
    goalGrammar, goalResources, goalDecoded, certificate.exact_problem, certificate.numeric_valid,
    certificate.arithmetic_valid⟩

theorem ieee_meaning_sound {packet request limits bits requested}
    (meaning : IEEEMeaning packet request limits bits requested) : requested.denotation := by
  obtain ⟨_, _, data, eta, _, _, _, _, _, _, exact, valid, _⟩ := meaning
  have same : requested = ⟨data.linear.approximation, requested.radius⟩ := by
    cases requested
    simp_all
  rw [same]
  exact claim_sound data.linear eta _ valid

theorem IEEEOriginalCertificate.sound {packet request limits bits requested}
    (certificate : IEEEOriginalCertificate packet request limits bits requested) :
    IEEEMeaning packet request limits bits requested ∧ requested.denotation :=
  ⟨certificate.source_meaning, ieee_meaning_sound certificate.source_meaning⟩

#print axioms IEEEOriginalCertificate.source_meaning
#print axioms ieee_meaning_sound
#print axioms IEEEOriginalCertificate.sound
end SciCert.General.SolverSource
