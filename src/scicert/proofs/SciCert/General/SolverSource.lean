import SciCert.General.LinearSystem
import SciCert.Wire.Fields

namespace SciCert.General.SolverSource
open SciCert.Wire SciCert.Wire.Fields SciCert.General.LinearSystem

def decodeCSR (bits : Nat) (value : Value) : Option CSR := do
  let fields ← object? ["kind", "n", "rows", "columns", "values"] value
  literal? "csr/v1" (← field? fields "kind")
  let n ← natural? 100000 (← field? fields "n")
  let rows ← array? (natural? 2000000) (← field? fields "rows")
  let columns ← array? (natural? 99999) (← field? fields "columns")
  let values ← array? (rational? bits) (← field? fields "values")
  let data : CSR := ⟨n, rows, columns, values⟩
  if data.Valid then some data else none

def decodeQoi (bits : Nat) : Value → Option (Option Affine)
  | .null => some none
  | value => do
    let fields ← object? ["offset", "weights"] value
    let offset ← rational? bits (← field? fields "offset")
    let weights ← array? (rational? bits) (← field? fields "weights")
    some (some ⟨offset, weights⟩)

def decodeApproximation (bits : Nat) (fields : List (String × Value)) : Option Approximation := do
  let operator ← decodeCSR bits (← field? fields "operator")
  let rhs ← array? (rational? bits) (← field? fields "rhs")
  let candidate ← array? (rational? bits) (← field? fields "candidate")
  let qoi ← decodeQoi bits (← field? fields "qoi")
  let data : Approximation := ⟨operator, rhs, candidate, qoi⟩
  if data.Valid then some data else none

def decodeStability (bits : Nat) (value : Value) : Option Stability := do
  match value with
  | .object fields =>
    match ← field? fields "model" with
    | .string "symmetric-diagonal-dominance/v1" =>
      let fields ← object? ["model", "operator", "lower"] value
      literal? "original" (← field? fields "operator")
      some (.dominance (← rational? bits (← field? fields "lower")))
    | .string "verified-approximate-inverse/v1" =>
      let fields ← object? ["model", "operator", "inverse", "contraction"] value
      literal? "original" (← field? fields "operator")
      let inverse ← decodeCSR bits (← field? fields "inverse")
      let contraction ← rational? bits (← field? fields "contraction")
      some (.approximate inverse contraction)
    | _ => none
  | _ => none

def nonemptyString? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

def positiveNatural? : Value → Option Nat
  | .integer value => if 0 < value then some value.toNat else none
  | _ => none

def decodePreconditioner : Value → Option Unit
  | .null => some ()
  | value => do
    let fields ← object? ["kind", "digest"] value
    let _ ← nonemptyString? (← field? fields "kind")
    let _ ← nonemptyString? (← field? fields "digest")
    some ()

def decodeErrorChannel (bits : Nat) (value : Value) : Option Unit := do
  let fields ← object? ["status", "bound", "basis"] value
  let basis ← nonemptyString? (← field? fields "basis")
  match ← field? fields "status" with
  | .string "bound" => do
    let bound ← rational? bits (← field? fields "bound")
    if bound < 0 ∨ (bound = 0 ∧ basis = "omitted") then none else some ()
  | .string "unresolved" => do
    match ← field? fields "bound" with
    | .null => some ()
    | _ => none
  | _ => none

def decodeErrorChannels (bits : Nat) (value : Value) : Option Unit := do
  let fields ← object? ["data", "algebraic", "roundoff", "quadrature", "geometry",
    "boundary", "reconstruction"] value
  decodeErrorChannel bits (← field? fields "data")
  decodeErrorChannel bits (← field? fields "algebraic")
  decodeErrorChannel bits (← field? fields "roundoff")
  decodeErrorChannel bits (← field? fields "quadrature")
  decodeErrorChannel bits (← field? fields "geometry")
  decodeErrorChannel bits (← field? fields "boundary")
  decodeErrorChannel bits (← field? fields "reconstruction")

def decodeResourceBounds (value : Value) : Option Unit := do
  let fields ← object? ["max_dimension", "max_nonzeros", "max_arithmetic_bits"] value
  let _ ← positiveNatural? (← field? fields "max_dimension")
  let _ ← positiveNatural? (← field? fields "max_nonzeros")
  let _ ← positiveNatural? (← field? fields "max_arithmetic_bits")
  some ()

/-- The mathematical projection is the exact discrete system and its witnesses.
Auxiliary scientific declarations are strictly decoded, but no physical bound or
actual resource-consumption fact is inferred from their producer-declared values. -/
def decodePacket (bits : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format", "operator", "rhs", "candidate", "stability", "residual",
    "arithmetic", "preconditioner", "error_channels", "qoi", "resource_bounds"] value
  literal? "scicert-solver-certificate/0.1" (← field? fields "format")
  let approximation ← decodeApproximation bits fields
  let stability ← decodeStability bits (← field? fields "stability")
  let residual ← object? ["norm", "upper"] (← field? fields "residual")
  literal? "euclidean/v1" (← field? residual "norm")
  let upper ← rational? bits (← field? residual "upper")
  let arithmetic ← object? ["model", "outward_rounding"] (← field? fields "arithmetic")
  literal? "exact-rational/v1" (← field? arithmetic "model")
  literal? "not-required" (← field? arithmetic "outward_rounding")
  decodePreconditioner (← field? fields "preconditioner")
  decodeErrorChannels bits (← field? fields "error_channels")
  decodeResourceBounds (← field? fields "resource_bounds")
  some ⟨approximation, stability, upper⟩

def decodeClaim (bits : Nat) (value : Value) : Option Claim := do
  let fields ← object? ["format", "operator", "rhs", "candidate", "qoi", "coordinate_radius"] value
  literal? "scicert-linear-solve-claim/0.1" (← field? fields "format")
  let approximation ← decodeApproximation bits fields
  let radius ← rational? bits (← field? fields "coordinate_radius")
  some ⟨approximation, radius⟩

def Meaning (packet request : List UInt8) (limits : Limits) (bits : Nat) (requested : Claim) : Prop :=
  ∃ source goal data eta,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket bits source = some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim bits goal = some requested ∧ data.approximation = requested.approximation ∧
    Valid data eta requested.radius

structure OriginalCertificate (packet request : List UInt8) (limits : Limits)
    (bits : Nat) (requested : Claim) where
  data : Packet
  eta : ℚ
  packet_decoded : decodeBytes (decodePacket bits) packet limits = some data
  request_decoded : decodeBytes (decodeClaim bits) request limits = some requested
  exact_problem : data.approximation = requested.approximation
  numeric_valid : Valid data eta requested.radius

theorem OriginalCertificate.source_meaning {packet request limits bits requested}
    (certificate : OriginalCertificate packet request limits bits requested) :
    Meaning packet request limits bits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal, goalGrammar, goalResources, goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source, goal, certificate.data, certificate.eta, grammar, resources, decoded,
    goalGrammar, goalResources, goalDecoded, certificate.exact_problem, certificate.numeric_valid⟩

theorem meaning_sound {packet request limits bits requested}
    (meaning : Meaning packet request limits bits requested) : requested.denotation := by
  obtain ⟨_, _, data, eta, _, _, _, _, _, _, exact, valid⟩ := meaning
  have same : requested = ⟨data.approximation, requested.radius⟩ := by
    cases requested
    simp_all
  rw [same]
  exact claim_sound data eta _ valid

theorem OriginalCertificate.sound {packet request limits bits requested}
    (certificate : OriginalCertificate packet request limits bits requested) :
    Meaning packet request limits bits requested ∧ requested.denotation :=
  ⟨certificate.source_meaning, meaning_sound certificate.source_meaning⟩

#print axioms OriginalCertificate.source_meaning
#print axioms meaning_sound
#print axioms OriginalCertificate.sound
end SciCert.General.SolverSource
