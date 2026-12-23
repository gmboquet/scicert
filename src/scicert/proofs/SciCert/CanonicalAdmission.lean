import SciCert.Semantics
import SciCert.Wire.Fields

namespace SciCert.CanonicalAdmission
open SciCert.Wire SciCert.Wire.Fields

/-- Exact source-declared native effect identities. The host resolves these
    identities to the selected canonical graph; these records are not proofs of
    the referenced claims. -/
structure Declaration where
  assumption : String
  claim : String
  deriving DecidableEq, Repr

structure Source where
  declarations : List Declaration
  deriving DecidableEq, Repr

structure Request where
  root : String
  source : String
  assumptions : List String
  deriving DecidableEq, Repr

def declaration? : Value → Option Declaration
  | .object fields => do
    let _ ← object? ["assumption", "claim", "effect"] (.object fields)
    let assumption ← field? fields "assumption"
    let claim ← field? fields "claim"
    let effect ← field? fields "effect"
    match assumption, claim, effect with
    | .string assumption, .string claim, .string "native-world-invariant/v1" =>
        some ⟨assumption, claim⟩
    | _, _, _ => none
  | _ => none

def source? : Value → Option Source
  | .object fields => do
    let _ ← object? ["declarations", "format", "profile"] (.object fields)
    let format ← field? fields "format"
    let profile ← field? fields "profile"
    let declarations ← field? fields "declarations"
    match format, profile, declarations with
    | .string "scicert-canonical-admission-source/0.1",
      .string "spd-bernoulli-mean-admission/v1", .array entries =>
        some ⟨← entries.mapM declaration?⟩
    | _, _, _ => none
  | _ => none

def request? : Value → Option Request
  | .object fields => do
    let _ ← object? ["assumptions", "format", "profile", "root", "source"] (.object fields)
    let format ← field? fields "format"
    let profile ← field? fields "profile"
    let root ← field? fields "root"
    let source ← field? fields "source"
    let assumptions ← field? fields "assumptions"
    match format, profile, root, source, assumptions with
    | .string "scicert-canonical-admission-request/0.1",
      .string "spd-bernoulli-mean-admission/v1", .string root, .string source,
      .array entries =>
        some ⟨root, source, ← entries.mapM (fun
          | .string assumption => some assumption
          | _ => none)⟩
    | _, _, _, _, _ => none
  | _ => none

def decodeSource (bytes : List UInt8) (limits : Limits) : Option Source :=
  decodeBytes source? bytes limits

def decodeRequest (bytes : List UInt8) (limits : Limits) : Option Request :=
  decodeBytes request? bytes limits

#print axioms decodeSource
#print axioms decodeRequest
end SciCert.CanonicalAdmission
