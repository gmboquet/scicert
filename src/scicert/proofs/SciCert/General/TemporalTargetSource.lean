import SciCert.Wire.Fields

/-! Original-byte replay for one bounded temporal-target axis conversion.
The wrapper is verifier-owned. Lean strictly decodes a source target, a
 destination axis and a claimed converted target, then independently checks the
exact rational conversion and identity-relevant structural key. Averaging maps
remain declarations; no integral, chronology or physical calibration is computed. -/
namespace SciCert.General.TemporalTargetSource
open SciCert.Wire
open SciCert.Wire.Fields

abbrev rational? := Fields.rational? 256

inductive TargetKind where
  | physicalTime | nominalAge | depth | instantaneousState | averagedState
  deriving DecidableEq

inductive AxisUnit where
  | year | kiloyear
  deriving DecidableEq

inductive Direction where
  | forward | reverse
  deriving DecidableEq

structure Axis where
  conventionId : String
  unit : AxisUnit
  direction : Direction
  epochOffset : ℚ
  sourceDigest : String
  deriving DecidableEq

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure AverageOperator where
  id : String
  domain : String
  lossContract : String
  deriving DecidableEq

structure Target where
  identifier : String
  kind : TargetKind
  dimension : List Int
  scale : ℚ
  axis : Option Axis
  support : Interval
  operator : Option AverageOperator
  deriving DecidableEq

/-- This is the exact structural payload of scicert-temporal-target/0.1 identity.
The SHA-256 serialization of this key remains a host encoding concern. -/
structure TargetKey where
  identifier : String
  kind : TargetKind
  dimension : List Int
  scale : ℚ
  canonicalSupport : Interval
  operator : Option AverageOperator
  deriving DecidableEq

structure Packet where
  target : Target
  destination : Axis
  converted : Target
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def asciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def identifierTail (c : Char) : Bool :=
  asciiLetter c || ('0' ≤ c && c ≤ '9') ||
    c == '.' || c == '_' || c == ':' || c == '/' || c == '-'

def identifier? (value : Value) : Option String := do
  let text ← string? value
  match text.toList with
  | [] => none
  | first :: rest =>
    if asciiLetter first && rest.all identifierTail && text.toList.length ≤ 128 then
      some text
    else none

def digest? (value : Value) : Option String := do
  let text ← string? value
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text
  else none

def exponent? : Value → Option Int
  | .integer n => if -127 ≤ n ∧ n ≤ 127 then some n else none
  | _ => none

def decodeKind : Value → Option TargetKind
  | .string "physical-time" => some .physicalTime
  | .string "nominal-age" => some .nominalAge
  | .string "depth" => some .depth
  | .string "instantaneous-state" => some .instantaneousState
  | .string "averaged-state" => some .averagedState
  | _ => none

def decodeUnit : Value → Option AxisUnit
  | .string "year" => some .year
  | .string "kiloyear" => some .kiloyear
  | _ => none

def decodeDirection : Value → Option Direction
  | .string "forward" => some .forward
  | .string "reverse" => some .reverse
  | _ => none

def decodeAxis (value : Value) : Option Axis := do
  let fields ← object? ["convention_id", "canonical_meaning", "unit", "direction",
    "epoch_offset", "source_digest"] value
  let conventionId ← identifier? (← field? fields "convention_id")
  literal? "years-CE/v1" (← field? fields "canonical_meaning")
  some ⟨conventionId, ← decodeUnit (← field? fields "unit"),
    ← decodeDirection (← field? fields "direction"),
    ← rational? (← field? fields "epoch_offset"),
    ← digest? (← field? fields "source_digest")⟩

def decodeInterval (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  some ⟨← rational? (← field? fields "lower"), ← rational? (← field? fields "upper")⟩

def decodeOperator (value : Value) : Option AverageOperator := do
  let fields ← object? ["id", "domain", "loss_contract"] value
  some ⟨← identifier? (← field? fields "id"), ← digest? (← field? fields "domain"),
    ← identifier? (← field? fields "loss_contract")⟩

def timeDimension : List Int := [0, 0, 1, 0, 0, 0, 0]
def lengthDimension : List Int := [1, 0, 0, 0, 0, 0, 0]

def Target.Valid (target : Target) : Prop :=
  target.dimension.length = 7 ∧ target.scale ≠ 0 ∧ target.support.lower ≤ target.support.upper ∧
    match target.kind with
    | .physicalTime | .nominalAge =>
      target.dimension = timeDimension ∧ target.axis.isSome ∧ target.operator.isNone
    | .depth => target.dimension = lengthDimension ∧ target.axis.isNone ∧ target.operator.isNone
    | .instantaneousState =>
      target.axis.isSome ∧ target.support.lower = target.support.upper ∧ target.operator.isNone
    | .averagedState =>
      target.axis.isSome ∧ target.support.lower < target.support.upper ∧ target.operator.isSome

instance (target : Target) : Decidable target.Valid := by
  unfold Target.Valid
  cases target.kind <;> infer_instance

def decodeTarget (value : Value) : Option Target := do
  let fields ← object? ["id", "kind", "dimension", "scale", "axis", "support", "operator"] value
  let identifier ← identifier? (← field? fields "id")
  let kind ← decodeKind (← field? fields "kind")
  let dimension ← array? exponent? (← field? fields "dimension")
  let scale ← rational? (← field? fields "scale")
  let axis ← match ← field? fields "axis" with
    | .null => some none
    | axis => do some (some (← decodeAxis axis))
  let support ← decodeInterval (← field? fields "support")
  let operator ← match kind, ← field? fields "operator" with
    | .averagedState, operator => do some (some (← decodeOperator operator))
    | _, .null => some none
    | _, _ => none
  let target : Target := ⟨identifier, kind, dimension, scale, axis, support, operator⟩
  if target.Valid then some target else none

def Axis.scale (axis : Axis) : ℚ :=
  match axis.unit with | .year => 1 | .kiloyear => 1000

def Axis.sign (axis : Axis) : ℚ :=
  match axis.direction with | .forward => 1 | .reverse => -1

def Axis.toCanonical (axis : Axis) (value : ℚ) : ℚ :=
  axis.epochOffset + axis.sign * axis.scale * value

def Axis.fromCanonical (axis : Axis) (value : ℚ) : ℚ :=
  axis.sign * (value - axis.epochOffset) / axis.scale

def ordered (first second : ℚ) : Interval :=
  ⟨min first second, max first second⟩

def Target.canonicalSupport (target : Target) : Interval :=
  match target.axis with
  | none => target.support
  | some axis => ordered (axis.toCanonical target.support.lower) (axis.toCanonical target.support.upper)

def Target.key (target : Target) : TargetKey :=
  ⟨target.identifier, target.kind, target.dimension, target.scale, target.canonicalSupport, target.operator⟩

def convert (target : Target) (destination : Axis) : Option Target :=
  match target.axis with
  | none => none
  | some _ =>
    let canonical := target.canonicalSupport
    some { target with
      axis := some destination
      support := ordered (destination.fromCanonical canonical.lower)
        (destination.fromCanonical canonical.upper) }

/-- Acceptance includes both exact conversion and the two semantic invariants.
The explicit checks make these invariants part of every per-input kernel proof. -/
def Packet.ValidConversion (packet : Packet) : Prop :=
  match convert packet.target packet.destination with
  | none => False
  | some converted =>
    converted = packet.converted ∧
      converted.canonicalSupport = packet.target.canonicalSupport ∧
      converted.key = packet.target.key

instance (packet : Packet) : Decidable packet.ValidConversion := by
  unfold Packet.ValidConversion
  split <;> infer_instance

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "target", "destination", "converted"] value
  literal? "scicert-temporal-target-conversion/0.1" (← field? fields "format")
  some ⟨← decodeTarget (← field? fields "target"), ← decodeAxis (← field? fields "destination"),
    ← decodeTarget (← field? fields "converted")⟩

def decodeValidPacket (value : Value) : Option Packet :=
  match decodePacket value with
  | none => none
  | some packet => if packet.ValidConversion then some packet else none

def decodeReplay (value : Value) : Option Target := do
  let packet ← decodeValidPacket value
  some packet.converted

abbrev decodeBytes := @Fields.decodeBytes

theorem rational_has_text_meaning {value : Value} {q : ℚ}
    (accepted : rational? value = some q) :
    ∃ text, value = .string text ∧ NumericText.RationalText 256 text q :=
  Fields.rational_has_text_meaning accepted

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

theorem decodeValidPacket_identity {value packet}
    (accepted : decodeValidPacket value = some packet) : packet.ValidConversion := by
  unfold decodeValidPacket at accepted
  split at accepted
  next => contradiction
  next decoded source =>
    split at accepted
    next valid =>
      have exact_packet : decoded = packet := Option.some.inj accepted
      cases exact_packet
      exact valid
    next => contradiction

theorem decodeBytes_valid {bytes limits packet}
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) : packet.ValidConversion := by
  obtain ⟨source, _, _, decoded⟩ := decodeBytes_sound accepted
  exact decodeValidPacket_identity decoded

/-- Byte-indexed meaning retains strict grammar/resource acceptance and the full
native conversion, not merely a source digest or host-computed target. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : Target) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeReplay source = some requested

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded⟩

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : Target) where
  result : Target
  packet_decoded : decodeBytes decodeReplay packet limits = some result
  exact_result : result = requested

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  rw [← certificate.exact_result]
  exact decodeReplay_sound certificate.packet_decoded

theorem OriginalCertificate.sound {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := certificate.source_meaning

#print axioms rational_has_text_meaning
#print axioms decodeBytes_sound
#print axioms decodeValidPacket_identity
#print axioms decodeBytes_valid
#print axioms decodeReplay_sound
#print axioms OriginalCertificate.source_meaning
#print axioms OriginalCertificate.sound
end SciCert.General.TemporalTargetSource
