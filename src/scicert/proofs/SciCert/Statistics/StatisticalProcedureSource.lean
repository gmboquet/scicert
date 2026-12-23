import SciCert.Statistics.AdaptiveCompositionSource

/-! Strict original-byte decoding for the bounded measurable-joint-calibration
general statistical-procedure wrapper. This module checks only wrapper
composition and risk bindings. Mathematical coverage remains the existing
AdaptiveCompositionSource original-byte certificate's conclusion. -/
namespace SciCert.Statistics.StatisticalProcedureSource
open SciCert.Wire
open SciCert.Statistics
open SciCert.Statistics.AdaptiveCompositionSource

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev rational? := Fields.rational? 256

/-- SHA-256 of the canonical bounded adaptive packet. Hash computation remains
in the host raw-byte binding; Lean checks this literal together with the full
embedded packet decoded by AdaptiveCompositionSource. -/
def compositionDigest : String :=
  "sha256:d84988b842459b98e4e5b9a56ea426db1e5175197744ae49c27c095f070e2823"

def generalLawWitness : String :=
  "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

structure Execution where
  selectionFamily : List String
  numericalFailure : Bool

structure Risk where
  statistical : ℚ
  numerical : ℚ
  failure : ℚ
  selection : ℚ
  total : ℚ

def decodeLaw (value : Value) : Option Unit := do
  let fields ← object? ["kind", "parameter_space", "nonempty_witness", "study_sampling"] value
  literal? "real-valued-measurable/v1" (← field? fields "kind")
  literal? "unit-interval-borel/v1" (← field? fields "parameter_space")
  literal? generalLawWitness (← field? fields "nonempty_witness")
  literal? "hypothetical" (← field? fields "study_sampling")

def decodeProcedureHeader (value : Value) : Option Unit := do
  let fields ← object? ["method", "source_digest", "theorem_profile"] value
  literal? "measurable-joint-calibration/v1" (← field? fields "method")
  literal? compositionDigest (← field? fields "source_digest")
  literal? "SciCert.Statistics.AdaptiveComposition.stopped_selected_failure_coverage"
    (← field? fields "theorem_profile")

def decodeExecution (value : Value) : Option Execution := do
  let fields ← object? ["stopping", "selection_family", "numerical_failure"] value
  literal? "filtration-valid" (← field? fields "stopping")
  let selection ← field? fields "selection_family"
  let failure ← field? fields "numerical_failure"
  match selection, failure with
  | .array [.string "calibration-lower/v1", .string "calibration-upper/v1"],
    .bool numericalFailure =>
    if numericalFailure then
      some ⟨["calibration-lower/v1", "calibration-upper/v1"], numericalFailure⟩
    else none
  | _, _ => none

def probability? (value : Value) : Option ℚ := do
  let q ← rational? value
  if 0 ≤ q ∧ q ≤ 1 then some q else none

def decodeRisk (execution : Execution) (claim : Claim) (value : Value) : Option Risk := do
  let fields ← object? ["statistical", "numerical", "failure", "selection", "total"] value
  let statistical ← probability? (← field? fields "statistical")
  let numerical ← probability? (← field? fields "numerical")
  let failure ← probability? (← field? fields "failure")
  let selection ← probability? (← field? fields "selection")
  let total ← probability? (← field? fields "total")
  let selectionBound := min 1 (claim.calibrationLower + claim.calibrationUpper)
  if statistical = claim.predictionRisk ∧ numerical = 0 ∧
      failure = claim.executionRisk ∧ selection = selectionBound ∧
      total = statistical + numerical + failure + selection ∧
      total = 1 - claim.claimedLower ∧
      (execution.selectionFamily ≠ [] → 0 < selection) ∧
      (execution.selectionFamily = [] → selection = 0) ∧
      (execution.numericalFailure → 0 < failure) then
    some ⟨statistical, numerical, failure, selection, total⟩
  else none

def decodeReport (value : Value) : Option Unit := do
  let fields ← object? ["lower", "upper", "realized_target_membership"] value
  let lower ← rational? (← field? fields "lower")
  let upper ← rational? (← field? fields "upper")
  match (← field? fields "realized_target_membership") with
  | .null => if lower ≤ upper then some () else none
  | _ => none

/-- Decode every wrapper field and the embedded adaptive packet. The returned
claim is the existing bounded adaptive decoder's numerical claim, not a second
statistical statement or semantic authority. -/
def decodeProcedure (value : Value) : Option Claim := do
  let fields ← object? ["format", "law", "procedure", "premises", "execution", "risk",
    "report"] value
  literal? "scicert-statistical-procedure/0.1" (← field? fields "format")
  decodeLaw (← field? fields "law")
  decodeProcedureHeader (← field? fields "procedure")
  let premises ← object? ["composition"] (← field? fields "premises")
  let claim ← decodePacket (← field? premises "composition")
  let execution ← decodeExecution (← field? fields "execution")
  let _ ← decodeRisk execution claim (← field? fields "risk")
  decodeReport (← field? fields "report")
  some claim

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed wrapper meaning: strict grammar, resource bounds and complete
wrapper/embedded-composition decoding. It deliberately contains no independent
coverage assertion. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : Claim) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeProcedure source = some requested

structure OriginalCertificate (packet : List UInt8) (limits : Limits) (requested : Claim) where
  parameters : Claim
  packet_decoded : decodeBytes decodeProcedure packet limits = some parameters
  exact_claim : parameters = requested

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  rw [certificate.exact_claim] at decoded
  exact ⟨source, grammar, resources, decoded⟩

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
end SciCert.Statistics.StatisticalProcedureSource
