import SciCert.Statistics.ProxyDependence
import SciCert.Wire.Fields

/-! Strict original-byte decoding for the bounded synthetic three-record/two-site
proxy-dependence reference. Every identity, witness, partition, risk and claimed
result is checked. Additional re-encoded records and changed aliases are outside
this bounded native profile and are rejected rather than replayed by the host. -/
namespace SciCert.Statistics.ProxyDependenceSource
open SciCert.Wire
open SciCert.Statistics
open SciCert.Statistics.ProxyDependence

abbrev object? := Fields.object?
abbrev field? := Fields.field?
abbrev literal? := Fields.literal?
abbrev natural? := Fields.natural?
abbrev rational? := Fields.rational? 256

structure Record where
  recordId : String
  archiveIdentity : String
  specimenIdentity : String
  encodingDigest : String
  sourceFamily : String
  proxyType : String
  chronologyGroup : String
  calibrationGroup : String
  inferenceUnit : String
  badEvent : String
  badRisk : ℚ
  badRiskWitness : String
  measurableEventWitness : String
  deriving DecidableEq

structure Claim where
  riskUpper : ℚ
  coverageLower : ℚ
  effectiveUnits : Nat
  deriving DecidableEq

def generalDigest : String :=
  "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

def radiocarbon : Record :=
  ⟨"radiocarbon", "site-a-archive", "site-a-specimen", generalDigest,
    "shared-basin-archive/v1", "radiocarbon/v1", "site-a-chronology",
    "site-a-calibration", "site-a", "site-a-shared-failure", 1 / 20,
    generalDigest, generalDigest⟩

def luminescence : Record :=
  ⟨"OSL", "site-a-archive", "site-a-specimen", generalDigest,
    "shared-basin-archive/v1", "optically-stimulated-luminescence/v1",
    "site-a-chronology", "site-a-calibration", "site-a",
    "site-a-shared-failure", 1 / 20, generalDigest, generalDigest⟩

def treeRing : Record :=
  ⟨"tree-ring", "site-b-archive", "site-b-specimen", generalDigest,
    "shared-basin-archive/v1", "tree-ring/v1", "site-b-chronology",
    "site-b-calibration", "site-b", "site-b-shared-failure", 1 / 10,
    generalDigest, generalDigest⟩

/-- Decode all thirteen fields against one fixed record identity. In particular,
archive/specimen/unit partitions and bad-event premises cannot drift between
records that share the site-A inference unit. -/
def decodeRecord (expected : Record) (value : Value) : Option Unit := do
  let fields ← object? ["record_id", "archive_identity", "specimen_identity",
    "encoding_digest", "source_family", "proxy_type", "chronology_group",
    "calibration_group", "inference_unit", "bad_event", "bad_risk",
    "bad_risk_witness", "measurable_event_witness"] value
  literal? expected.recordId (← field? fields "record_id")
  literal? expected.archiveIdentity (← field? fields "archive_identity")
  literal? expected.specimenIdentity (← field? fields "specimen_identity")
  literal? expected.encodingDigest (← field? fields "encoding_digest")
  literal? expected.sourceFamily (← field? fields "source_family")
  literal? expected.proxyType (← field? fields "proxy_type")
  literal? expected.chronologyGroup (← field? fields "chronology_group")
  literal? expected.calibrationGroup (← field? fields "calibration_group")
  literal? expected.inferenceUnit (← field? fields "inference_unit")
  literal? expected.badEvent (← field? fields "bad_event")
  let risk ← rational? (← field? fields "bad_risk")
  if risk = expected.badRisk then
    literal? expected.badRiskWitness (← field? fields "bad_risk_witness")
    literal? expected.measurableEventWitness (← field? fields "measurable_event_witness")
  else none

def decodeLaw (value : Value) : Option Unit := do
  let fields ← object? ["identity", "probability_witness", "study_sampling"] value
  literal? "synthetic-correlated-proxy-law/v1" (← field? fields "identity")
  literal? generalDigest (← field? fields "probability_witness")
  literal? "synthetic" (← field? fields "study_sampling")

def decodeClaim (value : Value) : Option Claim := do
  let fields ← object? ["independence", "claimed_risk_upper",
    "claimed_coverage_lower_bound", "claimed_effective_units"] value
  literal? "not-assumed" (← field? fields "independence")
  let risk ← rational? (← field? fields "claimed_risk_upper")
  let coverage ← rational? (← field? fields "claimed_coverage_lower_bound")
  let units ← natural? 256 (← field? fields "claimed_effective_units")
  some ⟨risk, coverage, units⟩

/-- Exactly three records are accepted. Their order is part of this bounded
reference, and the two site-A rows collapse to the same event before addition. -/
def decodePacket (value : Value) : Option Claim := do
  let fields ← object? ["format", "law", "records", "claim"] value
  literal? "scicert-proxy-dependence/0.1" (← field? fields "format")
  decodeLaw (← field? fields "law")
  match (← field? fields "records") with
  | .array [first, second, third] =>
    decodeRecord radiocarbon first
    decodeRecord luminescence second
    decodeRecord treeRing third
    decodeClaim (← field? fields "claim")
  | _ => none

/-- Native arithmetic is recomputed from the two unique events. The shared
site-A 1/20 allocation is not counted once per proxy or encoding. -/
def Valid (claim : Claim) : Prop :=
  claim.riskUpper = min 1 (1 / 20 + 1 / 10 : ℚ) ∧
  claim.coverageLower = 1 - claim.riskUpper ∧ claim.effectiveUnits = 2

instance (claim : Claim) : Decidable (Valid claim) := by
  unfold Valid
  infer_instance

/-- Semantic acceptance includes the recomputed risk/coverage result, not just
syntactic decoding. This is the rejection entry point for hostile mutations. -/
def decodeValidPacket (value : Value) : Option Claim := do
  let claim ← decodePacket value
  if Valid claim then some claim else none

def Claim.coverage (claim : Claim) : Prop :=
  (claim.coverageLower : ℝ) ≤ UniformUnit.law.real (siteABad ∪ siteBBad)ᶜ

abbrev decodeBytes := @Fields.decodeBytes

theorem decodeBytes_sound {α : Type} {decode : Value → Option α}
    {bytes limits result} (accepted : decodeBytes decode bytes limits = some result) :
    ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decode value = some result := Fields.decodeBytes_sound accepted

/-- Byte-indexed meaning exposes strict grammar/resource acceptance, complete
record decoding, exact claim correspondence and native arithmetic validity. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : Claim) : Prop :=
  ∃ source parameters,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket source = some parameters ∧ parameters = requested ∧ Valid parameters

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : Claim) where
  parameters : Claim
  packet_decoded : decodeBytes decodePacket packet limits = some parameters
  exact_claim : parameters = requested
  valid : Valid parameters

theorem OriginalCertificate.source_meaning {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound certificate.packet_decoded
  exact ⟨source, certificate.parameters, grammar, resources, decoded,
    certificate.exact_claim, certificate.valid⟩

theorem meaning_exact_result {packet limits requested}
    (meaning : Meaning packet limits requested) :
    requested.riskUpper = 3 / 20 ∧ requested.coverageLower = 17 / 20 ∧
      requested.effectiveUnits = 2 := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  obtain ⟨risk, coverage, units⟩ := valid
  rw [← exactClaim]
  exact ⟨by rw [risk]; norm_num, by rw [coverage, risk]; norm_num, units⟩

theorem meaning_coverage {packet limits requested}
    (meaning : Meaning packet limits requested) : requested.coverage := by
  obtain ⟨_, parameters, _, _, _, exactClaim, valid⟩ := meaning
  rw [← exactClaim]
  change (parameters.coverageLower : ℝ) ≤ UniformUnit.law.real (siteABad ∪ siteBBad)ᶜ
  rw [valid.2.1, valid.1]
  norm_num
  simpa only [Set.compl_union] using coverage_complement

theorem OriginalCertificate.sound {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    Meaning packet limits requested ∧ requested.coverage :=
  ⟨certificate.source_meaning, meaning_coverage certificate.source_meaning⟩

theorem OriginalCertificate.exact_result {packet limits requested}
    (certificate : OriginalCertificate packet limits requested) :
    requested.riskUpper = 3 / 20 ∧ requested.coverageLower = 17 / 20 ∧
      requested.effectiveUnits = 2 := meaning_exact_result certificate.source_meaning

#print axioms decodeBytes_sound
#print axioms OriginalCertificate.source_meaning
#print axioms meaning_exact_result
#print axioms meaning_coverage
#print axioms OriginalCertificate.sound
#print axioms OriginalCertificate.exact_result
end SciCert.Statistics.ProxyDependenceSource
