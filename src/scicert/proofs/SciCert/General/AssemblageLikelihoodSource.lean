import SciCert.Wire.Fields

/-! Original-byte replay for one bounded calibrated joint-assemblage observation.
Two taxa, one observation and two fixed history distributions are admitted.
Lean sums every compatible preservation/recovery/classification path, evaluates
its two-endmember calibrated mixture and computes the two-history posterior.
Unknown observations coarsen a call; unreported is an explicit outcome. Reference
calibration, chronology integration, source authentication and empirical adequacy
remain outside this mathematical replay boundary. -/
namespace SciCert.General.AssemblageLikelihoodSource
open SciCert.Wire
open SciCert.Wire.Fields

abbrev rational? := Fields.rational? 256

inductive Call where
  | positive | negative | unreported | unknown
  deriving DecidableEq

structure TaphonomicPath where
  preserved : Nat
  recovered : Nat
  calls : List Call
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Assemblage where
  truth : Nat
  paths : List TaphonomicPath
  deriving DecidableEq

structure Assay where
  taxa : List String
  sources : List String
  assemblages : List Assemblage
  deriving DecidableEq

structure Calibration where
  plan : String
  register : String
  lower : ℚ
  upper : ℚ
  referenceFamilies : List String
  deriving DecidableEq

structure Observation where
  source : String
  genealogy : String
  sample : String
  family : String
  event : String
  calls : List Call
  deriving DecidableEq

structure Atom where
  truth : Nat
  probability : ℚ
  deriving DecidableEq

structure History where
  id : String
  prior : ℚ
  distribution : List Atom
  deriving DecidableEq

structure Packet where
  assay : Assay
  historySource : String
  observation : Observation
  target : History
  alternative : History
  sharedFraction : ℚ
  calibration : Calibration
  deriving DecidableEq

structure ObservationResult where
  sample : String
  family : String
  event : String
  calls : List Call
  deriving DecidableEq

structure HistoryResult where
  id : String
  prior : ℚ
  likelihood : ℚ
  unnormalizedMass : ℚ
  posterior : ℚ
  deriving DecidableEq

structure ReplayResult where
  taxa : List String
  observation : ObservationResult
  sharedFraction : ℚ
  conditioningMass : ℚ
  histories : List HistoryResult
  deriving DecidableEq

def string? : Value → Option String
  | .string value => some value
  | _ => none

def identifier? (value : Value) : Option String := do
  let text ← string? value
  if text.isEmpty || 128 < text.toList.length then none else some text

def digest? (value : Value) : Option String := do
  let text ← string? value
  if text.toList.take 7 == ['s','h','a','2','5','6',':'] && text.toList.length == 71 &&
      (text.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) then
    some text
  else none

def probability? (value : Value) : Option ℚ := do
  let q ← rational? value
  if 0 ≤ q ∧ q ≤ 1 then some q else none

def decodeCall (allowUnknown : Bool) : Value → Option Call
  | .string "positive" => some .positive
  | .string "negative" => some .negative
  | .string "unreported" => some .unreported
  | .string "unknown" => if allowUnknown then some .unknown else none
  | _ => none

def mask? (taxa : List String) (value : Value) : Option Nat := do
  let names ← array? identifier? value
  if names.Nodup ∧ names.all (fun name => taxa.contains name) then
    some (names.foldl (fun mask name => mask + 2 ^ taxa.idxOf name) 0)
  else none

def decodeCallField (fields : List (String × Value)) (allowUnknown : Bool)
    (taxon : String) : Option Call := do
  decodeCall allowUnknown (← field? fields taxon)

def decodeCalls (taxa : List String) (allowUnknown : Bool) (value : Value) : Option (List Call) := do
  let fields ← object? taxa value
  taxa.mapM (decodeCallField fields allowUnknown)

def decodePath (taxa : List String) (truth : Nat) (value : Value) : Option TaphonomicPath := do
  let fields ← object? ["preserved", "recovered", "calls", "weights"] value
  let preserved ← mask? taxa (← field? fields "preserved")
  let recovered ← mask? taxa (← field? fields "recovered")
  let calls ← decodeCalls taxa false (← field? fields "calls")
  let weights ← array? probability? (← field? fields "weights")
  match weights with
  | [lower, upper] =>
    if (preserved &&& truth) = preserved ∧ (recovered &&& preserved) = recovered then
      some ⟨preserved, recovered, calls, lower, upper⟩
    else none
  | _ => none

def pathMass (paths : List TaphonomicPath) (side : Bool) : ℚ :=
  paths.foldl (fun total path => total + if side then path.upper else path.lower) 0

def decodeAssemblage (taxa : List String) (value : Value) : Option Assemblage := do
  let fields ← object? ["true_taxa", "paths"] value
  let truth ← mask? taxa (← field? fields "true_taxa")
  let paths ← array? (decodePath taxa truth) (← field? fields "paths")
  if 0 < paths.length ∧ paths.length ≤ 8 ∧ paths.Nodup ∧
      pathMass paths false = 1 ∧ pathMass paths true = 1 then
    some ⟨truth, paths⟩
  else none

def decodeMethods (value : Value) : Option (List String) := do
  let fields ← object? ["reference", "taphonomy", "classification"] value
  let reference ← digest? (← field? fields "reference")
  let taphonomy ← digest? (← field? fields "taphonomy")
  let classification ← digest? (← field? fields "classification")
  some [reference, taphonomy, classification]

def decodeAssay (value : Value) : Option Assay := do
  let fields ← object? ["format", "taxa", "regime", "reference_stage", "opportunity",
    "methods", "endmembers", "assemblages"] value
  literal? "scicert-joint-fossil-assemblage-assay/1" (← field? fields "format")
  let taxa ← array? identifier? (← field? fields "taxa")
  match taxa with
  | [first, second] =>
    if first = second then none else do
      let _ ← identifier? (← field? fields "regime")
      literal? "before-transport-and-preservation" (← field? fields "reference_stage")
      let opportunity ← digest? (← field? fields "opportunity")
      let methods ← decodeMethods (← field? fields "methods")
      let endmembers ← array? identifier? (← field? fields "endmembers")
      match endmembers with
      | [left, right] =>
        if left = right then none else do
          let assemblages ← array? (decodeAssemblage taxa) (← field? fields "assemblages")
          let sources := opportunity :: methods
          if 0 < assemblages.length ∧ assemblages.length ≤ 4 ∧
              (assemblages.map Assemblage.truth).Nodup ∧ sources.Nodup ∧
              assemblages.any (fun row => row.truth = 0) &&
              taxa.all (fun taxon => assemblages.any (fun row =>
                row.truth &&& 2 ^ taxa.idxOf taxon != 0)) then
            some ⟨taxa, sources, assemblages⟩
          else none
      | _ => none
  | _ => none

def decodeCalibration (value : Value) : Option Calibration := do
  let fields ← object? ["plan", "register", "mixture_interval", "reference_families"] value
  let plan ← digest? (← field? fields "plan")
  let register ← digest? (← field? fields "register")
  let interval ← array? probability? (← field? fields "mixture_interval")
  let families ← array? identifier? (← field? fields "reference_families")
  match interval with
  | [lower, upper] =>
    if lower ≤ upper ∧ families.Nodup then some ⟨plan, register, lower, upper, families⟩ else none
  | _ => none

def decodeObservation (taxa : List String) (value : Value) : Option Observation := do
  let fields ← object? ["source", "genealogy", "sample", "family", "event", "calls"] value
  some ⟨← digest? (← field? fields "source"), ← digest? (← field? fields "genealogy"),
    ← identifier? (← field? fields "sample"), ← identifier? (← field? fields "family"),
    ← identifier? (← field? fields "event"), ← decodeCalls taxa true (← field? fields "calls")⟩

def decodeAtom (assay : Assay) (value : Value) : Option Atom := do
  let fields ← object? ["true_taxa", "probability"] value
  let truth ← mask? assay.taxa (← field? fields "true_taxa")
  if assay.assemblages.any (fun row => row.truth = truth) then
    some ⟨truth, ← probability? (← field? fields "probability")⟩
  else none

def decodeHistory (assay : Assay) (value : Value) : Option History := do
  let fields ← object? ["id", "prior", "distribution"] value
  let id ← identifier? (← field? fields "id")
  let prior ← probability? (← field? fields "prior")
  let distribution ← array? (decodeAtom assay) (← field? fields "distribution")
  if 0 < distribution.length ∧ distribution.length ≤ 4 ∧
      (distribution.map Atom.truth).Nodup ∧
      distribution.foldl (fun total atom => total + atom.probability) 0 = 1 then
    some ⟨id, prior, distribution⟩
  else none

def decodePacket (value : Value) : Option Packet := do
  let fields ← object? ["format", "assay", "history_source", "observation", "histories",
    "shared_fraction", "calibration"] value
  literal? "scicert-joint-assemblage-likelihood/0.1" (← field? fields "format")
  let assay ← decodeAssay (← field? fields "assay")
  let observation ← decodeObservation assay.taxa (← field? fields "observation")
  match ← field? fields "histories" with
  | .array [target, alternative] =>
    some ⟨assay, ← digest? (← field? fields "history_source"), observation,
      ← decodeHistory assay target, ← decodeHistory assay alternative,
      ← probability? (← field? fields "shared_fraction"),
      ← decodeCalibration (← field? fields "calibration")⟩
  | _ => none

def callsMatch : List Call → List Call → Bool
  | [], [] => true
  | actual :: actualRest, observed :: observedRest =>
    (match observed with
     | .unknown => true
     | _ => decide (actual = observed)) && callsMatch actualRest observedRest
  | _, _ => false

def TaphonomicPath.probability (path : TaphonomicPath) (fraction : ℚ) : ℚ :=
  path.lower + (path.upper - path.lower) * fraction

def assemblageLikelihood (assemblage : Assemblage) (observed : List Call) (fraction : ℚ) : ℚ :=
  assemblage.paths.foldl (fun total path =>
    if callsMatch path.calls observed then total + path.probability fraction else total) 0

def historyLikelihood (assay : Assay) (observed : List Call) (fraction : ℚ)
    (history : History) : ℚ :=
  history.distribution.foldl (fun total atom =>
    match assay.assemblages.find? (fun row => row.truth == atom.truth) with
    | none => total
    | some assemblage => total + atom.probability * assemblageLikelihood assemblage observed fraction) 0

def historyMass (assay : Assay) (observed : List Call) (fraction : ℚ) (history : History) : ℚ :=
  history.prior * historyLikelihood assay observed fraction history

def conditioningMass (packet : Packet) : ℚ :=
  historyMass packet.assay packet.observation.calls packet.sharedFraction packet.target +
    historyMass packet.assay packet.observation.calls packet.sharedFraction packet.alternative

def Packet.Valid (packet : Packet) : Prop :=
  (packet.assay.sources ++ [packet.historySource, packet.observation.source,
    packet.observation.genealogy, packet.calibration.plan, packet.calibration.register]).Nodup ∧
  !packet.calibration.referenceFamilies.contains packet.observation.family ∧
  packet.target.id ≠ packet.alternative.id ∧
  packet.target.prior + packet.alternative.prior = 1 ∧
  packet.calibration.lower ≤ packet.sharedFraction ∧
  packet.sharedFraction ≤ packet.calibration.upper ∧
  0 < conditioningMass packet

instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance

def decodeValidPacket (value : Value) : Option Packet :=
  match decodePacket value with
  | none => none
  | some packet => if packet.Valid then some packet else none

def historyResult (assay : Assay) (observed : List Call) (fraction : ℚ) (total : ℚ)
    (history : History) : HistoryResult :=
  let likelihood := historyLikelihood assay observed fraction history
  let mass := history.prior * likelihood
  ⟨history.id, history.prior, likelihood, mass, mass / total⟩

def replayResult (packet : Packet) : ReplayResult :=
  let total := conditioningMass packet
  ⟨packet.assay.taxa,
    ⟨packet.observation.sample, packet.observation.family, packet.observation.event,
      packet.observation.calls⟩,
    packet.sharedFraction, total,
    [historyResult packet.assay packet.observation.calls packet.sharedFraction total packet.target,
      historyResult packet.assay packet.observation.calls packet.sharedFraction total packet.alternative]⟩

def decodeReplay (value : Value) : Option ReplayResult := do
  let packet ← decodeValidPacket value
  some (replayResult packet)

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
    (accepted : decodeValidPacket value = some packet) : packet.Valid := by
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
    (accepted : decodeBytes decodeValidPacket bytes limits = some packet) : packet.Valid := by
  obtain ⟨source, _, _, decoded⟩ := decodeBytes_sound accepted
  exact decodeValidPacket_identity decoded

/-- Byte-indexed meaning retains strict grammar/resource acceptance and the full
native likelihood/posterior replay, not a source digest or host expected value. -/
def Meaning (packet : List UInt8) (limits : Limits) (requested : ReplayResult) : Prop :=
  ∃ source, Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodeReplay source = some requested

theorem decodeReplay_sound {packet limits requested}
    (accepted : decodeBytes decodeReplay packet limits = some requested) :
    Meaning packet limits requested := by
  obtain ⟨source, grammar, resources, decoded⟩ := decodeBytes_sound accepted
  exact ⟨source, grammar, resources, decoded⟩

structure OriginalCertificate (packet : List UInt8) (limits : Limits)
    (requested : ReplayResult) where
  result : ReplayResult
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
end SciCert.General.AssemblageLikelihoodSource
