import ClaimSyntax

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects

structure TargetData where
  identifier : String
  unit : Dimension
  domain : String
  description : Graph.Attachment
def targetValue (t : TargetData) : Json := .object [
  ("description",Graph.attachmentValue t.description),("domain_id",.string t.domain),
  ("identifier",.string t.identifier),("unit",dimensionValue t.unit)]
def TargetValid (t : TargetData) : Prop :=
  Graph.identifier t.identifier = true ∧ Graph.identifier t.domain = true ∧ Graph.AttachmentValid t.description
instance (t : TargetData) : Decidable (TargetValid t) := by unfold TargetValid; infer_instance
def extractTarget : Json → Option TargetData
  | .object [("description",description),("domain_id",.string domain),("identifier",.string identifier),("unit",unit)] => do
    let description ← Graph.decodeAttachment description
    let unit ← decodeDimension unit
    some ⟨identifier,unit,domain,description⟩
  | _ => none
def decodeTarget := Graph.checkedDecode extractTarget targetValue TargetValid
theorem decodeTarget_source {input t} (h : decodeTarget input = some t) : input = targetValue t ∧ TargetValid t :=
  Graph.checkedDecode_sound h
theorem decodeTarget_complete (t : TargetData) (valid : TargetValid t) : decodeTarget (targetValue t) = some t := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((Graph.decodeAttachment (Graph.attachmentValue t.description)).bind _) = some t
  rw [Graph.decodeAttachment_complete t.description valid.2.2]
  change ((decodeDimension (dimensionValue t.unit)).bind _) = some t
  rw [decodeDimension_complete]
  rfl
def targetCodec : Codec TargetData := ⟨targetValue,TargetValid,decodeTarget,decodeTarget_source,decodeTarget_complete⟩

structure EventData where
  experiment : TypedRef "experiment"
  parameterScope : TypedRef "statement"
  predicate : TypedRef "statement"
def eventValue (e : EventData) : Json := .object [
  ("conditioning",.string "unconditional"),("experiment",refJson e.experiment),
  ("parameter_scope",refJson e.parameterScope),("predicate",refJson e.predicate)]
def extractEvent : Json → Option EventData
  | .object [("conditioning",.string "unconditional"),("experiment",experiment),
      ("parameter_scope",scope),("predicate",predicate)] => do
    let experiment ← decodeTypedRef "experiment" experiment
    let scope ← decodeTypedRef "statement" scope
    let predicate ← decodeTypedRef "statement" predicate
    some ⟨experiment,scope,predicate⟩
  | _ => none
def decodeEvent := Graph.checkedDecode extractEvent eventValue (fun _ => True)
theorem decodeEvent_source {input e} (h : decodeEvent input = some e) : input = eventValue e ∧ True := Graph.checkedDecode_sound h
theorem decodeEvent_complete (e : EventData) (_ : True) : decodeEvent (eventValue e) = some e := by
  apply Graph.checkedDecode_complete _ rfl True.intro
  change ((decodeTypedRef "experiment" (refJson e.experiment)).bind _) = some e
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "statement" (refJson e.parameterScope)).bind _) = some e
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "statement" (refJson e.predicate)).bind _) = some e
  rw [decodeTypedRef_complete]
  rfl
def eventCodec : Codec EventData := ⟨eventValue,(fun _ => True),decodeEvent,decodeEvent_source,decodeEvent_complete⟩

def rules : List String := ["assume/v1","cut/v1","spd-gershgorin/v1","linear-residual/v1","coordinate-qoi/v1",
  "bernoulli-enclosure/v1","exp-lower/v1","bounded-mean/v1","coverage-event/v1","event-union/v1",
  "event-implication/v1","physical-transport/v1","false-accept/v1","nonempty-bernoulli/v1"]

structure CertificateHeader where
  rule : String
  environment : TypedRef "environment"
  premises : List (TypedRef "certificate")
  conclusion : TypedRef "statement"
  witness : Json
def certificateValue (c : CertificateHeader) : Json := .object [
  ("conclusion",refJson c.conclusion),("environment",refJson c.environment),
  ("premises",.array (c.premises.map refJson)),("rule",.string c.rule),("witness",c.witness)]
def HeaderValid (c : CertificateHeader) : Prop := c.rule ∈ rules ∧ Graph.isObject c.witness = true
instance (c : CertificateHeader) : Decidable (HeaderValid c) := by unfold HeaderValid; infer_instance
def extractCertificate : Json → Option CertificateHeader
  | .object [("conclusion",conclusion),("environment",environment),("premises",.array premises),
      ("rule",.string rule),("witness",witness)] => do
    let conclusion ← decodeTypedRef "statement" conclusion
    let environment ← decodeTypedRef "environment" environment
    let premises ← premises.mapM (decodeTypedRef "certificate")
    some ⟨rule,environment,premises,conclusion,witness⟩
  | _ => none
def decodeCertificate := Graph.checkedDecode extractCertificate certificateValue HeaderValid
theorem decodeCertificate_source {input c} (h : decodeCertificate input = some c) :
    input = certificateValue c ∧ HeaderValid c := Graph.checkedDecode_sound h
theorem typedRefs_complete {kind} (refs : List (TypedRef kind)) :
    (refs.map refJson).mapM (decodeTypedRef kind) = some refs := by
  induction refs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,List.mapM_cons,decodeTypedRef_complete,ih]; rfl
theorem decodeCertificate_complete (c : CertificateHeader) (valid : HeaderValid c) :
    decodeCertificate (certificateValue c) = some c := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "statement" (refJson c.conclusion)).bind _) = some c
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "environment" (refJson c.environment)).bind _) = some c
  rw [decodeTypedRef_complete]
  change (((c.premises.map refJson).mapM (decodeTypedRef "certificate")).bind _) = some c
  rw [typedRefs_complete]
  rfl
/- Header interpretation supplies references to a predicate; it is NOT a
   certificate verifier. Witness schemas and premise proofs are checked later. -/
def certificateHeaderCodec : Codec CertificateHeader :=
  ⟨certificateValue,HeaderValid,decodeCertificate,decodeCertificate_source,decodeCertificate_complete⟩

#print axioms decodeTarget_source
#print axioms decodeTarget_complete
#print axioms decodeEvent_source
#print axioms decodeEvent_complete
#print axioms decodeCertificate_source
#print axioms decodeCertificate_complete
#print axioms typedRefs_complete
end SciCert.Scientific.Claims
