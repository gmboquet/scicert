import RuleWitnesses
import PropositionCoherence

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

structure AssumptionData where
  statement : TypedRef "statement"
  category : String
  scope : Graph.Ref
  evidenceRequired : Bool

def assumptionValue (a : AssumptionData) : Json := .object [
  ("category",.string a.category),("evidence_required",.bool a.evidenceRequired),
  ("scope",Graph.refValue a.scope),("statement",refJson a.statement)]
def AssumptionValid (a : AssumptionData) : Prop :=
  a.category ∈ ["mathematical","physical","sampling","process"] ∧ Graph.RefValid a.scope
instance (a : AssumptionData) : Decidable (AssumptionValid a) := by unfold AssumptionValid; infer_instance
def extractAssumption : Json → Option AssumptionData
  | .object [("category",.string category),("evidence_required",.bool required),("scope",scope),("statement",statement)] => do
    let scope ← Graph.decodeRef scope
    let statement ← decodeTypedRef "statement" statement
    some ⟨statement,category,scope,required⟩
  | _ => none
def decodeAssumption := Graph.checkedDecode extractAssumption assumptionValue AssumptionValid
theorem decodeAssumption_source {input a} (h : decodeAssumption input = some a) :
    input = assumptionValue a ∧ AssumptionValid a := Graph.checkedDecode_sound h
theorem decodeAssumption_complete (a : AssumptionData) (valid : AssumptionValid a) :
    decodeAssumption (assumptionValue a) = some a := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((Graph.decodeRef (Graph.refValue a.scope)).bind _) = some a
  rw [Graph.decodeRef_complete a.scope valid.2]
  change ((decodeTypedRef "statement" (refJson a.statement)).bind _) = some a
  rw [decodeTypedRef_complete]
  rfl
def assumptionCodec : Codec AssumptionData :=
  ⟨assumptionValue,AssumptionValid,decodeAssumption,decodeAssumption_source,decodeAssumption_complete⟩

structure RiskAtomData where
  event : TypedRef "event"
  bound : TypedRef "certificate"
  failure : RationalLiteral

def riskAtomValue (a : RiskAtomData) : Json := .object [
  ("bound_certificate",refJson a.bound),("event",refJson a.event),("failure_upper",literalValue a.failure)]
def RiskAtomValid (a : RiskAtomData) : Prop := 0 ≤ a.failure.value ∧ a.failure.value ≤ 1
instance (a : RiskAtomData) : Decidable (RiskAtomValid a) := by unfold RiskAtomValid; infer_instance
def extractRiskAtom : Json → Option RiskAtomData
  | .object [("bound_certificate",bound),("event",event),("failure_upper",failure)] => do
    let bound ← decodeTypedRef "certificate" bound
    let event ← decodeTypedRef "event" event
    let failure ← decodeLiteral failure
    some ⟨event,bound,failure⟩
  | _ => none
def decodeRiskAtom := Graph.checkedDecode extractRiskAtom riskAtomValue RiskAtomValid
theorem decodeRiskAtom_source {input a} (h : decodeRiskAtom input = some a) :
    input = riskAtomValue a ∧ RiskAtomValid a := Graph.checkedDecode_sound h
theorem decodeRiskAtom_complete (a : RiskAtomData) (valid : RiskAtomValid a) :
    decodeRiskAtom (riskAtomValue a) = some a := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "certificate" (refJson a.bound)).bind _) = some a
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "event" (refJson a.event)).bind _) = some a
  rw [decodeTypedRef_complete]
  change ((decodeLiteral (literalValue a.failure)).bind _) = some a
  rw [decodeLiteral_complete]
  rfl
def riskAtomCodec : Codec RiskAtomData :=
  ⟨riskAtomValue,RiskAtomValid,decodeRiskAtom,decodeRiskAtom_source,decodeRiskAtom_complete⟩

def stringListValue (values : List String) : Json := .array (values.map .string)
def decodeString : Json → Option String | .string s => some s | _ => none
def decodeStrings : Json → Option (List String) | .array values => values.mapM decodeString | _ => none
theorem decodeStrings_complete (values : List String) : decodeStrings (stringListValue values) = some values := by
  change (values.map Value.string).mapM decodeString = some values
  induction values with
  | nil => rfl
  | cons s rest ih => simp only [List.map_cons,List.mapM_cons,decodeString,ih]; rfl

def textValid (s : String) : Prop := s.length ≤ 8192 ∧ ∀ c ∈ s.toList,32 ≤ c.toNat ∧ c.toNat ≤ 126
instance (s : String) : Decidable (textValid s) := by unfold textValid; infer_instance
structure EnvironmentData where
  leanCommit : String
  mathlibCommit : String
  dependencyLock : Graph.Attachment
  registry : String
  checker : String
  axioms : List String
  profile : String

def environmentValue (e : EnvironmentData) : Json := .object [
  ("axiom_allowlist",stringListValue e.axioms),("checker_build",.string e.checker),
  ("dependency_lock",Graph.attachmentValue e.dependencyLock),("lean_commit",.string e.leanCommit),
  ("mathlib_commit",.string e.mathlibCommit),("profile",.string e.profile),("registry_digest",.string e.registry)]
def EnvironmentValid (e : EnvironmentData) : Prop := textValid e.leanCommit ∧ textValid e.mathlibCommit ∧
  Graph.AttachmentValid e.dependencyLock ∧ Graph.digestSyntax e.registry = true ∧ Graph.digestSyntax e.checker = true ∧
  (∀ name ∈ e.axioms,Graph.identifier name = true) ∧ Graph.identifier e.profile = true
instance (e : EnvironmentData) : Decidable (EnvironmentValid e) := by unfold EnvironmentValid; infer_instance

def extractEnvironment : Json → Option EnvironmentData
  | .object [("axiom_allowlist",axioms),("checker_build",.string checker),("dependency_lock",lock),
      ("lean_commit",.string leanCommit),("mathlib_commit",.string mathlibCommit),
      ("profile",.string profile),("registry_digest",.string registry)] => do
    let axioms ← decodeStrings axioms
    let lock ← Graph.decodeAttachment lock
    some ⟨leanCommit,mathlibCommit,lock,registry,checker,axioms,profile⟩
  | _ => none
def decodeEnvironment := Graph.checkedDecode extractEnvironment environmentValue EnvironmentValid
theorem decodeEnvironment_source {input e} (h : decodeEnvironment input = some e) :
    input = environmentValue e ∧ EnvironmentValid e := Graph.checkedDecode_sound h
theorem decodeEnvironment_complete (e : EnvironmentData) (valid : EnvironmentValid e) :
    decodeEnvironment (environmentValue e) = some e := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeStrings (stringListValue e.axioms)).bind _) = some e
  rw [decodeStrings_complete]
  change ((Graph.decodeAttachment (Graph.attachmentValue e.dependencyLock)).bind _) = some e
  rw [Graph.decodeAttachment_complete e.dependencyLock valid.2.2.1]
  rfl
def environmentCodec : Codec EnvironmentData :=
  ⟨environmentValue,EnvironmentValid,decodeEnvironment,decodeEnvironment_source,decodeEnvironment_complete⟩

structure AssumptionView (entries : List Graph.Entry) (reference : TypedRef "assumption") where
  object : BoundObject entries "assumption" assumptionCodec reference
  statement : TypedStatement entries object.payload.value.statement

def readAssumption (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "assumption") :
    Option (AssumptionView entries reference) := do
  let object ← resolveObject entries "assumption" assumptionCodec reference
  let statement ← elaborateStatement fuel entries object.payload.value.statement
  some ⟨object,statement⟩

/- Structural source decoding is deliberately separate from authority admission.
   A category label is not a proof of evidence, sampling origin or physical truth. -/
theorem assumptionMeaning_coherent {entries reference} (unique : Graph.UniqueEntries entries)
    (world : World) (first second : AssumptionView entries reference) :
    statementMeaning unique first.statement world ↔ statementMeaning unique second.statement world := by
  rcases first with ⟨fo,fs⟩
  rcases second with ⟨so,ss⟩
  have objects := boundObject_unique unique fo so
  subst so
  exact statementMeaning_coherent unique world fs ss

#print axioms decodeAssumption_source
#print axioms decodeAssumption_complete
#print axioms decodeRiskAtom_source
#print axioms decodeRiskAtom_complete
#print axioms decodeStrings_complete
#print axioms decodeEnvironment_source
#print axioms decodeEnvironment_complete
#print axioms assumptionMeaning_coherent
end SciCert.Scientific.Roots
