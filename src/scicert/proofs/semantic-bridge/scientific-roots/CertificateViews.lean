import RootObjects
import Mathlib.Data.List.Dedup

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

def canonicalRefs {kind} (refs : List (TypedRef kind)) : List (TypedRef kind) :=
  refs.dedup.mergeSort (fun a b => decide (a.raw.digest ≤ b.raw.digest))

def witnessPremises (entries : List Graph.Entry) : RuleWitness → Option (List (TypedRef "certificate"))
  | .assume _ | .stability _ _ | .exponential _ _ _ | .nonempty _ _ => some []
  | .cut _ replacement source => some (canonicalRefs [source,replacement])
  | .residual _ _ _ _ stability => some [stability]
  | .coordinate _ _ _ _ bound | .enclosure _ _ _ bound => some [bound]
  | .mean _ enclosure _ tail => some (canonicalRefs [enclosure,tail])
  | .coverageEvent coverage _ | .physical coverage _ _ _ | .falseAcceptance coverage _ => some [coverage]
  | .eventUnion atoms => do
    let bounds ← atoms.mapM (fun r => do
      let atom ← resolveObject entries "risk-atom" riskAtomCodec r
      some atom.payload.value.bound)
    some (canonicalRefs bounds)
  | .eventImplication _ implication source => do
    let atom ← resolveObject entries "risk-atom" riskAtomCodec source
    some (canonicalRefs [atom.payload.value.bound,implication])

def witnessAssumptions : RuleWitness → List (TypedRef "assumption")
  | .assume a => [a]
  | .physical _ a _ _ => [a]
  | _ => []
def isCut : RuleWitness → Bool | .cut .. => true | _ => false

def preferredRisk (first second : RiskAtomData) : Bool := decide
  (first.failure.value < second.failure.value ∨
    (first.failure.value = second.failure.value ∧ first.bound.raw.digest ≤ second.bound.raw.digest))
def insertRisk (chosen : List RiskAtomData) (candidate : RiskAtomData) : List RiskAtomData :=
  match chosen.find? (fun a => a.event == candidate.event) with
  | none => candidate::chosen
  | some previous => if preferredRisk previous candidate then chosen
      else candidate::chosen.filter (fun a => a.event != candidate.event)

/- Every declared bound is validated. Only the deterministic minimum bound for
   each event is needed by the union proof and therefore contributes hypotheses. -/
def witnessActivePremises (entries : List Graph.Entry) (witness : RuleWitness) : Option (List (TypedRef "certificate")) :=
  match witness with
  | .eventUnion atoms => do
    let values ← atoms.mapM (fun r => do
      let atom ← resolveObject entries "risk-atom" riskAtomCodec r
      some atom.payload.value)
    some (canonicalRefs ((values.foldl insertRisk []).map (fun a => a.bound)))
  | _ => witnessPremises entries witness

/- Approval is supplied by the verifier host, never extracted from a bundle.
   The matching theorem binds bytes to this approval; it does not establish that
   the host actually ran that environment or replace its installation receipt. -/
def SupportedEnvironment (e : EnvironmentData) : Prop :=
  e.leanCommit = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" ∧
  e.mathlibCommit = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7" ∧
  e.profile = "spd-bernoulli-mean/v1" ∧
  e.dependencyLock.digest = "sha256:d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8" ∧
  e.dependencyLock.bytes = 2786 ∧ e.axioms.length = 3 ∧ e.axioms.Nodup ∧
  ∀ name ∈ e.axioms,name ∈ ["propext","Classical.choice","Quot.sound"]
instance (e : EnvironmentData) : Decidable (SupportedEnvironment e) := by unfold SupportedEnvironment; infer_instance
structure EnvironmentApproval where
  approved : EnvironmentData
  valid : EnvironmentValid approved
  supported : SupportedEnvironment approved

def approvedEnvironment (approval : EnvironmentApproval) (e : EnvironmentData) : Prop :=
  environmentValue e = environmentValue approval.approved
instance (approval : EnvironmentApproval) (e : EnvironmentData) : Decidable (approvedEnvironment approval e) := by
  unfold approvedEnvironment; infer_instance

structure CertificateView (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") where
  header : BoundObject entries "certificate" certificateHeaderCodec reference
  witness : RuleWitness
  witnessSource : header.payload.value.witness = witnessValue witness
  witnessValid : WitnessValid witness
  rule : witnessRule witness = header.payload.value.rule
  environment : BoundObject entries "environment" environmentCodec header.payload.value.environment
  approved : approvedEnvironment approval environment.payload.value
  premises : witnessPremises entries witness = some header.payload.value.premises
  active : List (TypedRef "certificate")
  activeSource : witnessActivePremises entries witness = some active
  activeDeclared : ∀ r ∈ active,r ∈ header.payload.value.premises
  conclusion : TypedStatement entries header.payload.value.conclusion

def readCertificate (fuel : Nat) (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") : Option (CertificateView entries approval reference) := do
  let header ← resolveObject entries "certificate" certificateHeaderCodec reference
  match decoded : decodeWitness header.payload.value.rule header.payload.value.witness with
  | none => none
  | some witness => do
    let environment ← resolveObject entries "environment" environmentCodec header.payload.value.environment
    if approved : approvedEnvironment approval environment.payload.value then
      match used : witnessPremises entries witness with
      | none => none
      | some premises =>
        if same : premises = header.payload.value.premises then
          match activeSource : witnessActivePremises entries witness with
          | none => none
          | some active =>
            if activeDeclared : ∀ r ∈ active,r ∈ header.payload.value.premises then
              let conclusion ← elaborateStatement fuel entries header.payload.value.conclusion
              let facts := decodeWitness_source decoded
              some ⟨header,witness,facts.1,facts.2.1,facts.2.2,environment,approved,used.trans (congrArg some same),
                active,activeSource,activeDeclared,conclusion⟩
            else none
        else none
    else none

noncomputable def certificateClaim {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") (world : World) : Prop :=
  ∃ view : CertificateView entries approval reference,statementMeaning unique view.conclusion world

theorem certificateMeaning_coherent {entries approval reference} (unique : Graph.UniqueEntries entries)
    (world : World) (first second : CertificateView entries approval reference) :
    statementMeaning unique first.conclusion world ↔ statementMeaning unique second.conclusion world := by
  rcases first with ⟨fh,fw,fs,fv,fr,fe,fa,fp,fd,fx,fy,fc⟩
  rcases second with ⟨sh,sw,ss,sv,sr,se,sa,sp,sd,sx,sy,sc⟩
  have headers := boundObject_unique unique fh sh
  subst sh
  exact statementMeaning_coherent unique world fc sc

theorem certificateClaim_view {entries approval reference} (unique : Graph.UniqueEntries entries)
    (world : World) (view : CertificateView entries approval reference) :
    certificateClaim unique approval reference world ↔ statementMeaning unique view.conclusion world := by
  constructor
  · rintro ⟨other,proof⟩
    exact (certificateMeaning_coherent unique world other view).mp proof
  · intro proof; exact ⟨view,proof⟩

theorem statementMeaning_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedStatement entries firstRef) (second : TypedStatement entries secondRef)
    (same : firstRef = secondRef) : statementMeaning unique first world ↔ statementMeaning unique second world := by
  subst secondRef
  exact statementMeaning_coherent unique world first second

#print axioms certificateMeaning_coherent
#print axioms certificateClaim_view
#print axioms statementMeaning_refs_equal
end SciCert.Scientific.Roots
