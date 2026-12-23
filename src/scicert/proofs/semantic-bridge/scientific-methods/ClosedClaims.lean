import ProofConstruction

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots

noncomputable def formulaMeaning {entries Γ input} (unique : Graph.UniqueEntries entries) (world : World)
    (proposition : TypedProposition entries Γ input) : Prop :=
  ∀ ρ : Env realModel Γ,propositionMeaning unique world proposition ρ

def transportProposition {entries Γ Δ input} (proposition : TypedProposition entries Γ input)
    (same : Γ = Δ) : TypedProposition entries Δ input := same ▸ proposition

theorem transportProposition_meaning {entries Γ Δ input} (unique : Graph.UniqueEntries entries) (world : World)
    (proposition : TypedProposition entries Γ input) (same : Γ = Δ) :
    formulaMeaning unique world proposition ↔ formulaMeaning unique world (transportProposition proposition same) := by
  subst Δ
  rfl

theorem closedFormula_empty {entries input} (unique : Graph.UniqueEntries entries) (world : World)
    (proposition : TypedProposition entries [] input) :
    formulaMeaning unique world proposition ↔ propositionMeaning unique world proposition (Guards.emptyEnv realModel) := by
  constructor
  · intro proof; exact proof (Guards.emptyEnv realModel)
  · intro proof ρ
    have same := Guards.emptyEnv_unique realModel ρ
    simpa only [same] using proof

/- Scientific rule conclusions are closed statements. This view proves that
   closing the context transports the actual source meaning; it does not assume
   that a theorem at one chosen open environment holds for all environments. -/
structure ClosedClaim (entries : List Graph.Entry) (reference : TypedRef "statement") where
  source : TypedStatement entries reference
  context : source.source.data.context = []
  proposition : TypedProposition entries [] (propositionValue source.source.data.proposition)
  meaning : ∀ unique world,statementMeaning unique source world ↔
    propositionMeaning unique world proposition (Guards.emptyEnv realModel)

def closeStatement {entries reference} (statement : TypedStatement entries reference) :
    Option (ClosedClaim entries reference) :=
  if context : statement.source.data.context = [] then
    let proposition := transportProposition statement.proposition context
    some ⟨statement,context,proposition,by
      intro unique world
      exact (transportProposition_meaning unique world statement.proposition context).trans
        (closedFormula_empty unique world proposition)⟩
  else none

def coreView {entries Γ input} : (proposition : TypedProposition entries Γ input) →
    Option {atom : CoreAtom entries Γ input // proposition = .core atom}
  | .core atom => some ⟨atom,rfl⟩
  | _ => none

structure CoreClaim (entries : List Graph.Entry) (reference : TypedRef "statement") where
  closed : ClosedClaim entries reference
  atom : CoreAtom entries [] (propositionValue closed.source.source.data.proposition)
  source : closed.proposition = .core atom

def describeCore {entries reference} (statement : TypedStatement entries reference) :
    Option (CoreClaim entries reference) := do
  let closed ← closeStatement statement
  let atom ← coreView closed.proposition
  some ⟨closed,atom.val,atom.property⟩

theorem coreClaim_meaning {entries reference} (unique : Graph.UniqueEntries entries) (world : World)
    (claim : CoreClaim entries reference) :
    statementMeaning unique claim.closed.source world ↔ coreMeaning unique world (Guards.emptyEnv realModel) claim.atom := by
  have same := claim.closed.meaning unique world
  simpa only [claim.source,propositionMeaning] using same

structure CoreCertificate (entries : List Graph.Entry) (approval : EnvironmentApproval) (reference : TypedRef "certificate") where
  view : CertificateView entries approval reference
  claim : CoreClaim entries view.header.payload.value.conclusion

def readCoreCertificate (fuel : Nat) (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") : Option (CoreCertificate entries approval reference) := do
  let view ← readCertificate fuel entries approval reference
  let claim ← describeCore view.conclusion
  some ⟨view,claim⟩

theorem coreCertificate_meaning {entries approval reference} (unique : Graph.UniqueEntries entries) (world : World)
    (certificate : CoreCertificate entries approval reference) :
    certificateClaim unique approval reference world ↔
    coreMeaning unique world (Guards.emptyEnv realModel) certificate.claim.atom :=
  (certificateClaim_view unique world certificate.view).trans
    ((statementMeaning_coherent unique world certificate.view.conclusion certificate.claim.closed.source).trans
      (coreClaim_meaning unique world certificate.claim))

theorem coreCertificate_premise {entries approval reference} (unique : Graph.UniqueEntries entries) (world : World)
    (certificate : CoreCertificate entries approval reference) (references : List (TypedRef "certificate"))
    (member : reference ∈ references) (premises : PremisesHold unique approval references world) :
    coreMeaning unique world (Guards.emptyEnv realModel) certificate.claim.atom :=
  (coreCertificate_meaning unique world certificate).mp (premises reference member)

structure ClosedCertificate (entries : List Graph.Entry) (approval : EnvironmentApproval) (reference : TypedRef "certificate") where
  view : CertificateView entries approval reference
  claim : ClosedClaim entries view.header.payload.value.conclusion

def readClosedCertificate (fuel : Nat) (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") : Option (ClosedCertificate entries approval reference) := do
  let view ← readCertificate fuel entries approval reference
  let claim ← closeStatement view.conclusion
  some ⟨view,claim⟩

theorem closedCertificate_premise {entries approval reference} (unique : Graph.UniqueEntries entries) (world : World)
    (certificate : ClosedCertificate entries approval reference) (references : List (TypedRef "certificate"))
    (member : reference ∈ references) (premises : PremisesHold unique approval references world) :
    propositionMeaning unique world certificate.claim.proposition (Guards.emptyEnv realModel) := by
  have actual := (certificateClaim_view unique world certificate.view).mp (premises reference member)
  have source := (statementMeaning_coherent unique world certificate.view.conclusion certificate.claim.source).mp actual
  exact (certificate.claim.meaning unique world).mp source

def liftCoreRule {entries approval reference} (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (claim : CoreClaim entries view.header.payload.value.conclusion)
    (proof : ∀ world,AssumptionsHold unique (witnessAssumptions view.witness) world →
      PremisesHold unique approval view.active world → coreMeaning unique world (Guards.emptyEnv realModel) claim.atom) :
    RuleLemma unique approval view := by
  intro world assumptions premises
  have actual := (coreClaim_meaning unique world claim).mpr (proof world assumptions premises)
  exact (statementMeaning_coherent unique world claim.closed.source view.conclusion).mp actual

def liftClosedRule {entries approval reference} (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (claim : ClosedClaim entries view.header.payload.value.conclusion)
    (proof : ∀ world,AssumptionsHold unique (witnessAssumptions view.witness) world →
      PremisesHold unique approval view.active world → propositionMeaning unique world claim.proposition (Guards.emptyEnv realModel)) :
    RuleLemma unique approval view := by
  intro world assumptions premises
  have actual := (claim.meaning unique world).mpr (proof world assumptions premises)
  exact (statementMeaning_coherent unique world claim.source view.conclusion).mp actual

theorem assumptionClaim_view {entries reference} (unique : Graph.UniqueEntries entries) (world : World)
    (view : AssumptionView entries reference) :
    assumptionClaim unique reference world ↔ statementMeaning unique view.statement world := by
  constructor
  · rintro ⟨other,proof⟩
    exact (assumptionMeaning_coherent unique world other view).mp proof
  · intro proof; exact ⟨view,proof⟩

theorem statementView_context_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (first : StatementView entries firstRef) (second : StatementView entries secondRef) (same : firstRef = secondRef) :
    first.data.context = second.data.context := by
  subst secondRef
  exact statementView_context_unique unique first second

theorem statementView_proposition_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (first : StatementView entries firstRef) (second : StatementView entries secondRef) (same : firstRef = secondRef) :
    propositionValue first.data.proposition = propositionValue second.data.proposition := by
  subst secondRef
  exact (statementView_wire_unique unique first second).2

#print axioms transportProposition_meaning
#print axioms closedFormula_empty
#print axioms closeStatement
#print axioms coreClaim_meaning
#print axioms coreCertificate_meaning
#print axioms coreCertificate_premise
#print axioms closedCertificate_premise
#print axioms liftCoreRule
#print axioms liftClosedRule
#print axioms assumptionClaim_view
#print axioms statementView_context_refs_equal
#print axioms statementView_proposition_refs_equal
end SciCert.Scientific.Methods
