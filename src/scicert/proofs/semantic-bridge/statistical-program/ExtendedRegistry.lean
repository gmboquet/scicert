import ExtendedBase
import FiniteSyntax

namespace SciCert.Scientific.StatisticalProgram
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.FiniteStatistics
open scoped SciCert.Scientific.FiniteStatistics

structure Ref04 (kind : String) where
  raw : Graph.Ref
  digest : Graph.digestSyntax raw.digest=true
  expectedKind : raw.kind=kind
  version : raw.version="0.4"
  deriving DecidableEq

inductive Atom where
  | base : Shared.Atom → Atom
  | coverage : CoverageGoal → Atom
  | family : FamilyGoal → Atom
  deriving DecidableEq
abbrev Formula := Shared.Logic.Formula Atom

def lift : Shared.Formula → Formula
  | .atom a => .atom (.base a)
  | .truth => .truth
  | .falsity => .falsity
  | .conjunction p q => .conjunction (lift p) (lift q)
  | .implication p q => .implication (lift p) (lift q)

def NativeTyped : Formula → Prop
  | .atom (.base a) => Shared.NativeTyped (.atom a)
  | .atom (.coverage p) => CoverageShape p
  | .atom (.family p) => FamilyShape p
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => NativeTyped p ∧ NativeTyped q

def readNativeTyping : (claim : Formula) → Option (PLift (NativeTyped claim))
  | .atom (.base a) => Shared.readNativeTyping (.atom a)
  | .atom (.coverage p) => readCoverageShape p
  | .atom (.family p) => readFamilyShape p
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
      let p ← readNativeTyping p
      let q ← readNativeTyping q
      some ⟨p.down,q.down⟩

inductive AssumptionId where
  | base : Shared.AssumptionId → AssumptionId
  | native : Ref04 "assumption" → AssumptionId
  deriving DecidableEq
structure NativeDeclaration where
  reference : Ref04 "assumption"
  claim : Formula
  typed : NativeTyped claim
structure Context where
  baseInput : Option BaseInput
  approval : Option Roots.EnvironmentApproval
  baseView : BaseView baseInput approval
  declarations : List NativeDeclaration
  unique : (declarations.map NativeDeclaration.reference).Nodup

def Context.base (context : Context) : Shared.Context := context.baseView.context
def Context.nativeDeclaration (context : Context) (reference : Ref04 "assumption") : Option NativeDeclaration :=
  context.declarations.find? (fun d => d.reference=reference)
def Context.assumption (context : Context) : AssumptionId → Formula
  | .base id => lift (context.base.assumption id)
  | .native reference => match context.nativeDeclaration reference with
      | none => .falsity | some declaration => declaration.claim

noncomputable def atomMeaning (context : Context) : Atom → Claims.World → Prop
  | .base a,w => Shared.atomMeaning context.base a w
  | .coverage p,_ => coverageMeaning p
  | .family p,_ => familyMeaning p

def Typed (context : Context) : Formula → Prop
  | .atom (.base a) => Shared.Typed context.base (.atom a)
  | .atom (.coverage p) => CoverageShape p
  | .atom (.family p) => FamilyShape p
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => Typed context p ∧ Typed context q

def readTyping (context : Context) (fuel : Nat) : (claim : Formula) → Option (PLift (Typed context claim))
  | .atom (.base a) => Shared.readTyping context.base fuel (.atom a)
  | .atom (.coverage p) => readCoverageShape p
  | .atom (.family p) => readFamilyShape p
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
      let p ← readTyping context fuel p
      let q ← readTyping context fuel q
      some ⟨p.down,q.down⟩

theorem meaning_lift (context : Context) (claim : Shared.Formula) (world : Claims.World) :
    Shared.Logic.meaning (atomMeaning context) (lift claim) world ↔ Shared.Logic.meaning (Shared.atomMeaning context.base) claim world := by
  induction claim with
  | atom a => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact and_congr a b
  | implication p q a b => exact imp_congr a b

theorem native_world_invariant (context : Context) (claim : Formula) (typed : NativeTyped claim) (first second : Claims.World) :
    Shared.Logic.meaning (atomMeaning context) claim first ↔ Shared.Logic.meaning (atomMeaning context) claim second := by
  induction claim with
  | atom a => cases a with
      | base a => exact Shared.native_world_invariant context.base (.atom a) typed first second
      | coverage p => rfl
      | family p => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact and_congr (a typed.1) (b typed.2)
  | implication p q a b => exact imp_congr (a typed.1) (b typed.2)

inductive OwnedEvidence (context : Context) : Formula → List AssumptionId → Type where
  | base {claim ids} (proof : Shared.Logic.ProofDAG (Shared.registry context.base) claim ids) :
      OwnedEvidence context (lift claim) (ids.map AssumptionId.base)
  | coverage {p} (certificate : CoverageCertificate p) : OwnedEvidence context (.atom (.coverage p)) []
  | family {p data} (certificate : FamilyCertificate p data) : OwnedEvidence context (.atom (.family p)) []
  | transport {source family target} (certificate : TransportCertificate source family target) :
      OwnedEvidence context (.implication (.conjunction (.atom (.coverage source)) (.atom (.family family))) (.atom (.coverage target))) []
  | truth : OwnedEvidence context .truth []

theorem ownedEvidence_sound {context claim ids} (evidence : OwnedEvidence context claim ids) (world : Claims.World)
    (assumptions : Shared.Logic.holds (atomMeaning context) context.assumption ids world) :
    Shared.Logic.meaning (atomMeaning context) claim world := by
  cases evidence with
  | base proof =>
      apply (meaning_lift context _ world).mpr
      apply proof.sound world
      intro id member
      exact (meaning_lift context _ world).mp (assumptions (.base id) (List.mem_map.mpr ⟨id,member,rfl⟩))
  | coverage certificate => exact certificate.meaning
  | family certificate => exact certificate.meaning
  | transport certificate => exact fun h => certificate.meaning h.1 h.2
  | truth => trivial

noncomputable def registry (context : Context) : Shared.Logic.Registry Atom Claims.World AssumptionId :=
  ⟨atomMeaning context,context.assumption,OwnedEvidence context,ownedEvidence_sound⟩
def register {context claim ids} (evidence : OwnedEvidence context claim ids) : Shared.Logic.ProofDAG (registry context) claim ids := .registered evidence

def transportProof {context source family target a b}
    (certificate : TransportCertificate source family target)
    (statistical : Shared.Logic.ProofDAG (registry context) (.atom (.coverage source)) a)
    (numerical : Shared.Logic.ProofDAG (registry context) (.atom (.family family)) b) :
    Shared.Logic.ProofDAG (registry context) (.atom (.coverage target)) (Shared.Logic.merge a b) :=
  Shared.Logic.ProofDAG.exchange (by intro id;simp only [Shared.Logic.mem_merge,List.not_mem_nil,false_or])
    (Shared.Logic.ProofDAG.apply (register (OwnedEvidence.transport certificate)) (.conjunction statistical numerical))

#print axioms meaning_lift
#print axioms native_world_invariant
#print axioms ownedEvidence_sound
#print axioms transportProof
end SciCert.Scientific.StatisticalProgram
