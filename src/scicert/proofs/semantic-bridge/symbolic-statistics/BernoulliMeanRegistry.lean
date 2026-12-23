import BernoulliMeanSyntax
import ExtendedRegistry

namespace SciCert.Scientific.SymbolicProgram
open SciCert.Scientific

inductive Atom where
  | base : StatisticalProgram.Atom → Atom
  | mean : SymbolicStatistics.MeanGoal → Atom
  deriving DecidableEq
abbrev Formula := Shared.Logic.Formula Atom

def lift : StatisticalProgram.Formula → Formula
  | .atom a => .atom (.base a)
  | .truth => .truth
  | .falsity => .falsity
  | .conjunction p q => .conjunction (lift p) (lift q)
  | .implication p q => .implication (lift p) (lift q)

noncomputable def atomMeaning (context : StatisticalProgram.Context) : Atom → Claims.World → Prop
  | .base a,w => StatisticalProgram.atomMeaning context a w
  | .mean g,_ => SymbolicStatistics.meanMeaning g

def assumption (context : StatisticalProgram.Context) (id : StatisticalProgram.AssumptionId) : Formula :=
  lift (context.assumption id)

def Typed (context : StatisticalProgram.Context) : Formula → Prop
  | .atom (.base a) => StatisticalProgram.Typed context (.atom a)
  | .atom (.mean g) => SymbolicStatistics.MeanShape g
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => Typed context p ∧ Typed context q

def NativeTyped : Formula → Prop
  | .atom (.base a) => StatisticalProgram.NativeTyped (.atom a)
  | .atom (.mean g) => SymbolicStatistics.MeanShape g
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => NativeTyped p ∧ NativeTyped q

def readNativeTyping : (claim : Formula) → Option (PLift (NativeTyped claim))
  | .atom (.base a) => StatisticalProgram.readNativeTyping (.atom a)
  | .atom (.mean g) => SymbolicStatistics.readMeanShape g
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
    let p ← readNativeTyping p
    let q ← readNativeTyping q
    some ⟨p.down,q.down⟩

def readTyping (context : StatisticalProgram.Context) (fuel : Nat) :
    (claim : Formula) → Option (PLift (Typed context claim))
  | .atom (.base a) => StatisticalProgram.readTyping context fuel (.atom a)
  | .atom (.mean g) => SymbolicStatistics.readMeanShape g
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
    let p ← readTyping context fuel p
    let q ← readTyping context fuel q
    some ⟨p.down,q.down⟩

theorem meaning_lift (context : StatisticalProgram.Context) (claim : StatisticalProgram.Formula) (world : Claims.World) :
    Shared.Logic.meaning (atomMeaning context) (lift claim) world ↔
      Shared.Logic.meaning (StatisticalProgram.atomMeaning context) claim world := by
  induction claim with
  | atom a => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact and_congr a b
  | implication p q a b => exact imp_congr a b

theorem native_world_invariant (context : StatisticalProgram.Context) (claim : Formula)
    (typed : NativeTyped claim) (first second : Claims.World) :
    Shared.Logic.meaning (atomMeaning context) claim first ↔ Shared.Logic.meaning (atomMeaning context) claim second := by
  induction claim with
  | atom a => cases a with
      | base a => exact StatisticalProgram.native_world_invariant context (.atom a) typed first second
      | mean g => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact and_congr (a typed.1) (b typed.2)
  | implication p q a b => exact imp_congr (a typed.1) (b typed.2)

/- Existing proof terms and their exact assumption identifiers are retained.
   No label, verifier callback, or new truth premise enters the registry. -/
inductive OwnedEvidence (context : StatisticalProgram.Context) : Formula → List StatisticalProgram.AssumptionId → Type where
  | base {claim ids} (proof : Shared.Logic.ProofDAG (StatisticalProgram.registry context) claim ids) :
      OwnedEvidence context (lift claim) ids
  | mean {g w} (certificate : SymbolicStatistics.MeanCertificate g w) :
      OwnedEvidence context
        (.implication (lift (.atom (.family g.pair.family))) (.atom (.mean g))) []

theorem ownedEvidence_sound {context claim ids} (evidence : OwnedEvidence context claim ids) (world : Claims.World)
    (assumptions : Shared.Logic.holds (atomMeaning context) (assumption context) ids world) :
    Shared.Logic.meaning (atomMeaning context) claim world := by
  cases evidence with
  | base proof =>
      apply (meaning_lift context _ world).mpr
      exact proof.sound world (fun id member => (meaning_lift context _ world).mp (assumptions id member))
  | mean certificate => exact fun family => certificate.meaning family

noncomputable def registry (context : StatisticalProgram.Context) :
    Shared.Logic.Registry Atom Claims.World StatisticalProgram.AssumptionId :=
  ⟨atomMeaning context,assumption context,OwnedEvidence context,ownedEvidence_sound⟩

def transportProof {context g w ids} (certificate : SymbolicStatistics.MeanCertificate g w)
    (family : Shared.Logic.ProofDAG (StatisticalProgram.registry context) (.atom (.family g.pair.family)) ids) :
    Shared.Logic.ProofDAG (registry context) (.atom (.mean g)) ids :=
  Shared.Logic.ProofDAG.exchange
    (by intro id;simp only [Shared.Logic.mem_merge,List.not_mem_nil,false_or])
    (Shared.Logic.ProofDAG.apply (.registered (.mean certificate)) (.registered (.base family)))

#print axioms meaning_lift
#print axioms native_world_invariant
#print axioms ownedEvidence_sound
#print axioms transportProof
end SciCert.Scientific.SymbolicProgram
