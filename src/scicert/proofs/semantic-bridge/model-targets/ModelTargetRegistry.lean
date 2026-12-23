import ModelMean
import BernoulliMeanRegistry

namespace SciCert.Scientific.ModelProgram
open SciCert.Scientific

inductive Atom where
  | base : SymbolicProgram.Atom → Atom
  | modelOutput : Shared.OutputGoal → Atom
  | modelMean : ModelTargets.ModelMeanGoal → Atom
  deriving DecidableEq
abbrev Formula := Shared.Logic.Formula Atom

def lift : SymbolicProgram.Formula → Formula
  | .atom a => .atom (.base a)
  | .truth => .truth
  | .falsity => .falsity
  | .conjunction p q => .conjunction (lift p) (lift q)
  | .implication p q => .implication (lift p) (lift q)

noncomputable def atomMeaning (context : StatisticalProgram.Context) : Atom → Claims.World → Prop
  | .base a,w => SymbolicProgram.atomMeaning context a w
  | .modelOutput g,_ => ModelTargets.modelOutputMeaning g
  | .modelMean g,_ => ModelTargets.modelMeanMeaning g

def assumption (context : StatisticalProgram.Context) (id : StatisticalProgram.AssumptionId) : Formula :=
  lift (SymbolicProgram.assumption context id)

def NativeTyped : Formula → Prop
  | .atom (.base a) => SymbolicProgram.NativeTyped (.atom a)
  | .atom (.modelOutput g) => Nonempty (Shared.OutputContext g)
  | .atom (.modelMean g) => ModelTargets.ModelMeanShape g ∧
      Nonempty (Shared.OutputContext g.pair.zero) ∧ Nonempty (Shared.OutputContext g.pair.one)
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => NativeTyped p ∧ NativeTyped q

def Typed (context : StatisticalProgram.Context) : Formula → Prop
  | .atom (.base a) => SymbolicProgram.Typed context (.atom a)
  | .atom (.modelOutput g) => Nonempty (Shared.OutputContext g)
  | .atom (.modelMean g) => ModelTargets.ModelMeanShape g ∧
      Nonempty (Shared.OutputContext g.pair.zero) ∧ Nonempty (Shared.OutputContext g.pair.one)
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => Typed context p ∧ Typed context q

def readNativeTyping : (claim : Formula) → Option (PLift (NativeTyped claim))
  | .atom (.base a) => SymbolicProgram.readNativeTyping (.atom a)
  | .atom (.modelOutput g) => do
    let context ← Shared.readOutputContext g
    some ⟨⟨context⟩⟩
  | .atom (.modelMean g) => do
    let shape ← ModelTargets.readModelMeanShape g
    let zero ← Shared.readOutputContext g.pair.zero
    let one ← Shared.readOutputContext g.pair.one
    some ⟨shape.down,⟨zero⟩,⟨one⟩⟩
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
    let p ← readNativeTyping p
    let q ← readNativeTyping q
    some ⟨p.down,q.down⟩

def readTyping (context : StatisticalProgram.Context) (fuel : Nat) :
    (claim : Formula) → Option (PLift (Typed context claim))
  | .atom (.base a) => SymbolicProgram.readTyping context fuel (.atom a)
  | .atom (.modelOutput g) => do
    let output ← Shared.readOutputContext g
    some ⟨⟨output⟩⟩
  | .atom (.modelMean g) => do
    let shape ← ModelTargets.readModelMeanShape g
    let zero ← Shared.readOutputContext g.pair.zero
    let one ← Shared.readOutputContext g.pair.one
    some ⟨shape.down,⟨zero⟩,⟨one⟩⟩
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
    let p ← readTyping context fuel p
    let q ← readTyping context fuel q
    some ⟨p.down,q.down⟩

theorem meaning_lift (context : StatisticalProgram.Context) (claim : SymbolicProgram.Formula) (world : Claims.World) :
    Shared.Logic.meaning (atomMeaning context) (lift claim) world ↔
      Shared.Logic.meaning (SymbolicProgram.atomMeaning context) claim world := by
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
      | base a => exact SymbolicProgram.native_world_invariant context (.atom a) typed first second
      | modelOutput g => rfl
      | modelMean g => rfl
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact and_congr (a typed.1) (b typed.2)
  | implication p q a b => exact imp_congr (a typed.1) (b typed.2)

/- Output uniqueness is obtained from an actual numerical certificate and its
   all-weak-solution theorem. There is deliberately no constructor that casts an
   arbitrary old outputMeaning proof into this stronger proposition. -/
inductive OwnedEvidence (context : StatisticalProgram.Context) : Formula → List StatisticalProgram.AssumptionId → Type where
  | base {claim ids} (proof : Shared.Logic.ProofDAG (SymbolicProgram.registry context) claim ids) :
      OwnedEvidence context (lift claim) ids
  | output {data} (certificate : IntervalOutput.Certificate data) :
      OwnedEvidence context (.atom (.modelOutput (Shared.OutputGoal.ofData data))) []
  | mean {g w} (certificate : ModelTargets.ModelMeanCertificate g w) :
      OwnedEvidence context
        (.implication (.conjunction (.atom (.modelOutput g.pair.zero)) (.atom (.modelOutput g.pair.one)))
          (.atom (.modelMean g))) []

theorem ownedEvidence_sound {context claim ids} (evidence : OwnedEvidence context claim ids) (world : Claims.World)
    (assumptions : Shared.Logic.holds (atomMeaning context) (assumption context) ids world) :
    Shared.Logic.meaning (atomMeaning context) claim world := by
  cases evidence with
  | base proof =>
      apply (meaning_lift context _ world).mpr
      exact proof.sound world (fun id member => (meaning_lift context _ world).mp (assumptions id member))
  | output certificate => exact ModelTargets.certificate_meaning certificate
  | mean certificate => exact fun pair => certificate.meaning pair

noncomputable def registry (context : StatisticalProgram.Context) :
    Shared.Logic.Registry Atom Claims.World StatisticalProgram.AssumptionId :=
  ⟨atomMeaning context,assumption context,OwnedEvidence context,ownedEvidence_sound⟩

def transportProof {context g w first second} (certificate : ModelTargets.ModelMeanCertificate g w)
    (zero : Shared.Logic.ProofDAG (registry context) (.atom (.modelOutput g.pair.zero)) first)
    (one : Shared.Logic.ProofDAG (registry context) (.atom (.modelOutput g.pair.one)) second) :
    Shared.Logic.ProofDAG (registry context) (.atom (.modelMean g)) (Shared.Logic.merge first second) :=
  Shared.Logic.ProofDAG.exchange
    (by intro id;simp only [Shared.Logic.mem_merge,List.not_mem_nil,false_or])
    (Shared.Logic.ProofDAG.apply (.registered (.mean certificate)) (.conjunction zero one))

#print axioms meaning_lift
#print axioms native_world_invariant
#print axioms ownedEvidence_sound
#print axioms transportProof
end SciCert.Scientific.ModelProgram
