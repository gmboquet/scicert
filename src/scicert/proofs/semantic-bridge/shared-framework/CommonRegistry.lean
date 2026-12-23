import CommonLogic
import OutputGoals
import MethodConstruction

namespace SciCert.Scientific.Shared
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims
open SciCert.Scientific.Roots

structure Ref03 (kind : String) where
  raw : Graph.Ref
  digest : Graph.digestSyntax raw.digest=true
  expectedKind : raw.kind=kind
  version : raw.version="0.3"
  deriving DecidableEq

inductive Atom where
  | output : OutputGoal → Atom
  | legacyStatement : TypedRef "statement" → Atom
  | legacyAssumption : TypedRef "assumption" → Atom
  deriving DecidableEq
abbrev Formula := Logic.Formula Atom

def atomMathematical : Atom → Bool | .output _ => true | _ => false

def NativeTyped : Formula → Prop
  | .atom (.output goal) => Nonempty (OutputContext goal)
  | .atom _ => False
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => NativeTyped p ∧ NativeTyped q

def readNativeTyping : (claim : Formula) → Option (PLift (NativeTyped claim))
  | .atom (.output goal) => do
    let context ← readOutputContext goal
    some ⟨⟨context⟩⟩
  | .atom _ => none
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
    let p ← readNativeTyping p
    let q ← readNativeTyping q
    some ⟨p.down,q.down⟩

theorem nativeTyped_mathematical (claim : Formula) (typed : NativeTyped claim) :
    Logic.mathematical atomMathematical claim=true := by
  induction claim with
  | atom a => cases a with
    | output goal => rfl
    | legacyStatement _ => exact False.elim typed
    | legacyAssumption _ => exact False.elim typed
  | truth => rfl
  | falsity => rfl
  | conjunction p q a b => exact Bool.and_eq_true_iff.mpr ⟨a typed.1,b typed.2⟩
  | implication p q a b => exact Bool.and_eq_true_iff.mpr ⟨a typed.1,b typed.2⟩

inductive AssumptionId where
  | legacy : TypedRef "assumption" → AssumptionId
  | native : Ref03 "assumption" → AssumptionId
  deriving DecidableEq

structure NativeDeclaration where
  reference : Ref03 "assumption"
  claim : Formula
  typed : NativeTyped claim

structure LegacyContext where
  entries : List Graph.Entry
  unique : Graph.UniqueEntries entries
  approval : EnvironmentApproval

structure Context where
  legacy : Option LegacyContext
  declarations : List NativeDeclaration
  unique : (declarations.map NativeDeclaration.reference).Nodup

def Context.nativeDeclaration (context : Context) (reference : Ref03 "assumption") : Option NativeDeclaration :=
  context.declarations.find? (fun d => d.reference=reference)

def Context.assumption (context : Context) : AssumptionId → Formula
  | .legacy reference => .atom (.legacyAssumption reference)
  | .native reference => match context.nativeDeclaration reference with
    | some declaration => declaration.claim
    | none => .falsity

noncomputable def legacyStatementMeaning (legacy : LegacyContext) (reference : TypedRef "statement") (world : World) : Prop :=
  ∃ statement : TypedStatement legacy.entries reference,statementMeaning legacy.unique statement world

noncomputable def atomMeaning (context : Context) : Atom → World → Prop
  | .output goal,_ => outputMeaning goal
  | .legacyStatement reference,world =>
      ∃ legacy,context.legacy=some legacy ∧ legacyStatementMeaning legacy reference world
  | .legacyAssumption reference,world =>
      ∃ legacy,context.legacy=some legacy ∧ assumptionClaim legacy.unique reference world

def Typed (context : Context) : Formula → Prop
  | .atom (.output goal) => Nonempty (OutputContext goal)
  | .atom (.legacyStatement reference) =>
      ∃ legacy,context.legacy=some legacy ∧ Nonempty (TypedStatement legacy.entries reference)
  | .atom (.legacyAssumption reference) =>
      ∃ legacy,context.legacy=some legacy ∧ ∃ view : AssumptionView legacy.entries reference,assumptionAdmissible view=true
  | .truth | .falsity => True
  | .conjunction p q | .implication p q => Typed context p ∧ Typed context q

def readTyping (context : Context) (fuel : Nat) : (claim : Formula) → Option (PLift (Typed context claim))
  | .atom (.output goal) => do
      let view ← readOutputContext goal
      some ⟨⟨view⟩⟩
  | .atom (.legacyStatement reference) => do
      match selected : context.legacy with
      | none => none
      | some legacy => do
          let view ← elaborateStatement fuel legacy.entries reference
          some ⟨legacy,selected,⟨view⟩⟩
  | .atom (.legacyAssumption reference) => do
      match selected : context.legacy with
      | none => none
      | some legacy => do
          let view ← readAssumption fuel legacy.entries reference
          if authority : assumptionAdmissible view=true then some ⟨legacy,selected,view,authority⟩ else none
  | .truth | .falsity => some ⟨trivial⟩
  | .conjunction p q | .implication p q => do
      let p ← readTyping context fuel p
      let q ← readTyping context fuel q
      some ⟨p.down,q.down⟩

theorem legacyAssumption_meaning {context legacy} (selected : context.legacy=some legacy)
    (reference : TypedRef "assumption") (world : World) :
    atomMeaning context (.legacyAssumption reference) world ↔ assumptionClaim legacy.unique reference world := by
  constructor
  · rintro ⟨other,source,proof⟩
    have same : other=legacy := Option.some.inj (source.symm.trans selected)
    cases same;exact proof
  · exact fun proof => ⟨legacy,selected,proof⟩

theorem native_world_invariant (context : Context) (claim : Formula) (typed : NativeTyped claim) (first second : World) :
    Logic.meaning (atomMeaning context) claim first ↔ Logic.meaning (atomMeaning context) claim second := by
  apply Logic.mathematical_invariant _ atomMathematical _ claim (nativeTyped_mathematical claim typed)
  intro a admitted _ _
  cases a with
  | output goal => rfl
  | legacyStatement _ => contradiction
  | legacyAssumption _ => contradiction

/- Invariance evidence is bound to an ACTUAL source declaration for each active
   assumption ID. A legacy ID or an unknown native reference cannot manufacture
   mathematical authority from a category label. -/
def NativeEffect (context : Context) : AssumptionId → Prop
  | .legacy _ => False
  | .native reference => ∃ declaration,context.nativeDeclaration reference=some declaration

def NativeEffects (context : Context) (ids : List AssumptionId) : Prop :=
  ∀ id∈ids,NativeEffect context id

theorem native_effect_invariant (context : Context) (id : AssumptionId)
    (effect : NativeEffect context id) (first second : World) :
    Logic.meaning (atomMeaning context) (context.assumption id) first ↔
      Logic.meaning (atomMeaning context) (context.assumption id) second := by
  cases id with
  | legacy reference => exact False.elim effect
  | native reference =>
      obtain ⟨declaration,source⟩ := effect
      simp only [Context.assumption]
      rw [source]
      exact native_world_invariant context declaration.claim declaration.typed first second

theorem native_effects_invariant (context : Context) (ids : List AssumptionId)
    (effects : NativeEffects context ids) (id : AssumptionId) (member : id∈ids)
    (first second : World) :
    Logic.meaning (atomMeaning context) (context.assumption id) first ↔
      Logic.meaning (atomMeaning context) (context.assumption id) second :=
  native_effect_invariant context id (effects id member) first second

#print axioms native_effect_invariant
#print axioms native_effects_invariant

/- A legacy import contains the ACTUAL old ScientificRoot, including selected
   original bytes, checked method ProofDAG and full validation closure. Its
   packet context and approved environment must match, not merely its label. -/
structure LegacyImport (legacy : LegacyContext) where
  bytes : List UInt8
  limits : Limits
  selector : Graph.RootSelector
  inventory : Graph.InventoryWitness
  depth : Nat
  root : ScientificRoot bytes limits selector inventory depth legacy.approval
  source : root.selected.source.view.packet.objects=legacy.entries

def LegacyImport.conclusion {legacy} (imported : LegacyImport legacy) : TypedRef "statement" :=
  imported.root.selected.header.payload.value.conclusion

theorem assumptionEntries_transport {first second : List Graph.Entry} (same : first=second)
    (a : Graph.UniqueEntries first) (b : Graph.UniqueEntries second) (ids : List (TypedRef "assumption")) (world : World) :
    AssumptionsHold a ids world ↔ AssumptionsHold b ids world := by cases same;rfl

theorem statementEntries_transport (first second : LegacyContext) (same : first.entries=second.entries)
    (reference : TypedRef "statement") (world : World) :
    legacyStatementMeaning first reference world ↔ legacyStatementMeaning second reference world := by
  rcases first with ⟨fe,fu,fa⟩
  rcases second with ⟨se,su,sa⟩
  cases same;rfl

theorem LegacyImport.sound {legacy} (imported : LegacyImport legacy) (world : World)
    (holds : AssumptionsHold legacy.unique imported.root.assumptions world) :
    legacyStatementMeaning legacy imported.conclusion world := by
  let old : LegacyContext := ⟨imported.root.selected.source.view.packet.objects,imported.root.selected.source.unique,legacy.approval⟩
  have actual := (assumptionEntries_transport imported.source imported.root.selected.source.unique legacy.unique _ world).mpr holds
  have proof : legacyStatementMeaning old imported.conclusion world :=
    ⟨imported.root.selected.conclusion,scientificRoot_conclusion imported.root world actual⟩
  exact (statementEntries_transport old legacy imported.source _ world).mp proof

inductive OwnedEvidence (context : Context) : Formula → List AssumptionId → Type where
  | output {p} (certificate : IntervalOutput.Certificate p) :
      OwnedEvidence context (.atom (.output (OutputGoal.ofData p))) []
  | legacy {legacy} (selected : context.legacy=some legacy) (imported : LegacyImport legacy) :
      OwnedEvidence context (.atom (.legacyStatement imported.conclusion)) (imported.root.assumptions.map AssumptionId.legacy)
  | truth : OwnedEvidence context .truth []

theorem ownedEvidence_sound {context claim ids} (proof : OwnedEvidence context claim ids) (world : World)
    (holds : Logic.holds (atomMeaning context) context.assumption ids world) :
    Logic.meaning (atomMeaning context) claim world := by
  cases proof with
  | output certificate => exact outputCertificate_meaning certificate
  | legacy selected imported =>
      refine ⟨_,selected,imported.sound world ?_⟩
      intro reference member
      exact (legacyAssumption_meaning selected reference world).mp
        (holds (.legacy reference) (List.mem_map.mpr ⟨reference,member,rfl⟩))
  | truth => trivial

noncomputable def registry (context : Context) : Logic.Registry Atom World AssumptionId :=
  ⟨atomMeaning context,context.assumption,OwnedEvidence context,ownedEvidence_sound⟩

def importLegacy {context legacy} (selected : context.legacy=some legacy) (imported : LegacyImport legacy) :
    Logic.ProofDAG (registry context) (.atom (.legacyStatement imported.conclusion))
      (imported.root.assumptions.map AssumptionId.legacy) := .registered (.legacy selected imported)

theorem importLegacy_exact_effects {context legacy} (selected : context.legacy=some legacy) (imported : LegacyImport legacy) :
    ∃ _proof : Logic.ProofDAG (registry context) (.atom (.legacyStatement imported.conclusion))
      (imported.root.assumptions.map AssumptionId.legacy),True := ⟨importLegacy selected imported,trivial⟩

#print axioms nativeTyped_mathematical
#print axioms legacyAssumption_meaning
#print axioms native_world_invariant
#print axioms LegacyImport.sound
#print axioms ownedEvidence_sound
#print axioms importLegacy_exact_effects
end SciCert.Scientific.Shared
