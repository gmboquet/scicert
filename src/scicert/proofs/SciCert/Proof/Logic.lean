import Mathlib.Data.List.Dedup

namespace SciCert.Scientific.Shared.Logic

inductive Formula (Atom : Type) where
  | atom : Atom → Formula Atom
  | truth | falsity
  | conjunction : Formula Atom → Formula Atom → Formula Atom
  | implication : Formula Atom → Formula Atom → Formula Atom
  deriving DecidableEq

def meaning {Atom World} (atomMeaning : Atom → World → Prop) : Formula Atom → World → Prop
  | .atom a,w => atomMeaning a w
  | .truth,_ => True
  | .falsity,_ => False
  | .conjunction p q,w => meaning atomMeaning p w ∧ meaning atomMeaning q w
  | .implication p q,w => meaning atomMeaning p w → meaning atomMeaning q w

def holds {Atom World Id} (atomMeaning : Atom → World → Prop) (assumption : Id → Formula Atom)
    (ids : List Id) (world : World) : Prop := ∀ id∈ids,meaning atomMeaning (assumption id) world

/- Evidence is an OWNED inductive registry in each instantiation. Neither its
   type nor evidence_sound is supplied as packet data or a plugin callback. -/
structure Registry (Atom World Id : Type) where
  atomMeaning : Atom → World → Prop
  assumption : Id → Formula Atom
  Evidence : Formula Atom → List Id → Type
  evidence_sound : ∀ {claim ids},Evidence claim ids → ∀ world,holds atomMeaning assumption ids world → meaning atomMeaning claim world

def merge {Id} [DecidableEq Id] (first second : List Id) := (first++second).dedup
def cutEffects {Id} [DecidableEq Id] (source replacement : List Id) (id : Id) :=
  merge (source.filter (fun r => r != id)) replacement

theorem mem_merge {Id} [DecidableEq Id] (id : Id) (first second : List Id) :
    id∈merge first second ↔ id∈first ∨ id∈second := by simp [merge]

theorem holds_merge {Atom World Id} [DecidableEq Id] (r : Registry Atom World Id)
    (first second : List Id) (world : World) :
    holds r.atomMeaning r.assumption (merge first second) world ↔
      holds r.atomMeaning r.assumption first world ∧ holds r.atomMeaning r.assumption second world := by
  constructor
  · intro h
    exact ⟨fun id member => h id ((mem_merge _ _ _).mpr (.inl member)),
      fun id member => h id ((mem_merge _ _ _).mpr (.inr member))⟩
  · rintro ⟨a,b⟩ id member
    rcases (mem_merge _ _ _).mp member with left | right
    · exact a id left
    · exact b id right

theorem cut_preserves_self {Id} [DecidableEq Id] (source replacement : List Id) (id : Id)
    (self : id∈replacement) : id∈cutEffects source replacement id :=
  (mem_merge _ _ _).mpr (.inr self)

inductive ProofDAG {Atom World Id} [DecidableEq Id] (r : Registry Atom World Id) : Formula Atom → List Id → Type where
  | registered {claim ids} : r.Evidence claim ids → ProofDAG r claim ids
  | assumption (id : Id) : ProofDAG r (r.assumption id) [id]
  | conjunction {p q first second} : ProofDAG r p first → ProofDAG r q second →
      ProofDAG r (.conjunction p q) (merge first second)
  | left {p q ids} : ProofDAG r (.conjunction p q) ids → ProofDAG r p ids
  | right {p q ids} : ProofDAG r (.conjunction p q) ids → ProofDAG r q ids
  | apply {p q first second} : ProofDAG r (.implication p q) first → ProofDAG r p second →
      ProofDAG r q (merge first second)
  | introduce {claim ids} (id : Id) : ProofDAG r claim ids →
      ProofDAG r (.implication (r.assumption id) claim) (ids.filter (fun r => r != id))
  | falseElim {claim ids} : ProofDAG r .falsity ids → ProofDAG r claim ids
  | cut {claim source replacement} (id : Id) : ProofDAG r claim source → ProofDAG r (r.assumption id) replacement →
      ProofDAG r claim (cutEffects source replacement id)
  | validate {claim other ids validation} : ProofDAG r claim ids → ProofDAG r other validation → ProofDAG r claim ids
  | exchange {claim first second} (same : ∀ id,id∈first ↔ id∈second) : ProofDAG r claim first → ProofDAG r claim second

theorem ProofDAG.sound {Atom World Id} [DecidableEq Id] {r : Registry Atom World Id} {claim ids}
    (proof : ProofDAG r claim ids) (world : World) (assumptions : holds r.atomMeaning r.assumption ids world) :
    meaning r.atomMeaning claim world := by
  induction proof with
  | registered evidence => exact r.evidence_sound evidence world assumptions
  | assumption id => exact assumptions id (by simp)
  | conjunction first second a b =>
      obtain ⟨left,right⟩ := (holds_merge r _ _ world).mp assumptions
      exact ⟨a left,b right⟩
  | left proof ih => exact (ih assumptions).1
  | right proof ih => exact (ih assumptions).2
  | apply first second a b =>
      obtain ⟨left,right⟩ := (holds_merge r _ _ world).mp assumptions
      exact a left (b right)
  | introduce id source ih =>
      intro premise
      apply ih
      intro other member
      by_cases same : other=id
      · subst other;exact premise
      · exact assumptions other (List.mem_filter.mpr ⟨member,by simpa using same⟩)
  | falseElim source ih => exact False.elim (ih assumptions)
  | cut id source replacement a b =>
      obtain ⟨remaining,replacementHolds⟩ := (holds_merge r _ _ world).mp assumptions
      apply a
      intro other member
      by_cases same : other=id
      · subst other;exact b replacementHolds
      · exact remaining other (List.mem_filter.mpr ⟨member,by simpa using same⟩)
  | validate main checked ih _ => exact ih assumptions
  | exchange same source ih => exact ih (fun id member => assumptions id ((same id).mp member))

theorem ProofDAG.closed {Atom World Id} [DecidableEq Id] {r : Registry Atom World Id} {claim}
    (proof : ProofDAG r claim []) (world : World) : meaning r.atomMeaning claim world :=
  proof.sound world (by intro id member;cases member)

/- Conservative effect test for mathematical assumptions. All children are
   inspected, including false antecedents and unused conjunction branches. -/
def mathematical {Atom} (atomMathematical : Atom → Bool) : Formula Atom → Bool
  | .atom a => atomMathematical a
  | .truth | .falsity => true
  | .conjunction p q | .implication p q => mathematical atomMathematical p && mathematical atomMathematical q

theorem mathematical_invariant {Atom World} (atomMeaning : Atom → World → Prop) (atomMathematical : Atom → Bool)
    (stable : ∀ a,atomMathematical a=true → ∀ first second,atomMeaning a first ↔ atomMeaning a second)
    (claim : Formula Atom) (admitted : mathematical atomMathematical claim=true) (first second : World) :
    meaning atomMeaning claim first ↔ meaning atomMeaning claim second := by
  induction claim with
  | atom a => exact stable a admitted first second
  | truth => rfl
  | falsity => rfl
  | conjunction p q left right =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp admitted
      exact and_congr (left a) (right b)
  | implication p q left right =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp admitted
      exact imp_congr (left a) (right b)

#print axioms mem_merge
#print axioms holds_merge
#print axioms cut_preserves_self
#print axioms ProofDAG.sound
#print axioms ProofDAG.closed
#print axioms mathematical_invariant
end SciCert.Scientific.Shared.Logic
