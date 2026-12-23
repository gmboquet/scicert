import PropositionForms

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates
set_option maxHeartbeats 4000000

def CoherentProp {entries Γ a} (unique : Graph.UniqueEntries entries) (world : World)
    (first : TypedProposition entries Γ a) : Prop :=
  ∀ {b} (second : TypedProposition entries Γ b),a = b → ∀ ρ : Env realModel Γ,
    propositionMeaning unique world first ρ ↔ propositionMeaning unique world second ρ

def CoherentProps {entries Γ a} (unique : Graph.UniqueEntries entries) (world : World)
    (first : TypedPropositions entries Γ a) : Prop :=
  ∀ {b} (second : TypedPropositions entries Γ b),a = b → ∀ ρ : Env realModel Γ,
    (conjunctionMeaning unique world first ρ ↔ conjunctionMeaning unique world second ρ) ∧
    (disjunctionMeaning unique world first ρ ↔ disjunctionMeaning unique world second ρ)

def CoherentEvents {entries experiment scope count references} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedEvents entries experiment scope count references) : Prop :=
  ∀ (second : TypedEvents entries experiment scope count references) parameter,
    eventFailures unique world first parameter = eventFailures unique world second parameter

def PropositionStep {entries Γ input} (unique : Graph.UniqueEntries entries) (world : World) :
    TypedProposition entries Γ input → Prop
  | .conjunction _ children | .disjunction _ children => CoherentProps unique world children
  | .implication a b => CoherentProp unique world a ∧ CoherentProp unique world b
  | .universal _ _ body | .existential _ _ body => CoherentProp unique world body
  | .eventFailure _ _ scope predicate _ => CoherentProp unique world scope ∧ CoherentProp unique world predicate
  | .eventInclusion _ _ _ _ _ _ _ scope scope' predicate predicate' =>
      CoherentProp unique world scope ∧ CoherentProp unique world scope' ∧
      CoherentProp unique world predicate ∧ CoherentProp unique world predicate'
  | .jointFailure _ _ scope _ events _ => CoherentProp unique world scope ∧ CoherentEvents unique world events
  | _ => True

theorem proposition_step {entries Γ a b} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedProposition entries Γ a) (ih : PropositionStep unique world first)
    (second : TypedProposition entries Γ b) (source : a = b) (ρ : Env realModel Γ) :
    propositionMeaning unique world first ρ ↔ propositionMeaning unique world second ρ := by
  have forms := same_source_same_form first second source
  cases first <;> cases second <;> simp only [typedForm] at forms
  all_goals first
    | contradiction
    | (solve | cases ‹CoreAtom _ _ _› <;> simp_all [coreSymbol])
    | skip
  case core.core fa sa => exact coreMeaning_coherent unique world ρ fa sa source
  case truth.truth => rfl
  case falsity.falsity => rfl
  case conjunction.conjunction fi _ fc si _ sc =>
    have items : fi = si := by simpa only [logicalInput,Value.object.injEq,List.cons.injEq,
      Prod.mk.injEq,Value.array.injEq,and_true,true_and] using source
    exact (ih sc items ρ).1
  case disjunction.disjunction fi _ fc si _ sc =>
    have items : fi = si := by simpa only [logicalInput,Value.object.injEq,List.cons.injEq,
      Prod.mk.injEq,Value.array.injEq,and_true,true_and] using source
    exact (ih sc items ρ).2
  case implication.implication fa fb fp fq sa sb sp sq =>
    have parts : fb = sb ∧ fa = sa := by
      simpa only [Value.object.injEq,List.cons.injEq,Prod.mk.injEq,and_true,true_and] using source
    exact imp_congr (ih.1 sp parts.2 ρ)
      (ih.2 sq parts.1 ρ)
  case universal.universal fi fb fv fp si sb sv sp =>
    have parts : binderValue fb = binderValue sb ∧ fi = si := by
      simpa only [quantifiedInput,Value.object.injEq,List.cons.injEq,Prod.mk.injEq,and_true,true_and] using source
    have binders := binderValue_injective fv sv parts.1
    subst sb
    exact forall_congr' (fun v => ih sp parts.2 (pushEnv fb v ρ))
  case existential.existential fi fb fv fp si sb sv sp =>
    have parts : binderValue fb = binderValue sb ∧ fi = si := by
      simpa only [quantifiedInput,Value.object.injEq,List.cons.injEq,Prod.mk.injEq,and_true,true_and] using source
    have binders := binderValue_injective fv sv parts.1
    subst sb
    exact exists_congr (fun v => ih sp parts.2 (pushEnv fb v ρ))
  case falseAcceptance.falseAcceptance fo ft fr so st sr =>
    have parts : Graph.refValue fo.reference.raw = Graph.refValue so.reference.raw ∧ ft.input = st.input ∧ fr.input = sr.input := by
      simpa only [atomInput,propositionValue,objectArgument,argumentValue,termArgument,
        List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,List.cons.injEq,
        Prod.mk.injEq,and_true,true_and] using source
    have refs := typedRef_raw_injective (Graph.refValue_injective parts.1)
    have thresholds := quantity_source_meaning ft st parts.2.1 ρ
    have risks := quantity_source_meaning fr sr parts.2.2 ρ
    change decisionMeaning unique world fo.claim (quantityDenote ρ ft) (quantityDenote ρ fr) ↔
      decisionMeaning unique world so.claim (quantityDenote ρ st) (quantityDenote ρ sr)
    rw [thresholds,risks]
    exact coverageOrigin_decision_coherent unique world fo so refs _ _
  case eventFailure.eventFailure fr fe fs fp fk sr se ss sp sk =>
    have parts : Graph.refValue fr.raw = Graph.refValue sr.raw ∧ fk.input = sk.input := by
      simpa only [atomInput,propositionValue,objectArgument,argumentValue,termArgument,
        List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,List.cons.injEq,
        Prod.mk.injEq,and_true,true_and] using source
    have refs := typedRef_raw_injective (Graph.refValue_injective parts.1)
    subst sr
    have views := eventView_unique unique fe se
    subst se
    have risks := checkedTerm_unique fk sk parts.2
    subst sk
    simp only [propositionMeaning]
    apply forall_congr'
    intro θ
    apply imp_congr (ih.1 ss rfl _)
    have sets : {data | ¬ propositionMeaning unique world fp (observationEnv fe.experiment θ data)} =
        {data | ¬ propositionMeaning unique world sp (observationEnv fe.experiment θ data)} := by
      ext data
      exact not_congr (ih.2 sp rfl _)
    rw [sets]
  case eventInclusion.eventInclusion fr gr fe ge fx fy fn fs gs fp gp sr tr se te sx sy sn ss ts sp tp =>
    have parts : Graph.refValue fr.raw = Graph.refValue sr.raw ∧ Graph.refValue gr.raw = Graph.refValue tr.raw := by
      simpa only [atomInput,propositionValue,objectArgument,argumentValue,
        List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,List.cons.injEq,
        Prod.mk.injEq,and_true,true_and] using source
    have refs := typedRef_raw_injective (Graph.refValue_injective parts.1)
    have refs' := typedRef_raw_injective (Graph.refValue_injective parts.2)
    subst sr; subst tr
    have views := eventView_unique unique fe se
    have views' := eventView_unique unique ge te
    subst se; subst te
    simp only [propositionMeaning]
    apply forall_congr'
    intro θ
    apply imp_congr (ih.1 ss rfl _)
    apply forall_congr'
    intro data
    exact imp_congr (ih.2.2.1 sp rfl _)
      (ih.2.2.2 tp rfl _)
  case jointFailure.jointFailure fr fe fs ft fl fk sr se ss st sl sk =>
    have args : (fr::ft).map (fun r => argumentValue (objectArgument r)) ++ [argumentValue (.term fk.input)] =
        (sr::st).map (fun r => argumentValue (objectArgument r)) ++ [argumentValue (.term sk.input)] := by
      simpa only [atomInput,propositionValue,termArgument,List.map_append,List.map_map,
        List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,List.cons.injEq,
        Prod.mk.injEq,and_true,true_and,Function.comp_def] using source
    obtain ⟨refs,risks⟩ := jointArguments_unique args
    obtain ⟨refs,tails⟩ := List.cons.inj refs
    subst sr; subst st
    have views := eventView_unique unique fe se
    subst se
    have terms := checkedTerm_unique fk sk risks
    subst sk
    simp only [propositionMeaning]
    apply forall_congr'
    intro θ
    apply imp_congr (ih.1 ss rfl _)
    rw [ih.2 sl θ]

def PropositionsStep {entries Γ inputs} (unique : Graph.UniqueEntries entries) (world : World) :
    TypedPropositions entries Γ inputs → Prop
  | .nil => True
  | .cons head tail => CoherentProp unique world head ∧ CoherentProps unique world tail

theorem propositions_step {entries Γ a b} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedPropositions entries Γ a) (ih : PropositionsStep unique world first)
    (second : TypedPropositions entries Γ b) (source : a = b) (ρ : Env realModel Γ) :
    (conjunctionMeaning unique world first ρ ↔ conjunctionMeaning unique world second ρ) ∧
    (disjunctionMeaning unique world first ρ ↔ disjunctionMeaning unique world second ρ) := by
  cases first with
  | nil => cases second <;> simp_all [conjunctionMeaning,disjunctionMeaning]
  | cons head tail =>
    cases second with
    | nil => simp at source
    | cons other rest =>
      obtain ⟨heads,tails⟩ := List.cons.inj source
      have h := ih.1 other heads ρ
      have t := ih.2 rest tails ρ
      exact ⟨and_congr h t.1,or_congr h t.2⟩

def EventsStep {entries experiment scope count references} (unique : Graph.UniqueEntries entries) (world : World) :
    TypedEvents entries experiment scope count references → Prop
  | .nil => True
  | .cons _ _ _ _ _ _ predicate tail => CoherentProp unique world predicate ∧ CoherentEvents unique world tail

theorem events_step {entries experiment scope count references} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedEvents entries experiment scope count references) (ih : EventsStep unique world first)
    (second : TypedEvents entries experiment scope count references) (parameter : SciCert.Bernoulli.Parameter) :
    eventFailures unique world first parameter = eventFailures unique world second parameter := by
  cases first with
  | nil => cases second; rfl
  | cons ref event he hs hn scope predicate tail =>
    cases second with
    | cons _ other oe os on otherScope otherPredicate rest =>
      have views := eventView_unique unique event other
      subst other
      have sets : {data : Fin count → Bool | ¬ propositionMeaning unique world predicate
          (observationEnv event.experiment parameter (hn.symm ▸ data))} =
          {data : Fin count → Bool | ¬ propositionMeaning unique world otherPredicate
          (observationEnv event.experiment parameter (hn.symm ▸ data))} := by
        ext data
        exact not_congr (ih.1 otherPredicate rfl _)
      simp only [eventFailures,sets,ih.2 rest parameter]

mutual
private def proveProp {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {Γ : Context} → {input : Json} → (first : TypedProposition entries Γ input) → CoherentProp unique world first
  | _,_,.core atom => proposition_step unique world (.core atom) True.intro
  | _,_,.truth => proposition_step unique world .truth True.intro
  | _,_,.falsity => proposition_step unique world .falsity True.intro
  | _,_,.conjunction arity children => proposition_step unique world (.conjunction arity children) (proveProps unique world children)
  | _,_,.disjunction arity children => proposition_step unique world (.disjunction arity children) (proveProps unique world children)
  | _,_,.implication a b => proposition_step unique world (.implication a b) ⟨proveProp unique world a,proveProp unique world b⟩
  | _,_,.universal binder valid body => proposition_step unique world (.universal binder valid body) (proveProp unique world body)
  | _,_,.existential binder valid body => proposition_step unique world (.existential binder valid body) (proveProp unique world body)
  | _,_,.falseAcceptance origin threshold risk => proposition_step unique world (.falseAcceptance origin threshold risk) True.intro
  | _,_,.eventFailure ref event scope predicate risk =>
      proposition_step unique world (.eventFailure ref event scope predicate risk) ⟨proveProp unique world scope,proveProp unique world predicate⟩
  | _,_,.eventInclusion fr sr fe se he hs hn fs ss fp sp =>
      proposition_step unique world (.eventInclusion fr sr fe se he hs hn fs ss fp sp)
        ⟨proveProp unique world fs,proveProp unique world ss,proveProp unique world fp,proveProp unique world sp⟩
  | _,_,.jointFailure ref event scope tail events risk =>
      proposition_step unique world (.jointFailure ref event scope tail events risk) ⟨proveProp unique world scope,proveEvents unique world events⟩

private def proveProps {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {Γ : Context} → {inputs : List Json} → (first : TypedPropositions entries Γ inputs) → CoherentProps unique world first
  | _,_,.nil => propositions_step unique world .nil True.intro
  | _,_,.cons head tail => propositions_step unique world (.cons head tail) ⟨proveProp unique world head,proveProps unique world tail⟩

private def proveEvents {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {experiment : TypedRef "experiment"} → {scope : TypedRef "statement"} → {count : Nat} →
    {references : List (TypedRef "event")} → (first : TypedEvents entries experiment scope count references) → CoherentEvents unique world first
  | _,_,_,_,.nil => events_step unique world .nil True.intro
  | _,_,_,_,.cons ref event he hs hn scope predicate tail =>
      events_step unique world (.cons ref event he hs hn scope predicate tail) ⟨proveProp unique world predicate,proveEvents unique world tail⟩
end

theorem propositionMeaning_coherent {entries Γ a b} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedProposition entries Γ a) (second : TypedProposition entries Γ b)
    (source : a = b) (ρ : Env realModel Γ) :
    propositionMeaning unique world first ρ ↔ propositionMeaning unique world second ρ :=
  proveProp unique world first second source ρ

theorem propositionsMeaning_coherent {entries Γ a b} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedPropositions entries Γ a) (second : TypedPropositions entries Γ b)
    (source : a = b) (ρ : Env realModel Γ) :
    (conjunctionMeaning unique world first ρ ↔ conjunctionMeaning unique world second ρ) ∧
    (disjunctionMeaning unique world first ρ ↔ disjunctionMeaning unique world second ρ) :=
  proveProps unique world first second source ρ

theorem eventFailures_coherent {entries experiment scope count references} (unique : Graph.UniqueEntries entries)
    (world : World) (first second : TypedEvents entries experiment scope count references)
    (parameter : SciCert.Bernoulli.Parameter) :
    eventFailures unique world first parameter = eventFailures unique world second parameter :=
  proveEvents unique world first second parameter

theorem statementMeaning_coherent {entries reference} (unique : Graph.UniqueEntries entries)
    (world : World) (first second : TypedStatement entries reference) :
    statementMeaning unique first world ↔ statementMeaning unique second world := by
  rcases first with ⟨fv,fp⟩
  rcases second with ⟨sv,sp⟩
  have views := statementView_unique unique fv sv
  subst sv
  exact forall_congr' (fun ρ => propositionMeaning_coherent unique world fp sp rfl ρ)

#print axioms proposition_step
#print axioms propositions_step
#print axioms events_step
#print axioms propositionMeaning_coherent
#print axioms propositionsMeaning_coherent
#print axioms eventFailures_coherent
#print axioms statementMeaning_coherent
end SciCert.Scientific.Claims
