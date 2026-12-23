import PropositionElaboration

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates
open MeasureTheory

noncomputable def parameterEnv {entries reference} (e : ExperimentView entries reference)
    (parameter : SciCert.Bernoulli.Parameter) : Env realModel (parameterContext e) :=
  pushEnv (K := realModel) ⟨.quantity dimensionless,[.latent e.object.payload.value.information]⟩ parameter.val (Guards.emptyEnv realModel)
noncomputable def observationEnv {entries reference} (e : ExperimentView entries reference)
    (parameter : SciCert.Bernoulli.Parameter) (data : Fin e.object.payload.value.count.val → Bool) :
    Env realModel (observationContext e) :=
  pushEnv (K := realModel) ⟨observationType e,[.observed e.object.payload.value.information]⟩ (SciCert.Semantics.encode data) (parameterEnv e parameter)

mutual
noncomputable def propositionMeaning {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {Γ : Context} → {input : Json} → TypedProposition entries Γ input → Env realModel Γ → Prop
  | _,_,.core atom,ρ => coreMeaning unique world ρ atom
  | _,_,.truth,_ => True
  | _,_,.falsity,_ => False
  | _,_,.conjunction _ children,ρ => conjunctionMeaning unique world children ρ
  | _,_,.disjunction _ children,ρ => disjunctionMeaning unique world children ρ
  | _,_,.implication a b,ρ => propositionMeaning unique world a ρ → propositionMeaning unique world b ρ
  | _,_,.universal binder _ body,ρ => ∀ value : Value realModel binder.type,
      propositionMeaning unique world body (pushEnv binder value ρ)
  | _,_,.existential binder _ body,ρ => ∃ value : Value realModel binder.type,
      propositionMeaning unique world body (pushEnv binder value ρ)
  | _,_,.falseAcceptance origin threshold risk,ρ =>
    let p := origin.claim.procedure
    SciCert.Semantics.falseAcceptance p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (coverageTarget unique world origin.claim) (coverageDiscrepancy origin.claim)
      (quantityDenote ρ threshold) (quantityDenote ρ risk)
  | _,_,.eventFailure _ e scope predicate risk,ρ =>
    ∀ parameter : SciCert.Bernoulli.Parameter,
      propositionMeaning unique world scope (parameterEnv e.experiment parameter) →
      (experimentLaw e.experiment parameter).real
        {data | ¬ propositionMeaning unique world predicate (observationEnv e.experiment parameter data)} ≤ quantityDenote ρ risk
  | _,_,.eventInclusion _ _ first second _ _ sameCount scope _ firstPredicate secondPredicate,_ =>
    ∀ parameter : SciCert.Bernoulli.Parameter,
      propositionMeaning unique world scope (parameterEnv first.experiment parameter) →
      ∀ data : Fin first.experiment.object.payload.value.count.val → Bool,
        propositionMeaning unique world firstPredicate (observationEnv first.experiment parameter data) →
        propositionMeaning unique world secondPredicate (observationEnv second.experiment parameter (sameCount.symm ▸ data))
  | _,_,.jointFailure _ first scope _ events risk,ρ =>
    ∀ parameter : SciCert.Bernoulli.Parameter,
      propositionMeaning unique world scope (parameterEnv first.experiment parameter) →
      (experimentLaw first.experiment parameter).real (eventFailures unique world events parameter) ≤ quantityDenote ρ risk

noncomputable def conjunctionMeaning {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {Γ : Context} → {inputs : List Json} → TypedPropositions entries Γ inputs → Env realModel Γ → Prop
  | _,_,.nil,_ => True
  | _,_,.cons head tail,ρ => propositionMeaning unique world head ρ ∧ conjunctionMeaning unique world tail ρ

noncomputable def disjunctionMeaning {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {Γ : Context} → {inputs : List Json} → TypedPropositions entries Γ inputs → Env realModel Γ → Prop
  | _,_,.nil,_ => False
  | _,_,.cons head tail,ρ => propositionMeaning unique world head ρ ∨ disjunctionMeaning unique world tail ρ

noncomputable def eventFailures {entries} (unique : Graph.UniqueEntries entries) (world : World) :
    {experiment : TypedRef "experiment"} → {scope : TypedRef "statement"} → {count : Nat} →
    {references : List (TypedRef "event")} → TypedEvents entries experiment scope count references →
    SciCert.Bernoulli.Parameter → Set (Fin count → Bool)
  | _,_,_,_,.nil,_ => ∅
  | _,_,_,_,.cons _ event _ _ sameCount _ predicate tail,parameter =>
    {data | ¬ propositionMeaning unique world predicate
      (observationEnv event.experiment parameter (sameCount.symm ▸ data))} ∪ eventFailures unique world tail parameter
end

noncomputable def statementMeaning {entries reference} (unique : Graph.UniqueEntries entries)
    (statement : TypedStatement entries reference) (world : World) : Prop :=
  ∀ ρ : Env realModel statement.source.data.context, propositionMeaning unique world statement.proposition ρ

/- All leaves are intrinsically typed and their division guards are discharged
   for every real environment. False antecedents or unused branches never bypass
   elaboration. Mathematical hypotheses remain explicit arguments, not axioms. -/
theorem implication_apply {entries Γ a b} (unique : Graph.UniqueEntries entries) (world : World)
    (premise : TypedProposition entries Γ a) (conclusion : TypedProposition entries Γ b)
    (ρ : Env realModel Γ) (implication : propositionMeaning unique world (.implication premise conclusion) ρ)
    (proof : propositionMeaning unique world premise ρ) : propositionMeaning unique world conclusion ρ := implication proof

#print axioms implication_apply
end SciCert.Scientific.Claims
