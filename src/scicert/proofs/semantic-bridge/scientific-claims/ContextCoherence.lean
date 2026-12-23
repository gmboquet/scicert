import ClaimContexts
import CoreCoherence

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

theorem statementView_entry_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : StatementView entries reference) : first.entry = second.entry := by
  have a := Graph.resolve_complete unique first.member first.identity
  have b := Graph.resolve_complete unique second.member second.identity
  exact Option.some.inj (a.symm.trans b)

theorem statementView_wire_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : StatementView entries reference) :
    contextValue first.data.context = contextValue second.data.context ∧
    propositionValue first.data.proposition = propositionValue second.data.proposition := by
  have entriesEqual := statementView_entry_unique unique first second
  have payloads := first.source.symm.trans
    ((congrArg (fun e : Graph.Entry => e.object.payload) entriesEqual).trans second.source)
  simpa only [statementValue,Value.object.injEq,List.cons.injEq,Prod.mk.injEq,and_true,true_and] using payloads

theorem statementView_context_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : StatementView entries reference) : first.data.context = second.data.context := by
  have wire := (statementView_wire_unique unique first second).1
  have a := decodeContext_complete first.data.context first.valid.1
  have b := decodeContext_complete second.data.context second.valid.1
  rw [wire] at a
  exact Option.some.inj (a.symm.trans b)

theorem statementView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : StatementView entries reference) : first = second := by
  have contexts := statementView_context_unique unique first second
  have wire := (statementView_wire_unique unique first second).2
  let fuel := max first.data.proposition.height second.data.proposition.height + 1
  have a := decodeProposition_complete first.data.proposition first.valid.2 fuel (by dsimp [fuel]; omega)
  have b := decodeProposition_complete second.data.proposition second.valid.2 fuel (by dsimp [fuel]; omega)
  rw [wire] at a
  have propositions := Option.some.inj (a.symm.trans b)
  have entriesEqual := statementView_entry_unique unique first second
  have dataEqual : first.data = second.data := by
    exact congrArg₂ StatementData.mk contexts propositions
  rcases first with ⟨fe,_,_,fd,_,_⟩
  rcases second with ⟨se,_,_,sd,_,_⟩
  dsimp only at dataEqual entriesEqual
  subst se; subst sd
  rfl

theorem eventView_unique {entries reference} (unique : Graph.UniqueEntries entries)
    (first second : EventView entries reference) : first = second := by
  rcases first with ⟨fo,fe,fs,fp,_,_⟩
  rcases second with ⟨so,se,ss,sp,_,_⟩
  have objects := boundObject_unique unique fo so
  subst so
  have experiments := experimentView_unique unique fe se
  subst se
  have scopes := statementView_unique unique fs ss
  subst ss
  have predicates := statementView_unique unique fp sp
  subst sp
  rfl

theorem binderValue_injective {first second : Binder} (a : BinderValid first) (b : BinderValid second)
    (same : binderValue first = binderValue second) : first = second := by
  have fa := decodeBinder_complete first a
  have fb := decodeBinder_complete second b
  rw [same] at fa
  exact Option.some.inj (fa.symm.trans fb)

theorem argumentValue_injective {first second : Argument} (a : ArgumentValid first) (b : ArgumentValid second)
    (same : argumentValue first = argumentValue second) : first = second := by
  have fa := decodeArgument_complete first a
  have fb := decodeArgument_complete second b
  rw [same] at fa
  exact Option.some.inj (fa.symm.trans fb)

theorem eventRefValues_injective {first second : List (TypedRef "event")}
    (same : first.map (fun r => argumentValue (objectArgument r)) = second.map (fun r => argumentValue (objectArgument r))) :
    first = second := by
  induction first generalizing second with
  | nil => cases second <;> simp_all
  | cons head tail ih =>
    cases second with
    | nil => simp at same
    | cons other rest =>
      obtain ⟨heads,tails⟩ := List.cons.inj same
      have equal := refArgument_injective heads
      subst other
      rw [ih tails]

theorem jointArguments_unique {first second : List (TypedRef "event")} {firstRisk secondRisk : Json}
    (same : first.map (fun r => argumentValue (objectArgument r)) ++ [argumentValue (.term firstRisk)] =
      second.map (fun r => argumentValue (objectArgument r)) ++ [argumentValue (.term secondRisk)]) :
    first = second ∧ firstRisk = secondRisk := by
  have prefixes := congrArg List.dropLast same
  have suffixes := congrArg List.getLast? same
  have prefixSame : first.map (fun r => argumentValue (objectArgument r)) = second.map (fun r => argumentValue (objectArgument r)) := by
    simpa only [List.dropLast_concat] using prefixes
  have riskSame : firstRisk = secondRisk := by
    simpa [argumentValue] using suffixes
  exact ⟨eventRefValues_injective prefixSame,riskSame⟩

noncomputable def decisionMeaning {entries} (unique : Graph.UniqueEntries entries) (world : World)
    (claim : CoverageClaim entries) (threshold risk : ℝ) : Prop :=
  let p := claim.procedure
  SciCert.Semantics.falseAcceptance p.procedure.experiment.object.payload.value.count.val
    (modelCoefficient unique p.procedure.experiment.model p.stable)
    (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
    (procedureRadius p.procedure) (coverageTarget unique world claim) (coverageDiscrepancy claim) threshold risk

theorem decisionMeaning_coherent {entries} (unique : Graph.UniqueEntries entries) (world : World)
    (first second : CoverageClaim entries) (source : coverageInput first = coverageInput second)
    (threshold risk : ℝ) : decisionMeaning unique world first threshold risk ↔ decisionMeaning unique world second threshold risk := by
  rcases first with ⟨fr,fp,fk⟩
  rcases second with ⟨sr,sp,sk⟩
  cases fk <;> cases sk
  all_goals simp only [coverageInput,atomInput,propositionValue,objectArgument,argumentValue,
    termArgument,List.map_cons,List.map_nil,Value.object.injEq,Value.array.injEq,
    List.cons.injEq,Prod.mk.injEq,and_true,true_and,Symbol.name] at source
  case model.physical => simpa using source.2
  case physical.model => simpa using source.2
  case model.model =>
    obtain ⟨_,refs⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    rcases fp with ⟨fp,fs⟩
    rcases sp with ⟨sp,ss⟩
    have pp := procedureView_unique unique fp sp
    subst sp
    simp only [decisionMeaning,coverageTarget,coverageDiscrepancy,
      modelCoefficient_witness_independent unique fp.experiment.model fs ss]
  case physical.physical ftr ft fu fd str st su sd =>
    obtain ⟨refs,targets,terms⟩ := source
    have rr := typedRef_raw_injective (Graph.refValue_injective refs)
    subst sr
    have tr := typedRef_raw_injective (Graph.refValue_injective targets)
    subst str
    rcases fp with ⟨fp,fs⟩
    rcases sp with ⟨sp,ss⟩
    have pp := procedureView_unique unique fp sp
    subst sp
    have dd := quantity_source_meaning fd sd terms (Guards.emptyEnv realModel)
    simp only [decisionMeaning,coverageTarget,coverageDiscrepancy,quantityDenote] at dd ⊢
    rw [dd,modelCoefficient_witness_independent unique fp.experiment.model fs ss]

theorem coverageOrigin_decision_coherent {entries} (unique : Graph.UniqueEntries entries) (world : World)
    (first second : CoverageOrigin entries) (same : first.reference = second.reference) (threshold risk : ℝ) :
    decisionMeaning unique world first.claim threshold risk ↔ decisionMeaning unique world second.claim threshold risk := by
  rcases first with ⟨fr,fh,fc,fx,fp,fs⟩
  rcases second with ⟨sr,sh,sc,sx,sp,ss⟩
  dsimp only at same
  subst sr
  have headers := boundObject_unique unique fh sh
  subst sh
  have source := (statementView_wire_unique unique fc sc).2
  exact decisionMeaning_coherent unique world fp sp (fs.symm.trans (source.trans ss)) threshold risk

#print axioms statementView_entry_unique
#print axioms statementView_wire_unique
#print axioms statementView_context_unique
#print axioms statementView_unique
#print axioms eventView_unique
#print axioms binderValue_injective
#print axioms argumentValue_injective
#print axioms eventRefValues_injective
#print axioms jointArguments_unique
#print axioms decisionMeaning_coherent
#print axioms coverageOrigin_decision_coherent
end SciCert.Scientific.Claims
