import CoreMeaning

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

def parameterContext {entries reference} (e : ExperimentView entries reference) : Context :=
  [⟨.quantity dimensionless,[.latent e.object.payload.value.information]⟩]
def observationContext {entries reference} (e : ExperimentView entries reference) : Context :=
  ⟨observationType e,[.observed e.object.payload.value.information]⟩ :: parameterContext e

structure EventView (entries : List Graph.Entry) (reference : TypedRef "event") where
  object : BoundObject entries "event" eventCodec reference
  experiment : ExperimentView entries object.payload.value.experiment
  scope : StatementView entries object.payload.value.parameterScope
  predicate : StatementView entries object.payload.value.predicate
  scopeContext : scope.data.context = parameterContext experiment
  predicateContext : predicate.data.context = observationContext experiment

def readEvent (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "event") : Option (EventView entries reference) := do
  let object ← resolveObject entries "event" eventCodec reference
  let experiment ← resolveExperiment entries object.payload.value.experiment
  let scope ← readStatement fuel entries object.payload.value.parameterScope
  let predicate ← readStatement fuel entries object.payload.value.predicate
  if scopeContext : scope.data.context = parameterContext experiment then
    if predicateContext : predicate.data.context = observationContext experiment then
      some ⟨object,experiment,scope,predicate,scopeContext,predicateContext⟩
    else none
  else none

inductive CoverageKind {entries reference} (p : MeanProcedure entries reference) where
  | model
  | physical (reference : TypedRef "physical-target") (target : BoundObject entries "physical-target" targetCodec reference)
      (unit : target.payload.value.unit = p.procedure.experiment.model.object.payload.value.outputUnit)
      (discrepancy : CheckedTerm [] (.quantity p.procedure.experiment.model.object.payload.value.outputUnit))
structure CoverageClaim (entries : List Graph.Entry) where
  reference : TypedRef "procedure"
  procedure : MeanProcedure entries reference
  kind : CoverageKind procedure

def coverageInput {entries} (claim : CoverageClaim entries) : Json :=
  match claim.kind with
  | .model => atomInput .meanCoverage [objectArgument claim.procedure.procedure.object.payload.value.experiment,objectArgument claim.reference]
  | .physical r _ _ d => atomInput .physicalMeanCoverage [objectArgument claim.reference,objectArgument r,termArgument d]
def coverageUnit {entries} (claim : CoverageClaim entries) : Dimension :=
  claim.procedure.procedure.experiment.model.object.payload.value.outputUnit

def coverageFromCore {entries input} : CoreAtom entries [] input → Option (CoverageClaim entries)
  | .meanCoverage r p => some ⟨r,p,.model⟩
  | .physicalCoverage r p tr t hu d => some ⟨r,p,.physical tr t hu d⟩
  | _ => none

def readCoverageClaim (fuel : Nat) (entries : List Graph.Entry) (raw : RawProposition) : Option (CoverageClaim entries) := do
  let core ← elaborateCoreAtom fuel entries [] raw
  coverageFromCore core

structure CoverageOrigin (entries : List Graph.Entry) where
  reference : TypedRef "certificate"
  header : BoundObject entries "certificate" certificateHeaderCodec reference
  conclusion : StatementView entries header.payload.value.conclusion
  context : conclusion.data.context = []
  claim : CoverageClaim entries
  source : propositionValue conclusion.data.proposition = coverageInput claim

def readCoverageOrigin (fuel : Nat) (entries : List Graph.Entry) (arg : Argument) : Option (CoverageOrigin entries) := do
  let reference ← readObject "certificate" arg
  let header ← resolveObject entries "certificate" certificateHeaderCodec reference
  let conclusion ← readStatement fuel entries header.payload.value.conclusion
  if ctx : conclusion.data.context = [] then
    let claim ← readCoverageClaim fuel entries conclusion.data.proposition
    if source : propositionValue conclusion.data.proposition = coverageInput claim then
      some ⟨reference,header,conclusion,ctx,claim,source⟩
    else none
  else none

noncomputable def coverageTarget {entries} (unique : Graph.UniqueEntries entries) (world : World)
    (claim : CoverageClaim entries) : SciCert.Bernoulli.Parameter → ℝ :=
  match claim.kind with
  | .model => fun θ => θ.val * modelCoefficient unique claim.procedure.procedure.experiment.model claim.procedure.stable
  | .physical r _ _ _ => world r.raw
noncomputable def coverageDiscrepancy {entries} (claim : CoverageClaim entries) : ℝ :=
  match claim.kind with
  | .model => 0
  | .physical _ _ _ d => denote (Guards.emptyEnv realModel) d.term

theorem eventView_contexts_are_exact {entries reference} (e : EventView entries reference) :
    e.scope.data.context = parameterContext e.experiment ∧
    e.predicate.data.context = observationContext e.experiment := ⟨e.scopeContext,e.predicateContext⟩
theorem coverageOrigin_actual_conclusion {entries} (origin : CoverageOrigin entries) :
    Graph.entryRef origin.conclusion.entry = origin.header.payload.value.conclusion.raw ∧
    origin.conclusion.entry.object.payload = statementValue origin.conclusion.data ∧
    origin.conclusion.data.context = [] ∧
    propositionValue origin.conclusion.data.proposition = coverageInput origin.claim :=
  ⟨origin.conclusion.identity,origin.conclusion.source,origin.context,origin.source⟩

#print axioms eventView_contexts_are_exact
#print axioms coverageOrigin_actual_conclusion
end SciCert.Scientific.Claims
