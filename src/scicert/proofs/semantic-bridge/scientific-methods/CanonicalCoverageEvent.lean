import ScopedEvents

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

private def parameterBinder {entries reference} (experiment : ExperimentView entries reference) : Binder :=
  ⟨.quantity dimensionless,[.latent experiment.object.payload.value.information]⟩
private def observationBinder {entries reference} (experiment : ExperimentView entries reference) : Binder :=
  ⟨observationType experiment,[.observed experiment.object.payload.value.information]⟩

def parameterVariable {entries reference} (experiment : ExperimentView entries reference) :
    CheckedTerm (parameterContext experiment) (.quantity dimensionless) :=
  ⟨.object [("index",.integer 0),("tag",.string "var")],.var (.zero (parameterBinder experiment) []),
    .var 0 (by decide),by intro; trivial⟩
def observedParameter {entries reference} (experiment : ExperimentView entries reference) :
    CheckedTerm (observationContext experiment) (.quantity dimensionless) :=
  ⟨.object [("index",.integer 1),("tag",.string "var")],
    .var (.succ (observationBinder experiment) (.zero (parameterBinder experiment) [])),
    .var 1 (by decide),by intro; trivial⟩
def observationVariable {entries reference} (experiment : ExperimentView entries reference) :
    CheckedTerm (observationContext experiment) (observationType experiment) :=
  ⟨.object [("index",.integer 0),("tag",.string "var")],
    .var (.zero (observationBinder experiment) [parameterBinder experiment]),
    .var 0 (by decide),by intro; trivial⟩

def canonicalParameterScope {entries reference} (experiment : ExperimentView entries reference) :
    TypedProposition entries (parameterContext experiment)
      (atomInput .parameterInClass [objectArgument reference,termArgument (parameterVariable experiment)]) :=
  .core (.parameterInClass reference experiment (parameterVariable experiment))

def canonicalMembership {entries reference} (procedure : MeanProcedure entries reference) :
    TypedProposition entries (observationContext procedure.procedure.experiment)
      (atomInput .coverageMembership [objectArgument procedure.procedure.object.payload.value.experiment,objectArgument reference,
        termArgument (observedParameter procedure.procedure.experiment),termArgument (observationVariable procedure.procedure.experiment)]) :=
  .core (.coverageMembership reference procedure (observedParameter procedure.procedure.experiment)
    (observationVariable procedure.procedure.experiment))

theorem canonicalMembership_meaning {entries reference} (unique : Graph.UniqueEntries entries) (world : World)
    (procedure : MeanProcedure entries reference) (parameter : SciCert.Bernoulli.Parameter)
    (data : Fin procedure.procedure.experiment.object.payload.value.count.val → Bool) :
    propositionMeaning unique world (canonicalMembership procedure) (observationEnv procedure.procedure.experiment parameter data) ↔
    CoverageSuccess unique procedure.procedure procedure.stable parameter data := by
  simp only [canonicalMembership,propositionMeaning,coreMeaning,quantityDenote,observedParameter,observationVariable,
    denote,observationEnv,parameterEnv,pushEnv,SciCert.Semantics.membership_encode,CoverageSuccess,experimentMean]

def canonicalScopeInput {entries reference} (experiment : ExperimentView entries reference) : Json :=
  atomInput .parameterInClass [objectArgument reference,termArgument (parameterVariable experiment)]
def canonicalMembershipInput {entries reference} (procedure : MeanProcedure entries reference) : Json :=
  atomInput .coverageMembership [objectArgument procedure.procedure.object.payload.value.experiment,objectArgument reference,
    termArgument (observedParameter procedure.procedure.experiment),termArgument (observationVariable procedure.procedure.experiment)]

theorem canonical_event_bound {entries reference} (unique : Graph.UniqueEntries entries) (world : World)
    (procedure : MeanProcedure entries reference) (event : ScopedEvent entries procedure.procedure.experiment)
    (canonical : propositionValue event.predicate.data.proposition = canonicalMembershipInput procedure)
    (coverage : MeanCoverage unique procedure.procedure procedure.stable) :
    ∀ parameter,event.scopeMeaning unique world parameter →
      (experimentLaw procedure.procedure.experiment parameter).real
        {data | ¬ event.success unique world parameter data} ≤ procedureFailure procedure.procedure := by
  intro parameter _
  have simultaneous := simultaneousMeanCoverage unique procedure.procedure procedure.stable coverage parameter
  have sets : {data | ¬ event.success unique world parameter data} =
      {data | ¬ CoverageSuccess unique procedure.procedure procedure.stable parameter data} := by
    ext data
    apply not_congr
    exact (propositionMeaning_coherent unique world event.goodProposition (canonicalMembership procedure)
      canonical (observationEnv procedure.procedure.experiment parameter data)).trans
      (canonicalMembership_meaning unique world procedure parameter data)
  rw [sets]
  exact simultaneous

def certifyCoverageEvent {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (coverage : TypedRef "certificate") (eventRef : TypedRef "event") :
    Option (PLift (RuleLemma unique approval view)) := do
  let goal ← closeStatement view.conclusion
  let described ← describeEventBound unique goal.proposition
  if _event : described.data.event.reference = eventRef then
   let source ← readCoreCertificate fuel entries approval coverage
   let mean ← describeMean unique source.claim.atom
   if member : coverage ∈ view.active then
    if experimentSame : described.data.experimentReference = mean.data.procedure.procedure.object.payload.value.experiment then
     let normalized := alignEventBound unique mean.data.procedure.procedure.experiment described.data experimentSame
     if _scope : propositionValue normalized.event.scope.data.proposition = canonicalScopeInput mean.data.procedure.procedure.experiment then
      if canonical : propositionValue normalized.event.predicate.data.proposition = canonicalMembershipInput mean.data.procedure then
       if risk : described.data.risk = mean.data.procedure.procedure.object.payload.value.failure.value then
        some ⟨liftClosedRule unique view goal (by
          intro world _ premises
          have sourceProof := mean.coherent world |>.mp (coreCertificate_premise unique world source view.active member premises)
          apply (described.coherent world).mpr
          apply (alignEventBound_meaning unique mean.data.procedure.procedure.experiment described.data experimentSame world).mpr
          have bound := canonical_event_bound unique world mean.data.procedure normalized.event canonical sourceProof
          simpa only [EventBoundData.meaning,alignEventBound,risk,procedureFailure] using bound)⟩
       else none
      else none
     else none
    else none
   else none
  else none

#print axioms canonicalMembership_meaning
#print axioms canonical_event_bound
#print axioms certifyCoverageEvent
end SciCert.Scientific.Methods
