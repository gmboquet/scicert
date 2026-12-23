import CoverageDescriptions

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

theorem parameterContext_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (first : ExperimentView entries firstRef) (second : ExperimentView entries secondRef) (same : firstRef = secondRef) :
    parameterContext first = parameterContext second := by
  subst secondRef
  have views := experimentView_unique unique first second
  subst second
  rfl

theorem observationContext_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (first : ExperimentView entries firstRef) (second : ExperimentView entries secondRef) (same : firstRef = secondRef) :
    observationContext first = observationContext second := by
  subst secondRef
  have views := experimentView_unique unique first second
  subst second
  rfl

/- One common nominal experiment/law fixes observation type, count, frame and
   information. Source event/scope/predicate objects remain explicit. Equal
   counts or information strings alone never permit transport to this type. -/
structure ScopedEvent (entries : List Graph.Entry) {experimentRef : TypedRef "experiment"}
    (experiment : ExperimentView entries experimentRef) where
  reference : TypedRef "event"
  object : BoundObject entries "event" eventCodec reference
  experimentSource : object.payload.value.experiment = experimentRef
  scope : StatementView entries object.payload.value.parameterScope
  predicate : StatementView entries object.payload.value.predicate
  scopeContext : scope.data.context = parameterContext experiment
  predicateContext : predicate.data.context = observationContext experiment
  scopeProposition : TypedProposition entries (parameterContext experiment) (propositionValue scope.data.proposition)
  goodProposition : TypedProposition entries (observationContext experiment) (propositionValue predicate.data.proposition)

def scopedEvent {entries reference} (event : EventView entries reference)
    (scope : TypedProposition entries (parameterContext event.experiment) (propositionValue event.scope.data.proposition))
    (predicate : TypedProposition entries (observationContext event.experiment) (propositionValue event.predicate.data.proposition)) :
    ScopedEvent entries event.experiment :=
  ⟨reference,event.object,rfl,event.scope,event.predicate,event.scopeContext,event.predicateContext,scope,predicate⟩

noncomputable def ScopedEvent.scopeMeaning {entries experimentRef} {experiment : ExperimentView entries experimentRef}
    (unique : Graph.UniqueEntries entries) (world : World) (event : ScopedEvent entries experiment) (parameter : SciCert.Bernoulli.Parameter) : Prop :=
  propositionMeaning unique world event.scopeProposition (parameterEnv experiment parameter)
noncomputable def ScopedEvent.success {entries experimentRef} {experiment : ExperimentView entries experimentRef}
    (unique : Graph.UniqueEntries entries) (world : World) (event : ScopedEvent entries experiment)
    (parameter : SciCert.Bernoulli.Parameter) (data : Fin experiment.object.payload.value.count.val → Bool) : Prop :=
  propositionMeaning unique world event.goodProposition (observationEnv experiment parameter data)

def transportScopedEvent {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    {first : ExperimentView entries firstRef} (second : ExperimentView entries secondRef)
    (same : firstRef = secondRef) (event : ScopedEvent entries first) : ScopedEvent entries second :=
  let parameterContextSame := parameterContext_refs_equal unique first second same
  let observationContextSame := observationContext_refs_equal unique first second same
  ⟨event.reference,event.object,event.experimentSource.trans same,event.scope,event.predicate,
    event.scopeContext.trans parameterContextSame,event.predicateContext.trans observationContextSame,
    transportProposition event.scopeProposition parameterContextSame,
    transportProposition event.goodProposition observationContextSame⟩

theorem transportScopedEvent_scope {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    {first : ExperimentView entries firstRef} (second : ExperimentView entries secondRef) (same : firstRef = secondRef)
    (event : ScopedEvent entries first) (world : World) (parameter : SciCert.Bernoulli.Parameter) :
    event.scopeMeaning unique world parameter ↔ (transportScopedEvent unique second same event).scopeMeaning unique world parameter := by
  subst secondRef
  have views := experimentView_unique unique first second
  subst second
  rfl

theorem transportScopedEvent_success {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    {first : ExperimentView entries firstRef} (second : ExperimentView entries secondRef) (same : firstRef = secondRef)
    (event : ScopedEvent entries first) (world : World) (parameter : SciCert.Bernoulli.Parameter)
    (count : second.object.payload.value.count.val = first.object.payload.value.count.val)
    (data : Fin first.object.payload.value.count.val → Bool) :
    event.success unique world parameter data ↔
      (transportScopedEvent unique second same event).success unique world parameter (count.symm ▸ data) := by
  subst secondRef
  have views := experimentView_unique unique first second
  subst second
  rfl

theorem transportScopedEvent_success_target {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    {first : ExperimentView entries firstRef} (second : ExperimentView entries secondRef) (same : firstRef = secondRef)
    (event : ScopedEvent entries first) (world : World) (parameter : SciCert.Bernoulli.Parameter)
    (count : first.object.payload.value.count.val = second.object.payload.value.count.val)
    (data : Fin second.object.payload.value.count.val → Bool) :
    event.success unique world parameter (count.symm ▸ data) ↔
      (transportScopedEvent unique second same event).success unique world parameter data := by
  subst secondRef
  have views := experimentView_unique unique first second
  subst second
  rfl

theorem ScopedEvent.scope_coherent {entries experimentRef} (unique : Graph.UniqueEntries entries) (world : World)
    {experiment : ExperimentView entries experimentRef} (first second : ScopedEvent entries experiment)
    (sameScope : first.object.payload.value.parameterScope = second.object.payload.value.parameterScope)
    (parameter : SciCert.Bernoulli.Parameter) : first.scopeMeaning unique world parameter ↔ second.scopeMeaning unique world parameter :=
  propositionMeaning_coherent unique world first.scopeProposition second.scopeProposition
    (statementView_proposition_refs_equal unique first.scope second.scope sameScope) (parameterEnv experiment parameter)

theorem ScopedEvent.success_coherent {entries experimentRef} (unique : Graph.UniqueEntries entries) (world : World)
    {experiment : ExperimentView entries experimentRef} (first second : ScopedEvent entries experiment)
    (same : first.reference = second.reference) (parameter : SciCert.Bernoulli.Parameter)
    (data : Fin experiment.object.payload.value.count.val → Bool) :
    first.success unique world parameter data ↔ second.success unique world parameter data := by
  rcases first with ⟨fr,fo,fe,fs,fp,fc,fd,ft,fg⟩
  rcases second with ⟨sr,so,se,ss,sp,sc,sd,st,sg⟩
  change fr = sr at same
  subst sr
  have objects := boundObject_unique unique fo so
  subst so
  exact propositionMeaning_coherent unique world fg sg (statementView_wire_unique unique fp sp).2 _

theorem ScopedEvent.scope_same_reference {entries experimentRef} (unique : Graph.UniqueEntries entries) (world : World)
    {experiment : ExperimentView entries experimentRef} (first second : ScopedEvent entries experiment)
    (same : first.reference = second.reference) (parameter : SciCert.Bernoulli.Parameter) :
    first.scopeMeaning unique world parameter ↔ second.scopeMeaning unique world parameter := by
  have objects := boundObject_value_unique unique first.object second.object (congrArg TypedRef.raw same)
  exact first.scope_coherent unique world second (congrArg (fun event : EventData => event.parameterScope) objects) parameter

structure EventBoundData (entries : List Graph.Entry) where
  experimentReference : TypedRef "experiment"
  experiment : ExperimentView entries experimentReference
  event : ScopedEvent entries experiment
  risk : Rat
noncomputable def EventBoundData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : EventBoundData entries) (world : World) : Prop :=
  ∀ parameter,data.event.scopeMeaning unique world parameter →
    (experimentLaw data.experiment parameter).real {observations | ¬ data.event.success unique world parameter observations} ≤ (data.risk : ℝ)

def describeEventBound {entries input} (unique : Graph.UniqueEntries entries) : (proposition : TypedProposition entries [] input) →
    Option (PropositionDescription unique proposition (EventBoundData entries) (EventBoundData.meaning unique))
  | .eventFailure _ event scope predicate risk => do
    let value ← reflectQuantity risk
    some ⟨⟨event.object.payload.value.experiment,event.experiment,scopedEvent event scope predicate,value.value⟩,by
      intro world
      simp only [propositionMeaning,EventBoundData.meaning,scopedEvent,ScopedEvent.scopeMeaning,ScopedEvent.success,
        value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

def alignEventBound {entries reference} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries reference)
    (source : EventBoundData entries) (same : source.experimentReference = reference) : EventBoundData entries :=
  ⟨reference,experiment,transportScopedEvent unique experiment same source.event,source.risk⟩

theorem alignEventBound_meaning {entries reference} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries reference)
    (source : EventBoundData entries) (same : source.experimentReference = reference) (world : World) :
    source.meaning unique world ↔ (alignEventBound unique experiment source same).meaning unique world := by
  rcases source with ⟨sourceRef,sourceExperiment,event,risk⟩
  change sourceRef = reference at same
  subst reference
  have views := experimentView_unique unique sourceExperiment experiment
  subst experiment
  rfl

structure InclusionData (entries : List Graph.Entry) where
  experimentReference : TypedRef "experiment"
  experiment : ExperimentView entries experimentReference
  first : ScopedEvent entries experiment
  second : ScopedEvent entries experiment
  scope : first.object.payload.value.parameterScope = second.object.payload.value.parameterScope
noncomputable def InclusionData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : InclusionData entries) (world : World) : Prop :=
  ∀ parameter,data.first.scopeMeaning unique world parameter → ∀ observations,
    data.first.success unique world parameter observations → data.second.success unique world parameter observations

def describeInclusion {entries input} (unique : Graph.UniqueEntries entries) : (proposition : TypedProposition entries [] input) →
    Option (PropositionDescription unique proposition (InclusionData entries) (InclusionData.meaning unique))
  | .eventInclusion _ _ first second sameExperiment sameScope sameCount scope secondScope firstGood secondGood =>
    some ⟨⟨first.object.payload.value.experiment,first.experiment,scopedEvent first scope firstGood,
      transportScopedEvent unique first.experiment sameExperiment (scopedEvent second secondScope secondGood),sameScope.symm⟩,by
      intro world
      simp only [propositionMeaning,InclusionData.meaning]
      apply forall_congr'
      intro parameter
      apply imp_congr Iff.rfl
      apply forall_congr'
      intro observations
      apply imp_congr Iff.rfl
      exact transportScopedEvent_success_target unique first.experiment sameExperiment
        (scopedEvent second secondScope secondGood) world parameter sameCount observations⟩
  | _ => none

#print axioms parameterContext_refs_equal
#print axioms observationContext_refs_equal
#print axioms transportScopedEvent_scope
#print axioms transportScopedEvent_success
#print axioms transportScopedEvent_success_target
#print axioms ScopedEvent.scope_coherent
#print axioms ScopedEvent.success_coherent
#print axioms ScopedEvent.scope_same_reference
#print axioms describeEventBound
#print axioms alignEventBound_meaning
#print axioms describeInclusion
end SciCert.Scientific.Methods
