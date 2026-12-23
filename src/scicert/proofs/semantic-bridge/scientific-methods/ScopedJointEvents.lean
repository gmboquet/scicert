import ScopedEvents

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

noncomputable def scopedFailures {entries experimentRef} {experiment : ExperimentView entries experimentRef}
    (unique : Graph.UniqueEntries entries) (world : World) : List (ScopedEvent entries experiment) →
    SciCert.Bernoulli.Parameter → Set (Fin experiment.object.payload.value.count.val → Bool)
  | [],_ => ∅
  | event::rest,parameter => {data | ¬ event.success unique world parameter data} ∪ scopedFailures unique world rest parameter

def scopedEvents {entries experimentRef} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries experimentRef)
    {scope : TypedRef "statement"} : {references : List (TypedRef "event")} →
    TypedEvents entries experimentRef scope experiment.object.payload.value.count.val references → List (ScopedEvent entries experiment)
  | _,.nil => []
  | _,.cons _ event sameExperiment _ _ sourceScope predicate rest =>
    transportScopedEvent unique experiment sameExperiment (scopedEvent event sourceScope predicate)::scopedEvents unique experiment rest

theorem scopedEvents_failures {entries experimentRef} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries experimentRef)
    {scope : TypedRef "statement"} : {references : List (TypedRef "event")} →
    (events : TypedEvents entries experimentRef scope experiment.object.payload.value.count.val references) →
    ∀ world parameter,eventFailures unique world events parameter = scopedFailures unique world (scopedEvents unique experiment events) parameter
  | _,.nil,_,_ => rfl
  | _,.cons _ event sameExperiment _ sameCount sourceScope predicate rest,world,parameter => by
    simp only [eventFailures,scopedEvents,scopedFailures]
    congr 1
    · ext data
      exact not_congr (transportScopedEvent_success_target unique experiment sameExperiment
        (scopedEvent event sourceScope predicate) world parameter sameCount data)
    · exact scopedEvents_failures unique experiment rest world parameter

theorem scopedEvents_references {entries experimentRef} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries experimentRef)
    {scope : TypedRef "statement"} : {references : List (TypedRef "event")} →
    (events : TypedEvents entries experimentRef scope experiment.object.payload.value.count.val references) →
    (scopedEvents unique experiment events).map (fun event => event.reference) = references
  | _,.nil => rfl
  | _,.cons _ _ _ _ _ _ _ rest => by
    simp only [scopedEvents,List.map_cons,transportScopedEvent,scopedEvent]
    rw [scopedEvents_references unique experiment rest]

theorem scopedEvents_scope {entries experimentRef} (unique : Graph.UniqueEntries entries) (experiment : ExperimentView entries experimentRef)
    {scope : TypedRef "statement"} : {references : List (TypedRef "event")} →
    (events : TypedEvents entries experimentRef scope experiment.object.payload.value.count.val references) →
    ∀ event ∈ scopedEvents unique experiment events,event.object.payload.value.parameterScope = scope
  | _,.nil,_,member => by cases member
  | _,.cons _ _ _ sameScope _ _ _ rest,event,member => by
    rcases List.mem_cons.mp member with head | tail
    · subst event
      exact sameScope
    · exact scopedEvents_scope unique experiment rest event tail

structure JointData (entries : List Graph.Entry) where
  experimentReference : TypedRef "experiment"
  experiment : ExperimentView entries experimentReference
  scopeReference : TypedRef "statement"
  scope : StatementView entries scopeReference
  scopeContext : scope.data.context = parameterContext experiment
  scopeProposition : TypedProposition entries (parameterContext experiment) (propositionValue scope.data.proposition)
  events : List (ScopedEvent entries experiment)
  sameScope : ∀ event ∈ events,event.object.payload.value.parameterScope = scopeReference
  nonempty : events ≠ []
  risk : Rat
noncomputable def JointData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : JointData entries) (world : World) : Prop :=
  ∀ parameter,propositionMeaning unique world data.scopeProposition (parameterEnv data.experiment parameter) →
    (experimentLaw data.experiment parameter).real (scopedFailures unique world data.events parameter) ≤ (data.risk : ℝ)

def describeJoint {entries input} (unique : Graph.UniqueEntries entries) : (proposition : TypedProposition entries [] input) →
    Option (PropositionDescription unique proposition (JointData entries) (JointData.meaning unique))
  | .jointFailure firstRef first scope tail events risk => do
    let value ← reflectQuantity risk
    let normalized := scopedEvents unique first.experiment events
    have nonempty : normalized ≠ [] := by
      intro empty
      have refs := scopedEvents_references unique first.experiment events
      dsimp only [normalized] at empty
      rw [empty] at refs
      cases refs
    some ⟨⟨first.object.payload.value.experiment,first.experiment,first.object.payload.value.parameterScope,first.scope,
      first.scopeContext,scope,normalized,scopedEvents_scope unique first.experiment events,nonempty,value.value⟩,by
      intro world
      simp only [propositionMeaning,JointData.meaning,value.meaning (Guards.emptyEnv realModel)]
      apply forall_congr'
      intro parameter
      rw [scopedEvents_failures unique first.experiment events world parameter]⟩
  | _ => none

#print axioms scopedEvents_failures
#print axioms scopedEvents_references
#print axioms scopedEvents_scope
#print axioms describeJoint
end SciCert.Scientific.Methods
