import ClaimContexts

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

def logicalInput (tag : String) (items : List Json) : Json :=
  .object [("items",.array items),("tag",.string tag)]
def quantifiedInput (tag : String) (b : Binder) (body : Json) : Json :=
  .object [("binder",binderValue b),("body",body),("tag",.string tag)]

mutual
inductive TypedProposition (entries : List Graph.Entry) : Context → Json → Type where
  | core {Γ input} (atom : CoreAtom entries Γ input) : TypedProposition entries Γ input
  | truth {Γ} : TypedProposition entries Γ (.object [("tag",.string "true")])
  | falsity {Γ} : TypedProposition entries Γ (.object [("tag",.string "false")])
  | conjunction {Γ items} (arity : 2 ≤ items.length) (children : TypedPropositions entries Γ items) :
      TypedProposition entries Γ (logicalInput "and" items)
  | disjunction {Γ items} (arity : 2 ≤ items.length) (children : TypedPropositions entries Γ items) :
      TypedProposition entries Γ (logicalInput "or" items)
  | implication {Γ a b} (premise : TypedProposition entries Γ a) (conclusion : TypedProposition entries Γ b) :
      TypedProposition entries Γ (.object [("conclusion",b),("premise",a),("tag",.string "implies")])
  | universal {Γ body} (binder : Binder) (valid : BinderValid binder)
      (proposition : TypedProposition entries (binder::Γ) body) :
      TypedProposition entries Γ (quantifiedInput "forall" binder body)
  | existential {Γ body} (binder : Binder) (valid : BinderValid binder)
      (proposition : TypedProposition entries (binder::Γ) body) :
      TypedProposition entries Γ (quantifiedInput "exists" binder body)
  | falseAcceptance {Γ} (origin : CoverageOrigin entries)
      (threshold : CheckedTerm Γ (.quantity (coverageUnit origin.claim))) (risk : CheckedTerm Γ (.quantity dimensionless)) :
      TypedProposition entries Γ (atomInput .falseAcceptance [objectArgument origin.reference,termArgument threshold,termArgument risk])
  | eventFailure {Γ} (reference : TypedRef "event") (event : EventView entries reference)
      (scope : TypedProposition entries (parameterContext event.experiment) (propositionValue event.scope.data.proposition))
      (predicate : TypedProposition entries (observationContext event.experiment) (propositionValue event.predicate.data.proposition))
      (risk : CheckedTerm Γ (.quantity dimensionless)) :
      TypedProposition entries Γ (atomInput .eventFailure [objectArgument reference,termArgument risk])
  | eventInclusion {Γ} (firstRef secondRef : TypedRef "event")
      (first : EventView entries firstRef) (second : EventView entries secondRef)
      (sameExperiment : second.object.payload.value.experiment = first.object.payload.value.experiment)
      (sameScope : second.object.payload.value.parameterScope = first.object.payload.value.parameterScope)
      (sameCount : second.experiment.object.payload.value.count.val = first.experiment.object.payload.value.count.val)
      (scope : TypedProposition entries (parameterContext first.experiment) (propositionValue first.scope.data.proposition))
      (secondScope : TypedProposition entries (parameterContext second.experiment) (propositionValue second.scope.data.proposition))
      (firstPredicate : TypedProposition entries (observationContext first.experiment) (propositionValue first.predicate.data.proposition))
      (secondPredicate : TypedProposition entries (observationContext second.experiment) (propositionValue second.predicate.data.proposition)) :
      TypedProposition entries Γ (atomInput .eventInclusion [objectArgument firstRef,objectArgument secondRef])
  | jointFailure {Γ} (firstRef : TypedRef "event") (first : EventView entries firstRef)
      (scope : TypedProposition entries (parameterContext first.experiment) (propositionValue first.scope.data.proposition))
      (tail : List (TypedRef "event"))
      (events : TypedEvents entries first.object.payload.value.experiment first.object.payload.value.parameterScope
        first.experiment.object.payload.value.count.val (firstRef::tail))
      (risk : CheckedTerm Γ (.quantity dimensionless)) :
      TypedProposition entries Γ (atomInput .jointFailure ((firstRef::tail).map objectArgument ++ [termArgument risk]))

inductive TypedPropositions (entries : List Graph.Entry) : Context → List Json → Type where
  | nil {Γ} : TypedPropositions entries Γ []
  | cons {Γ input rest} (head : TypedProposition entries Γ input) (tail : TypedPropositions entries Γ rest) :
      TypedPropositions entries Γ (input::rest)

inductive TypedEvents (entries : List Graph.Entry) : TypedRef "experiment" →
    TypedRef "statement" → Nat → List (TypedRef "event") → Type where
  | nil {experiment parameterScope count} : TypedEvents entries experiment parameterScope count []
  | cons {experiment parameterScope count rest} (reference : TypedRef "event") (event : EventView entries reference)
      (sameExperiment : event.object.payload.value.experiment = experiment)
      (sameScope : event.object.payload.value.parameterScope = parameterScope)
      (sameCount : event.experiment.object.payload.value.count.val = count)
      (scope : TypedProposition entries (parameterContext event.experiment) (propositionValue event.scope.data.proposition))
      (predicate : TypedProposition entries (observationContext event.experiment) (propositionValue event.predicate.data.proposition))
      (tail : TypedEvents entries experiment parameterScope count rest) :
      TypedEvents entries experiment parameterScope count (reference::rest)
end

end SciCert.Scientific.Claims
