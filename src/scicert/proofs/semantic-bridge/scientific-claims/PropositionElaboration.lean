import ScientificPropositions

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

def elaborateChildren {entries Γ}
    (child : ∀ p : RawProposition, Option (TypedProposition entries Γ (propositionValue p))) :
    (items : List RawProposition) → Option (TypedPropositions entries Γ (items.map propositionValue))
  | [] => some .nil
  | p::ps => do
    let head ← child p
    let tail ← elaborateChildren child ps
    some (.cons head tail)

def elaborateEvents {entries} (fuel : Nat)
    (child : ∀ Γ p,Option (TypedProposition entries Γ (propositionValue p)))
    (experiment : TypedRef "experiment") (parameterScope : TypedRef "statement") (count : Nat) :
    (references : List (TypedRef "event")) → Option (TypedEvents entries experiment parameterScope count references)
  | [] => some .nil
  | reference::rest => do
    let event ← readEvent fuel entries reference
    if sameExperiment : event.object.payload.value.experiment = experiment then
      if sameScope : event.object.payload.value.parameterScope = parameterScope then
        if sameCount : event.experiment.object.payload.value.count.val = count then
          let scope ← child (parameterContext event.experiment) event.scope.data.proposition
          let predicate ← child (observationContext event.experiment) event.predicate.data.proposition
          let tail ← elaborateEvents fuel child experiment parameterScope count rest
          some (.cons reference event sameExperiment sameScope sameCount scope predicate tail)
        else none
      else none
    else none

def buildProposition (fuel : Nat) (entries : List Graph.Entry)
    (child : ∀ Γ p,Option (TypedProposition entries Γ (propositionValue p)))
    (Γ : Context) (raw : RawProposition) : Option ((input : Json) × TypedProposition entries Γ input) :=
  match raw with
  | .truth => some ⟨_,.truth⟩
  | .falsity => some ⟨_,.falsity⟩
  | .conjunction items => do
    if arity : 2 ≤ (items.map propositionValue).length then
      let children ← elaborateChildren (child Γ) items
      some ⟨_,.conjunction arity children⟩
    else none
  | .disjunction items => do
    if arity : 2 ≤ (items.map propositionValue).length then
      let children ← elaborateChildren (child Γ) items
      some ⟨_,.disjunction arity children⟩
    else none
  | .implication a b => do
    let a ← child Γ a
    let b ← child Γ b
    some ⟨_,.implication a b⟩
  | .universal binder body =>
    if valid : BinderValid binder then do
      let body ← child (binder::Γ) body
      some ⟨_,.universal binder valid body⟩
    else none
  | .existential binder body =>
    if valid : BinderValid binder then do
      let body ← child (binder::Γ) body
      some ⟨_,.existential binder valid body⟩
    else none
  | .atom .falseAcceptance [source,threshold,risk] => do
    let origin ← readCoverageOrigin fuel entries source
    let threshold ← readTerm fuel Γ (.quantity (coverageUnit origin.claim)) threshold
    let risk ← readTerm fuel Γ (.quantity dimensionless) risk
    some ⟨_,.falseAcceptance origin threshold risk⟩
  | .atom .eventFailure [event,risk] => do
    let reference ← readObject "event" event
    let event ← readEvent fuel entries reference
    let scope ← child (parameterContext event.experiment) event.scope.data.proposition
    let predicate ← child (observationContext event.experiment) event.predicate.data.proposition
    let risk ← readTerm fuel Γ (.quantity dimensionless) risk
    some ⟨_,.eventFailure reference event scope predicate risk⟩
  | .atom .eventInclusion [a,b] => do
    let ar ← readObject "event" a
    let br ← readObject "event" b
    let a ← readEvent fuel entries ar
    let b ← readEvent fuel entries br
    if sameExperiment : b.object.payload.value.experiment = a.object.payload.value.experiment then
      if sameScope : b.object.payload.value.parameterScope = a.object.payload.value.parameterScope then
        if sameCount : b.experiment.object.payload.value.count.val = a.experiment.object.payload.value.count.val then
          let scope ← child (parameterContext a.experiment) a.scope.data.proposition
          let secondScope ← child (parameterContext b.experiment) b.scope.data.proposition
          let firstPredicate ← child (observationContext a.experiment) a.predicate.data.proposition
          let secondPredicate ← child (observationContext b.experiment) b.predicate.data.proposition
          some ⟨_,.eventInclusion ar br a b sameExperiment sameScope sameCount scope secondScope firstPredicate secondPredicate⟩
        else none
      else none
    else none
  | .atom .jointFailure args => do
    let riskArg ← args.getLast?
    let eventArgs := args.dropLast
    let references ← eventArgs.mapM (readObject "event")
    match references with
    | [] => none
    | firstRef::tail => do
      let first ← readEvent fuel entries firstRef
      let scope ← child (parameterContext first.experiment) first.scope.data.proposition
      let events ← elaborateEvents fuel child
        first.object.payload.value.experiment first.object.payload.value.parameterScope
        first.experiment.object.payload.value.count.val (firstRef::tail)
      let risk ← readTerm fuel Γ (.quantity dimensionless) riskArg
      some ⟨_,.jointFailure firstRef first scope tail events risk⟩
  | .atom _ _ => do
    let core ← buildCoreAtom fuel entries Γ raw
    some ⟨_,.core core.2⟩

def elaborateProposition : (fuel : Nat) → (entries : List Graph.Entry) → (Γ : Context) →
    (raw : RawProposition) → Option (TypedProposition entries Γ (propositionValue raw))
  | 0,_,_,_ => none
  | fuel+1,entries,Γ,raw => do
    let result ← buildProposition fuel entries (elaborateProposition fuel entries) Γ raw
    if original : result.1 = propositionValue raw then some (original ▸ result.2) else none

structure TypedStatement (entries : List Graph.Entry) (reference : TypedRef "statement") where
  source : StatementView entries reference
  proposition : TypedProposition entries source.data.context (propositionValue source.data.proposition)
def elaborateStatement (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "statement") :
    Option (TypedStatement entries reference) := do
  let source ← readStatement fuel entries reference
  let proposition ← elaborateProposition fuel entries source.data.context source.data.proposition
  some ⟨source,proposition⟩

theorem typedStatement_exact_source {entries reference} (s : TypedStatement entries reference) :
    s.source.entry.object.payload = statementValue s.source.data ∧
    Nonempty (TypedProposition entries s.source.data.context (propositionValue s.source.data.proposition)) :=
  ⟨s.source.source,⟨s.proposition⟩⟩

#print axioms typedStatement_exact_source
end SciCert.Scientific.Claims
