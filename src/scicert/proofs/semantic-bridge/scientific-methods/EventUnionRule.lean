import ScopedJointEvents

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates MeasureTheory

inductive BoundedEvents (entries : List Graph.Entry) (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (premises : List (TypedRef "certificate")) {experimentRef : TypedRef "experiment"}
    (experiment : ExperimentView entries experimentRef) : List (ScopedEvent entries experiment) → Rat → Type where
  | nil : BoundedEvents entries unique approval premises experiment [] 0
  | cons {events total} (event : ScopedEvent entries experiment) (risk : Rat) (nonnegative : 0 ≤ risk)
      (bound : ∀ world,PremisesHold unique approval premises world → ∀ parameter,event.scopeMeaning unique world parameter →
        (experimentLaw experiment parameter).real {data | ¬ event.success unique world parameter data} ≤ (risk : ℝ))
      (rest : BoundedEvents entries unique approval premises experiment events total) :
      BoundedEvents entries unique approval premises experiment (event::events) (risk+total)

theorem BoundedEvents.total_nonnegative {entries unique approval premises experimentRef}
    {experiment : ExperimentView entries experimentRef} : {events : List (ScopedEvent entries experiment)} → {total : Rat} →
    BoundedEvents entries unique approval premises experiment events total → 0 ≤ total
  | _,_,.nil => le_refl 0
  | _,_,.cons _ _ nonnegative _ rest => add_nonneg nonnegative (BoundedEvents.total_nonnegative rest)

theorem BoundedEvents.union_bound {entries unique approval premises experimentRef}
    {experiment : ExperimentView entries experimentRef} : {events : List (ScopedEvent entries experiment)} → {total : Rat} →
    (certificate : BoundedEvents entries unique approval premises experiment events total) → ∀ world,
    PremisesHold unique approval premises world → ∀ parameter,
    (∀ event ∈ events,event.scopeMeaning unique world parameter) →
    (experimentLaw experiment parameter).real (scopedFailures unique world events parameter) ≤ (total : ℝ)
  | _,_,.nil,_,_,_,_ => by simp [scopedFailures]
  | _,_,.cons event risk _ bound rest,world,proved,parameter,scopes => by
    have firstBound := bound world proved parameter (scopes event (List.mem_cons_self))
    have restBound := BoundedEvents.union_bound rest world proved parameter
      (fun event member => scopes event (List.mem_cons_of_mem _ member))
    exact (measureReal_union_le _ _).trans (by simpa only [Rat.cast_add] using add_le_add firstBound restBound)

theorem BoundedEvents.capped_bound {entries unique approval premises experimentRef}
    {experiment : ExperimentView entries experimentRef} {events : List (ScopedEvent entries experiment)} {total : Rat}
    (certificate : BoundedEvents entries unique approval premises experiment events total) (world : World)
    (proved : PremisesHold unique approval premises world) (parameter : SciCert.Bernoulli.Parameter)
    (scopes : ∀ event ∈ events,event.scopeMeaning unique world parameter) :
    (experimentLaw experiment parameter).real (scopedFailures unique world events parameter) ≤ ((min 1 total : Rat) : ℝ) := by
  have probability : (experimentLaw experiment parameter).real (scopedFailures unique world events parameter) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have capped := le_min probability (certificate.union_bound world proved parameter scopes)
  simpa only [Rat.cast_min,Rat.cast_one] using capped

theorem bound_for_scoped_event {entries experimentRef} (unique : Graph.UniqueEntries entries)
    (experiment : ExperimentView entries experimentRef) (source : EventBoundData entries)
    (sameExperiment : source.experimentReference = experimentRef) (event : ScopedEvent entries experiment)
    (sameEvent : source.event.reference = event.reference) (risk : Rat) (budget : source.risk ≤ risk)
    (world : World) (proof : source.meaning unique world) : ∀ parameter,event.scopeMeaning unique world parameter →
    (experimentLaw experiment parameter).real {data | ¬ event.success unique world parameter data} ≤ (risk : ℝ) := by
  let normalized := alignEventBound unique experiment source sameExperiment
  have bound := (alignEventBound_meaning unique experiment source sameExperiment world).mp proof
  intro parameter scope
  have actualScope := (ScopedEvent.scope_same_reference unique world normalized.event event sameEvent parameter).mpr scope
  have actualBound := bound parameter actualScope
  have sets : {data | ¬ normalized.event.success unique world parameter data} =
      {data | ¬ event.success unique world parameter data} := by
    ext data
    exact not_congr (ScopedEvent.success_coherent unique world normalized.event event sameEvent parameter data)
  rw [sets] at actualBound
  have realBudget : (source.risk : ℝ) ≤ (risk : ℝ) := by exact_mod_cast budget
  exact actualBound.trans realBudget

def validateUnionAtom {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (_view : CertificateView entries approval reference) (goal : JointData entries) (atomRef : TypedRef "risk-atom") :
    Option RiskAtomData := do
  let atom ← resolveObject entries "risk-atom" riskAtomCodec atomRef
  let source ← readClosedCertificate fuel entries approval atom.payload.value.bound
  let described ← describeEventBound unique source.claim.proposition
  if _event : described.data.event.reference = atom.payload.value.event then
   if _risk : described.data.risk = atom.payload.value.failure.value then
    if _experiment : described.data.experimentReference = goal.experimentReference then
     if _scope : described.data.event.object.payload.value.parameterScope = goal.scopeReference then some atom.payload.value
     else none
    else none
   else none
  else none

def certifyEventBounds {entries approval reference experimentRef} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (experiment : ExperimentView entries experimentRef)
    (chosen : List RiskAtomData) : (events : List (ScopedEvent entries experiment)) →
    Option ((total : Rat) × BoundedEvents entries unique approval view.active experiment events total)
  | [] => some ⟨0,.nil⟩
  | event::events => do
    let atom ← chosen.find? (fun atom => atom.event == event.reference)
    let source ← readClosedCertificate fuel entries approval atom.bound
    let described ← describeEventBound unique source.claim.proposition
    if member : atom.bound ∈ view.active then
     if experimentSame : described.data.experimentReference = experimentRef then
      if eventSame : described.data.event.reference = event.reference then
       if budget : described.data.risk ≤ atom.failure.value then
        if nonnegative : 0 ≤ atom.failure.value then
         let rest ← certifyEventBounds fuel unique view experiment chosen events
         some ⟨_,.cons event atom.failure.value nonnegative (by
           intro world premises
           have actual := described.coherent world |>.mp (closedCertificate_premise unique world source view.active member premises)
           exact bound_for_scoped_event unique experiment described.data experimentSame event eventSame atom.failure.value budget world actual) rest.2⟩
        else none
       else none
      else none
     else none
    else none

theorem joint_from_bounds {entries approval reference} (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (goal : JointData entries) (total : Rat)
    (bounds : BoundedEvents entries unique approval view.active goal.experiment goal.events total)
    (budget : goal.risk = min 1 total) (world : World) (premises : PremisesHold unique approval view.active world) :
    goal.meaning unique world := by
  intro parameter scope
  have scopes : ∀ event ∈ goal.events,event.scopeMeaning unique world parameter := by
    intro event member
    have same := (goal.sameScope event member)
    exact (propositionMeaning_coherent unique world event.scopeProposition goal.scopeProposition
      (statementView_proposition_refs_equal unique event.scope goal.scope same) (parameterEnv goal.experiment parameter)).mpr scope
  have bound := bounds.capped_bound world premises parameter scopes
  simpa only [budget] using bound

def certifyEventUnion {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (atoms : List (TypedRef "risk-atom")) :
    Option (PLift (RuleLemma unique approval view)) := do
  let goal ← closeStatement view.conclusion
  let described ← describeJoint unique goal.proposition
  let values ← atoms.mapM (validateUnionAtom fuel unique view described.data)
  let chosen := (values.foldl insertRisk []).mergeSort (fun a b => decide (a.event.raw.digest ≤ b.event.raw.digest))
  if _events : described.data.events.map (fun event => event.reference) = chosen.map (fun atom => atom.event) then
   let bounded ← certifyEventBounds fuel unique view described.data.experiment chosen described.data.events
   if _sum : bounded.1 = (chosen.map (fun atom => atom.failure.value)).sum then
    if budget : described.data.risk = min 1 bounded.1 then
     some ⟨liftClosedRule unique view goal (by
       intro world _ premises
       exact (described.coherent world).mpr (joint_from_bounds unique view described.data bounded.1 bounded.2 budget world premises))⟩
    else none
   else none
  else none

#print axioms BoundedEvents.total_nonnegative
#print axioms BoundedEvents.union_bound
#print axioms BoundedEvents.capped_bound
#print axioms bound_for_scoped_event
#print axioms certifyEventBounds
#print axioms joint_from_bounds
#print axioms certifyEventUnion
end SciCert.Scientific.Methods
