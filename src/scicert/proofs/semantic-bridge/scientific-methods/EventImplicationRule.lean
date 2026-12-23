import ScopedEvents

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

/- All three events are normalized to ONE source-identified experiment. The
   inclusion is success(source) -> success(destination); failure risk therefore
   flows to the destination, never in the opposite direction. -/
theorem inclusion_transports_bound {entries} (unique : Graph.UniqueEntries entries)
    (source goal : EventBoundData entries) (inclusion : InclusionData entries)
    (sourceExperiment : source.experimentReference = inclusion.experimentReference)
    (goalExperiment : goal.experimentReference = inclusion.experimentReference)
    (sourceEvent : source.event.reference = inclusion.first.reference)
    (goalEvent : goal.event.reference = inclusion.second.reference)
    (budget : source.risk ≤ goal.risk) (world : World)
    (sourceProof : source.meaning unique world) (inclusionProof : inclusion.meaning unique world) :
    goal.meaning unique world := by
  let normalizedSource := alignEventBound unique inclusion.experiment source sourceExperiment
  let normalizedGoal := alignEventBound unique inclusion.experiment goal goalExperiment
  have bound := (alignEventBound_meaning unique inclusion.experiment source sourceExperiment world).mp sourceProof
  apply (alignEventBound_meaning unique inclusion.experiment goal goalExperiment world).mpr
  intro parameter scope
  have secondScope := (ScopedEvent.scope_same_reference unique world normalizedGoal.event inclusion.second goalEvent parameter).mp scope
  have firstScope := (ScopedEvent.scope_coherent unique world inclusion.first inclusion.second inclusion.scope parameter).mpr secondScope
  have sourceScope := (ScopedEvent.scope_same_reference unique world normalizedSource.event inclusion.first sourceEvent parameter).mpr firstScope
  have sourceBound := bound parameter sourceScope
  have sets : {observations | normalizedSource.event.success unique world parameter observations} ⊆
      {observations | normalizedGoal.event.success unique world parameter observations} := by
    intro observations success
    have firstGood := (ScopedEvent.success_coherent unique world normalizedSource.event inclusion.first sourceEvent parameter observations).mp success
    have secondGood := inclusionProof parameter firstScope observations firstGood
    exact (ScopedEvent.success_coherent unique world normalizedGoal.event inclusion.second goalEvent parameter observations).mpr secondGood
  have destinationBound := SciCert.EventBounds.success_inclusion (experimentLaw inclusion.experiment parameter) _ _
    (source.risk : ℝ) sets sourceBound
  have risk : (source.risk : ℝ) ≤ (goal.risk : ℝ) := by exact_mod_cast budget
  exact destinationBound.trans risk

def certifyEventImplication {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (destination : TypedRef "event")
    (implication : TypedRef "certificate") (atomRef : TypedRef "risk-atom") : Option (PLift (RuleLemma unique approval view)) := do
  let goal ← closeStatement view.conclusion
  let described ← describeEventBound unique goal.proposition
  if _destination : described.data.event.reference = destination then
   let atom ← resolveObject entries "risk-atom" riskAtomCodec atomRef
   let source ← readClosedCertificate fuel entries approval atom.payload.value.bound
   let sourceBound ← describeEventBound unique source.claim.proposition
   let transport ← readClosedCertificate fuel entries approval implication
   let included ← describeInclusion unique transport.claim.proposition
   if boundMember : atom.payload.value.bound ∈ view.active then
    if implicationMember : implication ∈ view.active then
     if _atomEvent : sourceBound.data.event.reference = atom.payload.value.event then
      if _atomRisk : sourceBound.data.risk = atom.payload.value.failure.value then
       if _goalRisk : described.data.risk = atom.payload.value.failure.value then
        if sourceExperiment : sourceBound.data.experimentReference = included.data.experimentReference then
         if goalExperiment : described.data.experimentReference = included.data.experimentReference then
          if sourceEvent : sourceBound.data.event.reference = included.data.first.reference then
           if goalEvent : described.data.event.reference = included.data.second.reference then
            if budget : sourceBound.data.risk ≤ described.data.risk then
             some ⟨liftClosedRule unique view goal (by
               intro world _ premises
               have bound := sourceBound.coherent world |>.mp (closedCertificate_premise unique world source view.active boundMember premises)
               have inclusion := included.coherent world |>.mp (closedCertificate_premise unique world transport view.active implicationMember premises)
               exact (described.coherent world).mpr (inclusion_transports_bound unique sourceBound.data described.data included.data
                 sourceExperiment goalExperiment sourceEvent goalEvent budget world bound inclusion))⟩
            else none
           else none
          else none
         else none
        else none
       else none
      else none
     else none
    else none
   else none
  else none

#print axioms inclusion_transports_bound
#print axioms certifyEventImplication
end SciCert.Scientific.Methods
