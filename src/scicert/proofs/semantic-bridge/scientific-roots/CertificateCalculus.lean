import CertificateViews

namespace SciCert.Scientific.Roots
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims

noncomputable def assumptionClaim {entries} (unique : Graph.UniqueEntries entries)
    (reference : TypedRef "assumption") (world : World) : Prop :=
  ∃ view : AssumptionView entries reference,statementMeaning unique view.statement world
noncomputable def AssumptionsHold {entries} (unique : Graph.UniqueEntries entries)
    (references : List (TypedRef "assumption")) (world : World) : Prop :=
  ∀ reference ∈ references,assumptionClaim unique reference world
noncomputable def PremisesHold {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (references : List (TypedRef "certificate")) (world : World) : Prop :=
  ∀ reference ∈ references,certificateClaim unique approval reference world

theorem mem_canonicalRefs {kind} (reference : TypedRef kind) (references : List (TypedRef kind)) :
    reference ∈ canonicalRefs references ↔ reference ∈ references := by simp [canonicalRefs]

theorem assumptions_canonical {entries} (unique : Graph.UniqueEntries entries)
    (references : List (TypedRef "assumption")) (world : World) :
    AssumptionsHold unique (canonicalRefs references) world ↔ AssumptionsHold unique references world := by
  simp only [AssumptionsHold,mem_canonicalRefs]

theorem assumptions_append {entries} (unique : Graph.UniqueEntries entries)
    (first second : List (TypedRef "assumption")) (world : World) :
    AssumptionsHold unique (first++second) world ↔ AssumptionsHold unique first world ∧ AssumptionsHold unique second world := by
  constructor
  · intro holds
    exact ⟨fun r member => holds r (List.mem_append_left second member),
      fun r member => holds r (List.mem_append_right first member)⟩
  · rintro ⟨a,b⟩ r member
    rcases List.mem_append.mp member with left | right
    · exact a r left
    · exact b r right

def cutClosure (source replacement : List (TypedRef "assumption")) (discharged : TypedRef "assumption") :
    List (TypedRef "assumption") := canonicalRefs (source.filter (fun r => r != discharged) ++ replacement)

theorem cut_preserves_self_dependency (source replacement : List (TypedRef "assumption"))
    (discharged : TypedRef "assumption") (dependent : discharged ∈ replacement) :
    discharged ∈ cutClosure source replacement discharged := by
  apply (mem_canonicalRefs _ _).mpr
  exact List.mem_append_right _ dependent

/- A RuleLemma is a KERNEL CHECKED theorem about the actual decoded statements.
   It is internal proof evidence, never a producer JSON callback, an opaque
   proposition name or a solver success flag. The source-only readCertificate
   function cannot construct one. Registered numerical/statistical generators
   must discharge it before constructing an inference. Authority admission and
   method-specific witness consistency remain separate mandatory checks. -/
def RuleLemma {entries reference} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (view : CertificateView entries approval reference) : Prop :=
  ∀ world,AssumptionsHold unique (witnessAssumptions view.witness) world →
    PremisesHold unique approval view.active world →
    statementMeaning unique view.conclusion world

mutual
inductive ProofDAG (entries : List Graph.Entry) (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval) :
    TypedRef "certificate" → List (TypedRef "assumption") → Type where
  | inference {reference premiseAssumptions validationAssumptions}
      (view : CertificateView entries approval reference)
      (validated : PremiseDAG entries unique approval view.header.payload.value.premises validationAssumptions)
      (premises : PremiseDAG entries unique approval view.active premiseAssumptions)
      (notCut : isCut view.witness = false) (ruleProof : RuleLemma unique approval view) :
      ProofDAG entries unique approval reference
        (canonicalRefs (witnessAssumptions view.witness ++ premiseAssumptions))
  | cut {reference sourceRef replacementRef sourceAssumptions replacementAssumptions}
      (view : CertificateView entries approval reference)
      (assumptionRef : TypedRef "assumption")
      (hypothesis : AssumptionView entries assumptionRef)
      (sourceView : CertificateView entries approval sourceRef)
      (replacementView : CertificateView entries approval replacementRef)
      (witness : view.witness = .cut assumptionRef replacementRef sourceRef)
      (sourceOutput : view.header.payload.value.conclusion = sourceView.header.payload.value.conclusion)
      (replacementOutput : replacementView.header.payload.value.conclusion = hypothesis.object.payload.value.statement)
      (source : ProofDAG entries unique approval sourceRef sourceAssumptions)
      (replacement : ProofDAG entries unique approval replacementRef replacementAssumptions) :
      ProofDAG entries unique approval reference (cutClosure sourceAssumptions replacementAssumptions assumptionRef)

inductive PremiseDAG (entries : List Graph.Entry) (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval) :
    List (TypedRef "certificate") → List (TypedRef "assumption") → Type where
  | nil : PremiseDAG entries unique approval [] []
  | cons {reference references firstAssumptions restAssumptions}
      (first : ProofDAG entries unique approval reference firstAssumptions)
      (rest : PremiseDAG entries unique approval references restAssumptions) :
      PremiseDAG entries unique approval (reference::references) (canonicalRefs (firstAssumptions++restAssumptions))
end

theorem inference_sound {entries reference premiseAssumptions} (unique : Graph.UniqueEntries entries)
    (approval : EnvironmentApproval) (view : CertificateView entries approval reference)
    (ruleProof : RuleLemma unique approval view)
    (premises : ∀ world,AssumptionsHold unique premiseAssumptions world →
      PremisesHold unique approval view.active world)
    (world : World) (holds : AssumptionsHold unique (canonicalRefs (witnessAssumptions view.witness++premiseAssumptions)) world) :
    certificateClaim unique approval reference world := by
  obtain ⟨direct,inherited⟩ := (assumptions_append unique _ _ world).mp ((assumptions_canonical unique _ world).mp holds)
  exact ⟨view,ruleProof world direct (premises world inherited)⟩

theorem cut_sound {entries reference sourceRef replacementRef sourceAssumptions replacementAssumptions}
    (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (view : CertificateView entries approval reference) (assumptionRef : TypedRef "assumption")
    (hypothesis : AssumptionView entries assumptionRef)
    (sourceView : CertificateView entries approval sourceRef) (replacementView : CertificateView entries approval replacementRef)
    (sourceOutput : view.header.payload.value.conclusion = sourceView.header.payload.value.conclusion)
    (replacementOutput : replacementView.header.payload.value.conclusion = hypothesis.object.payload.value.statement)
    (source : ∀ world,AssumptionsHold unique sourceAssumptions world → certificateClaim unique approval sourceRef world)
    (replacement : ∀ world,AssumptionsHold unique replacementAssumptions world → certificateClaim unique approval replacementRef world)
    (world : World) (holds : AssumptionsHold unique (cutClosure sourceAssumptions replacementAssumptions assumptionRef) world) :
    certificateClaim unique approval reference world := by
  obtain ⟨remaining,replacementHolds⟩ := (assumptions_append unique _ _ world).mp
    ((assumptions_canonical unique _ world).mp holds)
  have replacementProof := (certificateClaim_view unique world replacementView).mp (replacement world replacementHolds)
  have hypothesisProof := (statementMeaning_refs_equal unique world replacementView.conclusion hypothesis.statement replacementOutput).mp replacementProof
  have sourceHolds : AssumptionsHold unique sourceAssumptions world := by
    intro r member
    by_cases same : r = assumptionRef
    · subst r
      exact ⟨hypothesis,hypothesisProof⟩
    · exact remaining r (List.mem_filter.mpr ⟨member,by simpa using same⟩)
  have sourceProof := (certificateClaim_view unique world sourceView).mp (source world sourceHolds)
  exact ⟨view,(statementMeaning_refs_equal unique world view.conclusion sourceView.conclusion sourceOutput).mpr sourceProof⟩

theorem premise_cons_sound {entries reference references firstAssumptions restAssumptions}
    (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (first : ∀ world,AssumptionsHold unique firstAssumptions world → certificateClaim unique approval reference world)
    (rest : ∀ world,AssumptionsHold unique restAssumptions world → PremisesHold unique approval references world)
    (world : World) (holds : AssumptionsHold unique (canonicalRefs (firstAssumptions++restAssumptions)) world) :
    PremisesHold unique approval (reference::references) world := by
  obtain ⟨fh,rh⟩ := (assumptions_append unique _ _ world).mp ((assumptions_canonical unique _ world).mp holds)
  intro r member
  rcases List.mem_cons.mp member with same | tail
  · subst r; exact first world fh
  · exact rest world rh r tail

mutual
def ProofDAG.sound {entries unique approval} : {reference : TypedRef "certificate"} →
    {assumptions : List (TypedRef "assumption")} → ProofDAG entries unique approval reference assumptions →
    ∀ world,AssumptionsHold unique assumptions world → certificateClaim unique approval reference world
  | _,_,.inference view _ premises _ ruleProof => inference_sound unique approval view ruleProof (PremiseDAG.sound premises)
  | _,_,.cut view ref hypothesis sv rv _ so ro source replacement =>
      cut_sound unique approval view ref hypothesis sv rv so ro (ProofDAG.sound source) (ProofDAG.sound replacement)

def PremiseDAG.sound {entries unique approval} : {references : List (TypedRef "certificate")} →
    {assumptions : List (TypedRef "assumption")} → PremiseDAG entries unique approval references assumptions →
    ∀ world,AssumptionsHold unique assumptions world → PremisesHold unique approval references world
  | _,_,.nil => by intro world _ reference member; cases member
  | _,_,.cons first rest => premise_cons_sound unique approval (ProofDAG.sound first) (PremiseDAG.sound rest)
end

#print axioms mem_canonicalRefs
#print axioms assumptions_canonical
#print axioms assumptions_append
#print axioms cut_preserves_self_dependency
#print axioms inference_sound
#print axioms cut_sound
#print axioms premise_cons_sound
#print axioms ProofDAG.sound
#print axioms PremiseDAG.sound
end SciCert.Scientific.Roots
