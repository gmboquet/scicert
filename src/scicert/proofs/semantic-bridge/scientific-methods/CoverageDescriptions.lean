import NumericalDescriptions

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

structure DiscrepancyData (entries : List Graph.Entry) where
  reference : TypedRef "model"
  model : MeanModel entries reference
  target : TypedRef "physical-target"
  bound : Rat
noncomputable def DiscrepancyData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : DiscrepancyData entries) (world : World) : Prop :=
  SciCert.Semantics.discrepancy (modelCoefficient unique data.model.model data.model.stable) (world data.target.raw) (data.bound : ℝ)

def describeDiscrepancy {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (DiscrepancyData entries) (DiscrepancyData.meaning unique))
  | .discrepancy reference model target _ _ bound => do
    let value ← reflectQuantity bound
    some ⟨⟨reference,model,target,value.value⟩,by
      intro world
      simp only [coreMeaning,DiscrepancyData.meaning,value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

structure PhysicalData (entries : List Graph.Entry) where
  reference : TypedRef "procedure"
  procedure : MeanProcedure entries reference
  target : TypedRef "physical-target"
  bound : Rat
noncomputable def PhysicalData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : PhysicalData entries) (world : World) : Prop :=
  SciCert.Semantics.physicalCoverage data.procedure.procedure.experiment.object.payload.value.count.val
    (modelCoefficient unique data.procedure.procedure.experiment.model data.procedure.stable)
    (procedureLower data.procedure.procedure) (procedureUpper data.procedure.procedure) (procedureNumerical data.procedure.procedure)
    (procedureRadius data.procedure.procedure) (world data.target.raw) (data.bound : ℝ) (procedureFailure data.procedure.procedure)

def describePhysical {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (PhysicalData entries) (PhysicalData.meaning unique))
  | .physicalCoverage reference procedure target _ _ bound => do
    let value ← reflectQuantity bound
    some ⟨⟨reference,procedure,target,value.value⟩,by
      intro world
      simp only [coreMeaning,PhysicalData.meaning,value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

/- A coverage-valued certificate argument is interpreted by its actual source
   conclusion, independent of whether assume, cut or a numerical rule proved it. -/
def coverageProposition {entries} (claim : CoverageClaim entries) : TypedProposition entries [] (coverageInput claim) :=
  match claim with
  | ⟨reference,procedure,.model⟩ => .core (.meanCoverage reference procedure)
  | ⟨reference,procedure,.physical target object unit discrepancy⟩ =>
      .core (.physicalCoverage reference procedure target object unit discrepancy)
noncomputable def coverageMeaning {entries} (unique : Graph.UniqueEntries entries) (world : World) (claim : CoverageClaim entries) : Prop :=
  propositionMeaning unique world (coverageProposition claim) (Guards.emptyEnv realModel)

theorem coverageOrigin_proven {entries approval} (unique : Graph.UniqueEntries entries) (world : World)
    (origin : CoverageOrigin entries) (proof : certificateClaim unique approval origin.reference world) :
    coverageMeaning unique world origin.claim := by
  obtain ⟨view,proof⟩ := proof
  have headers := boundObject_unique unique view.header origin.header
  have refs := congrArg (fun h => h.payload.value.conclusion) headers
  have contexts := (statementView_context_refs_equal unique view.conclusion.source origin.conclusion refs).trans origin.context
  let closed := transportProposition view.conclusion.proposition contexts
  have universal := (transportProposition_meaning unique world view.conclusion.proposition contexts).mp proof
  have actual := (closedFormula_empty unique world closed).mp universal
  have source := (statementView_proposition_refs_equal unique view.conclusion.source origin.conclusion refs).trans origin.source
  exact (propositionMeaning_coherent unique world closed (coverageProposition origin.claim) source (Guards.emptyEnv realModel)).mp actual

structure PropositionDescription {entries input} (unique : Graph.UniqueEntries entries)
    (proposition : TypedProposition entries [] input) (α : Type) (meaning : α → World → Prop) where
  data : α
  coherent : ∀ world,propositionMeaning unique world proposition (Guards.emptyEnv realModel) ↔ meaning data world

structure DecisionData (entries : List Graph.Entry) where
  origin : CoverageOrigin entries
  threshold : Rat
  risk : Rat
noncomputable def DecisionData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : DecisionData entries) (world : World) : Prop :=
  decisionMeaning unique world data.origin.claim (data.threshold : ℝ) (data.risk : ℝ)

def describeDecision {entries input} (unique : Graph.UniqueEntries entries) : (proposition : TypedProposition entries [] input) →
    Option (PropositionDescription unique proposition (DecisionData entries) (DecisionData.meaning unique))
  | .falseAcceptance origin threshold risk => do
    let t ← reflectQuantity threshold
    let r ← reflectQuantity risk
    some ⟨⟨origin,t.value,r.value⟩,by
      intro world
      simp only [propositionMeaning,DecisionData.meaning,decisionMeaning,t.meaning (Guards.emptyEnv realModel),r.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

#print axioms describeDiscrepancy
#print axioms describePhysical
#print axioms coverageOrigin_proven
#print axioms describeDecision
end SciCert.Scientific.Methods
