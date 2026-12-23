import CoverageDescriptions
import SciCert.PhysicalDecision

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates

/- Physical transport never manufactures adequacy evidence. The actual scoped
   discrepancy proposition remains an assumption in the source-bound proof DAG. -/
theorem physical_from_mean {entries} (unique : Graph.UniqueEntries entries)
    (source : MeanData entries) (goal : PhysicalData entries) (adequacy : DiscrepancyData entries)
    (procedureSame : source.reference = goal.reference)
    (modelSame : adequacy.reference = goal.procedure.procedure.experiment.object.payload.value.model)
    (targetSame : adequacy.target = goal.target) (budgetSame : adequacy.bound = goal.bound)
    (world : World) (coverage : source.meaning unique world) (discrepancy : adequacy.meaning unique world) :
    goal.meaning unique world := by
  rcases goal with ⟨gr,⟨gp,gs⟩,gt,gb⟩
  rcases source with ⟨sr,⟨sp,ss⟩⟩
  change sr = gr at procedureSame
  subst sr
  have procedures := procedureView_unique unique sp gp
  subst sp
  have mean := (meanCoverage_witness_independent unique gp ss gs).mp coverage
  rcases adequacy with ⟨dr,⟨dm,ds⟩,dt,db⟩
  change dr = gp.experiment.object.payload.value.model at modelSame
  subst dr
  have models := modelView_unique unique dm gp.experiment.model
  subst dm
  change dt = gt at targetSame
  subst dt
  change db = gb at budgetSame
  subst db
  change SciCert.Semantics.discrepancy (modelCoefficient unique gp.experiment.model ds) (world gt.raw) (gb : ℝ) at discrepancy
  rw [modelCoefficient_witness_independent unique gp.experiment.model ds gs] at discrepancy
  intro θ trace
  exact SciCert.PhysicalDecision.transport (SciCert.Bernoulli.law gp.experiment.object.payload.value.count.val θ)
    (SciCert.Procedure.intervalLower trace (procedureLower gp) (procedureRadius gp))
    (SciCert.Procedure.intervalUpper trace (procedureUpper gp) (procedureRadius gp))
    (θ.val*modelCoefficient unique gp.experiment.model gs) (world gt.raw θ) (gb : ℝ) (procedureFailure gp)
    (discrepancy θ) (mean θ trace)

theorem decision_from_coverage {entries} (unique : Graph.UniqueEntries entries) (world : World)
    (claim : CoverageClaim entries) (threshold : ℝ) (coverage : coverageMeaning unique world claim) :
    decisionMeaning unique world claim threshold (procedureFailure claim.procedure.procedure) := by
  rcases claim with ⟨reference,procedure,kind⟩
  cases kind with
  | model =>
    dsimp only [coverageMeaning,coverageProposition,propositionMeaning,coreMeaning] at coverage
    dsimp only [decisionMeaning,coverageTarget,coverageDiscrepancy,SciCert.Semantics.falseAcceptance]
    intro θ trace
    have bound := SciCert.Analysis.false_acceptance_bound
      (SciCert.Bernoulli.law procedure.procedure.experiment.object.payload.value.count.val θ)
      (SciCert.Procedure.intervalLower trace (procedureLower procedure.procedure) (procedureRadius procedure.procedure))
      (SciCert.Procedure.intervalUpper trace (procedureUpper procedure.procedure) (procedureRadius procedure.procedure))
      (θ.val*modelCoefficient unique procedure.procedure.experiment.model procedure.stable) threshold
      (procedureFailure procedure.procedure) (coverage θ trace)
    simpa only [sub_zero,add_zero] using bound
  | physical target object unit discrepancy =>
    dsimp only [coverageMeaning,coverageProposition,propositionMeaning,coreMeaning] at coverage
    dsimp only [decisionMeaning,coverageTarget,coverageDiscrepancy,SciCert.Semantics.falseAcceptance]
    intro θ trace
    exact SciCert.Analysis.false_acceptance_bound
      (SciCert.Bernoulli.law procedure.procedure.experiment.object.payload.value.count.val θ)
      (fun data => SciCert.Procedure.intervalLower trace (procedureLower procedure.procedure) (procedureRadius procedure.procedure) data-
        quantityDenote (Guards.emptyEnv realModel) discrepancy)
      (fun data => SciCert.Procedure.intervalUpper trace (procedureUpper procedure.procedure) (procedureRadius procedure.procedure) data+
        quantityDenote (Guards.emptyEnv realModel) discrepancy)
      (world target.raw θ) threshold (procedureFailure procedure.procedure) (coverage θ trace)

def certifyPhysical {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (procedure : TypedRef "procedure")
    (coverage : TypedRef "certificate") (discrepancy : TypedRef "assumption") (bound : RationalLiteral) :
    Option (PLift (RuleLemma unique approval view)) := do
  let goal ← describeCore view.conclusion
  let described ← describePhysical unique goal.atom
  if _procedure : described.data.reference = procedure then
   if _bound : described.data.bound = bound.value then
    if _nonnegative : 0 ≤ bound.value then
     let source ← readCoreCertificate fuel entries approval coverage
     let mean ← describeMean unique source.claim.atom
     let hypothesis ← readAssumption fuel entries discrepancy
     if _physical : hypothesis.object.payload.value.category = "physical" then
      if _authority : assumptionAdmissible hypothesis = true then
       let hypothesisClaim ← describeCore hypothesis.statement
       let adequacy ← describeDiscrepancy unique hypothesisClaim.atom
       if member : coverage ∈ view.active then
        if assumed : discrepancy ∈ witnessAssumptions view.witness then
         if procedureSame : mean.data.reference = described.data.reference then
          if modelSame : adequacy.data.reference = described.data.procedure.procedure.experiment.object.payload.value.model then
           if targetSame : adequacy.data.target = described.data.target then
            if budgetSame : adequacy.data.bound = described.data.bound then
             some ⟨liftCoreRule unique view goal (by
               intro world assumptions premises
               have coverageProof := mean.coherent world |>.mp (coreCertificate_premise unique world source view.active member premises)
               have hypothesisProof := (assumptionClaim_view unique world hypothesis).mp (assumptions discrepancy assumed)
               have actual := (statementMeaning_coherent unique world hypothesis.statement hypothesisClaim.closed.source).mp hypothesisProof
               have discrepancyProof := adequacy.coherent world |>.mp ((coreClaim_meaning unique world hypothesisClaim).mp actual)
               exact (described.coherent world).mpr (physical_from_mean unique mean.data described.data adequacy.data
                 procedureSame modelSame targetSame budgetSame world coverageProof discrepancyProof))⟩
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

def certifyDecision {entries approval reference} (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (coverage : TypedRef "certificate") (threshold : RationalLiteral) :
    Option (PLift (RuleLemma unique approval view)) := do
  let goal ← closeStatement view.conclusion
  let described ← describeDecision unique goal.proposition
  if _source : described.data.origin.reference = coverage then
   if _threshold : described.data.threshold = threshold.value then
    if member : described.data.origin.reference ∈ view.active then
     if risk : described.data.risk = described.data.origin.claim.procedure.procedure.object.payload.value.failure.value then
      some ⟨liftClosedRule unique view goal (by
        intro world _ premises
        apply (described.coherent world).mpr
        have source := coverageOrigin_proven unique world described.data.origin (premises described.data.origin.reference member)
        have bound := decision_from_coverage unique world described.data.origin.claim (described.data.threshold : ℝ) source
        simpa only [DecisionData.meaning,risk,procedureFailure] using bound)⟩
     else none
    else none
   else none
  else none

#print axioms physical_from_mean
#print axioms decision_from_coverage
#print axioms certifyPhysical
#print axioms certifyDecision
end SciCert.Scientific.Methods
