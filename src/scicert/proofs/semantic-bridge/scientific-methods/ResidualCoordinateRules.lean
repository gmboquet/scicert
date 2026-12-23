import NumericalDescriptions

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates SciCert.MatrixBounds
open scoped BigOperators

/- Stability is consumed by mathematical meaning, independently of which
   certificate rule proved it. Full nominal matrix identity is mandatory. -/
theorem stability_at_model {entries modelRef} (unique : Graph.UniqueEntries entries)
    (source : StabilityData entries) (model : ModelView entries modelRef)
    (same : source.reference = model.object.payload.value.operator) (world : World)
    (proof : source.meaning world) : SciCert.Composition.Stable (realMatrix model.matrix) (source.lower : ℝ) := by
  rcases source with ⟨reference,matrix,lower⟩
  change reference = model.object.payload.value.operator at same
  subst reference
  have matrices := matrixView_unique unique matrix model.matrix
  subst matrix
  exact proof

def residualWithRhs {entries} (unique : Graph.UniqueEntries entries) (data : VectorData entries) : Rat :=
  ∑ i,(rationalCandidate unique data.rhs i - ∑ j,matrixDenote data.model.matrix i j * rationalCandidate unique data.candidate j)^2

theorem residualWithRhs_cast {entries} (unique : Graph.UniqueEntries entries) (data : VectorData entries) :
    ((residualWithRhs unique data : Rat) : ℝ) = squareNorm
      (fun i => realCandidate unique data.rhs i - applyMatrix (realMatrix data.model.matrix) (realCandidate unique data.candidate) i) := by
  simp only [residualWithRhs,squareNorm,realCandidate,applyMatrix,realMatrix,
    Rat.cast_sum,Rat.cast_pow,Rat.cast_sub,Rat.cast_mul]

/- This existence inference is explicitly FINITE dimensional. General U->V
   operator/FEM certificates must retain an independent existence obligation. -/
theorem vector_from_residual {entries} (unique : Graph.UniqueEntries entries) (goal : VectorData entries)
    (source : StabilityData entries) (same : source.reference = goal.model.object.payload.value.operator)
    (residual : Rat) (nonnegative : 0 ≤ residual) (residualBound : residualWithRhs unique goal ≤ residual^2)
    (budget : goal.error = residual/source.lower) (world : World) (stable : source.meaning world) :
    goal.meaning unique world := by
  have stability := stability_at_model unique source goal.model same world stable
  refine ⟨SciCert.Composition.unique_solution _ _ stability (realCandidate unique goal.rhs),?_⟩
  intro u solution
  have realResidual : ((residualWithRhs unique goal : Rat) : ℝ) ≤ (residual : ℝ)^2 := by exact_mod_cast residualBound
  rw [residualWithRhs_cast] at realResidual
  have error := SciCert.Composition.residual_error _ _ (residual : ℝ) stability (by exact_mod_cast nonnegative)
    u (realCandidate unique goal.candidate) (realCandidate unique goal.rhs) solution realResidual
  change _ ≤ (goal.error : ℝ)
  rw [budget,Rat.cast_div]
  exact error

theorem coordinate_from_vector {entries} (unique : Graph.UniqueEntries entries)
    (source : VectorData entries) (goal : QoIData entries)
    (modelSame : source.reference = goal.reference)
    (candidateSame : source.candidate.reference = goal.candidate.reference)
    (rhsSame : source.rhs.reference = goal.rhs.reference)
    (budget : source.error ≤ goal.error) (world : World) (proof : source.meaning unique world) :
    goal.meaning unique world := by
  rcases source with ⟨sr,sm,sc,sb,se⟩
  rcases goal with ⟨gr,gm,gc,gb,gj,ge⟩
  change sr = gr at modelSame
  subst gr
  have models := modelView_unique unique sm gm
  subst gm
  have candidates := alignedCandidate_unique unique sc gc candidateSame
  subst gc
  have rhss := alignedCandidate_unique unique sb gb rhsSame
  subst gb
  refine ⟨proof.1,?_⟩
  intro u solution
  have bound := SciCert.Composition.coordinate_of_norm u (realCandidate unique sc) (se : ℝ) (proof.2 u solution) gj
  have realBudget : (se : ℝ) ≤ (ge : ℝ) := by exact_mod_cast budget
  exact bound.trans realBudget

def certifyResidual {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (model : TypedRef "model") (candidate rhs : TypedRef "vector")
    (residual : RationalLiteral) (stability : TypedRef "certificate") : Option (PLift (RuleLemma unique approval view)) := do
  let goal ← describeCore view.conclusion
  let described ← describeVector unique goal.atom
  if _model : described.data.reference = model then
   if _candidate : described.data.candidate.reference = candidate then
    if _rhs : described.data.rhs.reference = rhs then
     let source ← readCoreCertificate fuel entries approval stability
     let stable ← describeStability unique source.claim.atom
     if member : stability ∈ view.active then
      if matrixSame : stable.data.reference = described.data.model.object.payload.value.operator then
       if _positive : 0 < stable.data.lower then
        if nonnegative : 0 ≤ residual.value then
         if residualBound : residualWithRhs unique described.data ≤ residual.value^2 then
          if budget : described.data.error = residual.value/stable.data.lower then
           some ⟨liftCoreRule unique view goal (by
             intro world _ premises
             have sourceProof := stable.coherent world |>.mp (coreCertificate_premise unique world source view.active member premises)
             exact (described.coherent world).mpr (vector_from_residual unique described.data stable.data matrixSame
               residual.value nonnegative residualBound budget world sourceProof))⟩
          else none
         else none
        else none
       else none
      else none
     else none
    else none
   else none
  else none

def certifyCoordinate {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (model : TypedRef "model") (candidate : TypedRef "vector")
    (coordinate : Nat) (error : RationalLiteral) (solutionBound : TypedRef "certificate") :
    Option (PLift (RuleLemma unique approval view)) := do
  let goal ← describeCore view.conclusion
  let described ← describeQoI unique goal.atom
  if _model : described.data.reference = model then
   if _candidate : described.data.candidate.reference = candidate then
    if _coordinate : described.data.coordinate.val = coordinate then
     if _selected : coordinate = described.data.model.object.payload.value.coordinate then
      if _error : described.data.error = error.value then
       let source ← readCoreCertificate fuel entries approval solutionBound
       let vector ← describeVector unique source.claim.atom
       if member : solutionBound ∈ view.active then
        if modelSame : vector.data.reference = described.data.reference then
         if candidateSame : vector.data.candidate.reference = described.data.candidate.reference then
          if rhsSame : vector.data.rhs.reference = described.data.rhs.reference then
           if budget : vector.data.error ≤ described.data.error then
            some ⟨liftCoreRule unique view goal (by
              intro world _ premises
              have sourceProof := vector.coherent world |>.mp (coreCertificate_premise unique world source view.active member premises)
              exact (described.coherent world).mpr
                (coordinate_from_vector unique vector.data described.data modelSame candidateSame rhsSame budget world sourceProof))⟩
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

#print axioms stability_at_model
#print axioms residualWithRhs_cast
#print axioms vector_from_residual
#print axioms coordinate_from_vector
#print axioms certifyResidual
#print axioms certifyCoordinate
end SciCert.Scientific.Methods
