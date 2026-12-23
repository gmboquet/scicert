import ClosedClaims
import SciCert.Composition

namespace SciCert.Scientific.Methods
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Claims SciCert.Scientific.Roots
open SciCert.Scientific.Predicates SciCert.MatrixBounds

/- A shared, proof-relevant adapter interface. Its interpreter is compiled
   registry code, never packet data. Each adapter proves correspondence to the
   ACTUAL source-typed atom before its data can drive a scientific inference. -/
structure AtomDescription {entries input} (unique : Graph.UniqueEntries entries)
    (atom : CoreAtom entries [] input) (α : Type) (meaning : α → World → Prop) where
  data : α
  coherent : ∀ world,coreMeaning unique world (Guards.emptyEnv realModel) atom ↔ meaning data world

structure StabilityData (entries : List Graph.Entry) where
  reference : TypedRef "matrix"
  matrix : MatrixView entries reference
  lower : Rat
noncomputable def StabilityData.meaning {entries} (data : StabilityData entries) (_ : World) : Prop :=
  SciCert.Composition.Stable (realMatrix data.matrix) (data.lower : ℝ)

def describeStability {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (StabilityData entries) StabilityData.meaning)
  | .matrixStable reference matrix lower => do
    let value ← reflectQuantity lower
    some ⟨⟨reference,matrix,value.value⟩,by
      intro world
      simp only [coreMeaning,StabilityData.meaning,SciCert.Composition.Stable,value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

structure VectorData (entries : List Graph.Entry) where
  reference : TypedRef "model"
  model : ModelView entries reference
  candidate : AlignedCandidate model
  rhs : AlignedCandidate model
  error : Rat
noncomputable def VectorData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : VectorData entries) (_ : World) : Prop :=
  (∃! u,applyMatrix (realMatrix data.model.matrix) u = realCandidate unique data.rhs) ∧
  ∀ u,applyMatrix (realMatrix data.model.matrix) u = realCandidate unique data.rhs →
    Real.sqrt (squareNorm (fun i => u i - realCandidate unique data.candidate i)) ≤ (data.error : ℝ)

def describeVector {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (VectorData entries) (VectorData.meaning unique))
  | .vectorError reference model candidate rhs error => do
    let value ← reflectQuantity error
    some ⟨⟨reference,model,candidate,rhs,value.value⟩,by
      intro world
      simp only [coreMeaning,VectorData.meaning,value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

structure QoIData (entries : List Graph.Entry) where
  reference : TypedRef "model"
  model : ModelView entries reference
  candidate : AlignedCandidate model
  rhs : AlignedCandidate model
  coordinate : ModelIndex model
  error : Rat
noncomputable def QoIData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : QoIData entries) (_ : World) : Prop :=
  (∃! u,applyMatrix (realMatrix data.model.matrix) u = realCandidate unique data.rhs) ∧
  ∀ u,applyMatrix (realMatrix data.model.matrix) u = realCandidate unique data.rhs →
    |u data.coordinate-realCandidate unique data.candidate data.coordinate| ≤ (data.error : ℝ)

def describeQoI {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (QoIData entries) (QoIData.meaning unique))
  | .qoiError reference model candidate rhs coordinate error => do
    let value ← reflectQuantity error
    match coordinate with
    | .natural n bound _ =>
      some ⟨⟨reference,model,candidate,rhs,⟨n,bound⟩,value.value⟩,by
        intro world
        simp only [coreMeaning,QoIData.meaning,coordinateDenote,value.meaning (Guards.emptyEnv realModel)]⟩
    | .finite _ => none
  | _ => none

structure PointwiseData (entries : List Graph.Entry) where
  reference : TypedRef "model"
  model : MeanModel entries reference
  candidate : AlignedCandidate model.model
  error : Rat
noncomputable def PointwiseData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : PointwiseData entries) (_ : World) : Prop :=
  (∀ bit : Bool,∀ u,applyMatrix (realMatrix data.model.model.matrix) u =
    (fun i => (if bit then (1 : ℝ) else 0)*realRhs unique data.model.model i) →
    u (modelCoordinate data.model.model) = SciCert.Bernoulli.output (modelCoefficient unique data.model.model data.model.stable) bit) ∧
  (((data.model.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ 0 ∧
    0 ≤ ((data.model.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
  (((data.model.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelCoefficient unique data.model.model data.model.stable ∧
    modelCoefficient unique data.model.model data.model.stable ≤ ((data.model.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
  ∀ bit,SciCert.Procedure.bitLower ((data.model.model.object.payload.value.outputRange.lower.value : Rat) : ℝ)
    (realCandidate unique data.candidate (modelCoordinate data.model.model)) (data.error : ℝ) bit ≤
      SciCert.Bernoulli.output (modelCoefficient unique data.model.model data.model.stable) bit ∧
    SciCert.Bernoulli.output (modelCoefficient unique data.model.model data.model.stable) bit ≤
      SciCert.Procedure.bitUpper ((data.model.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)
        (realCandidate unique data.candidate (modelCoordinate data.model.model)) (data.error : ℝ) bit

def describePointwise {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (PointwiseData entries) (PointwiseData.meaning unique))
  | .pointwise reference model candidate error => do
    let value ← reflectQuantity error
    some ⟨⟨reference,model,candidate,value.value⟩,by
      intro world
      simp only [coreMeaning,PointwiseData.meaning,value.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

structure ExponentialData where
  argument : Rat
  lower : Rat
noncomputable def ExponentialData.meaning (data : ExponentialData) (_ : World) : Prop :=
  (data.lower : ℝ) ≤ Real.exp (data.argument : ℝ)

def describeExponential {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom ExponentialData ExponentialData.meaning)
  | .expLower argument lower => do
    let a ← reflectQuantity argument
    let l ← reflectQuantity lower
    some ⟨⟨a.value,l.value⟩,by
      intro world
      simp only [coreMeaning,ExponentialData.meaning,a.meaning (Guards.emptyEnv realModel),l.meaning (Guards.emptyEnv realModel)]⟩
  | _ => none

structure MeanData (entries : List Graph.Entry) where
  reference : TypedRef "procedure"
  procedure : MeanProcedure entries reference
noncomputable def MeanData.meaning {entries} (unique : Graph.UniqueEntries entries) (data : MeanData entries) (_ : World) : Prop :=
  MeanCoverage unique data.procedure.procedure data.procedure.stable

def describeMean {entries input} (unique : Graph.UniqueEntries entries) : (atom : CoreAtom entries [] input) →
    Option (AtomDescription unique atom (MeanData entries) (MeanData.meaning unique))
  | .meanCoverage reference procedure => some ⟨⟨reference,procedure⟩,by intro world; rfl⟩
  | _ => none

#print axioms describeStability
#print axioms describeVector
#print axioms describeQoI
#print axioms describePointwise
#print axioms describeExponential
#print axioms describeMean
end SciCert.Scientific.Methods
