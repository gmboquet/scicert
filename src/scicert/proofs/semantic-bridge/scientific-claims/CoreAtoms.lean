import ClaimTerms

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

def atomInput (s : Symbol) (args : List Argument) : Json := propositionValue (.atom s args)

def observationType {entries reference} (e : ExperimentView entries reference) : Ty :=
  .vector e.object.payload.value.count dimensionless reference.raw.digest reference.raw.digest

/- The constructors are typing rules, not proof constructors. Every nominal
   object/space/experiment/unit/finite coordinate and term guard is explicit.
   A mathematical proof of an atom is a separate rule-DAG obligation. -/
inductive CoreAtom (entries : List Graph.Entry) (Γ : Context) : Json → Type where
  | matrixStable (reference : TypedRef "matrix") (matrix : MatrixView entries reference)
      (bound : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .matrixStable [objectArgument reference,termArgument bound])
  | vectorError (reference : TypedRef "model") (model : ModelView entries reference)
      (candidate rhs : AlignedCandidate model) (error : CheckedTerm Γ (.quantity model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .vectorError [objectArgument reference,objectArgument candidate.reference,
        objectArgument rhs.reference,termArgument error])
  | qoiError (reference : TypedRef "model") (model : ModelView entries reference)
      (candidate rhs : AlignedCandidate model) (coordinate : CoordinateTerm Γ model.matrix.space.payload.value.dimension)
      (error : CheckedTerm Γ (.quantity model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .qoiError [objectArgument reference,objectArgument candidate.reference,
        objectArgument rhs.reference,coordinateArgument coordinate,termArgument error])
  | pointwise (reference : TypedRef "model") (model : MeanModel entries reference)
      (candidate : AlignedCandidate model.model) (error : CheckedTerm Γ (.quantity model.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .pointwiseEnclosure [objectArgument reference,objectArgument candidate.reference,termArgument error])
  | expLower (argument lower : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .expLower [termArgument argument,termArgument lower])
  | meanCoverage (reference : TypedRef "procedure") (p : MeanProcedure entries reference) :
      CoreAtom entries Γ (atomInput .meanCoverage [objectArgument p.procedure.object.payload.value.experiment,objectArgument reference])
  | physicalCoverage (reference : TypedRef "procedure") (p : MeanProcedure entries reference)
      (targetRef : TypedRef "physical-target") (target : BoundObject entries "physical-target" targetCodec targetRef)
      (unit : target.payload.value.unit = p.procedure.experiment.model.object.payload.value.outputUnit)
      (discrepancy : CheckedTerm Γ (.quantity p.procedure.experiment.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .physicalMeanCoverage [objectArgument reference,objectArgument targetRef,termArgument discrepancy])
  | discrepancy (reference : TypedRef "model") (m : MeanModel entries reference)
      (targetRef : TypedRef "physical-target") (target : BoundObject entries "physical-target" targetCodec targetRef)
      (unit : target.payload.value.unit = m.model.object.payload.value.outputUnit)
      (discrepancy : CheckedTerm Γ (.quantity m.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .meanDiscrepancy [objectArgument reference,objectArgument targetRef,termArgument discrepancy])
  | parameterNonempty (reference : TypedRef "experiment") (experiment : ExperimentView entries reference) :
      CoreAtom entries Γ (atomInput .parameterNonempty [objectArgument reference])
  | parameterInClass (reference : TypedRef "experiment") (experiment : ExperimentView entries reference)
      (parameter : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .parameterInClass [objectArgument reference,termArgument parameter])
  | coverageMembership (reference : TypedRef "procedure") (p : MeanProcedure entries reference)
      (parameter : CheckedTerm Γ (.quantity dimensionless))
      (observations : CheckedTerm Γ (observationType p.procedure.experiment)) :
      CoreAtom entries Γ (atomInput .coverageMembership [objectArgument p.procedure.object.payload.value.experiment,
        objectArgument reference,termArgument parameter,termArgument observations])

def buildCoreAtom (fuel : Nat) (entries : List Graph.Entry) (Γ : Context) :
    RawProposition → Option ((input : Json) × CoreAtom entries Γ input)
  | .atom .matrixStable [m,s] => do
    let r ← readObject "matrix" m
    let m ← resolveMatrix entries r
    let s ← readTerm fuel Γ (.quantity dimensionless) s
    some ⟨_,.matrixStable r m s⟩
  | .atom .vectorError [m,v,b,e] => do
    let r ← readObject "model" m
    let m ← resolveModel entries r
    let v ← readCandidate m v
    let b ← readCandidate m b
    let e ← readTerm fuel Γ (.quantity m.object.payload.value.outputUnit) e
    some ⟨_,.vectorError r m v b e⟩
  | .atom .qoiError [m,v,b,j,e] => do
    let r ← readObject "model" m
    let m ← resolveModel entries r
    let v ← readCandidate m v
    let b ← readCandidate m b
    let j ← readCoordinate fuel Γ m.matrix.space.payload.value.dimension j
    let e ← readTerm fuel Γ (.quantity m.object.payload.value.outputUnit) e
    some ⟨_,.qoiError r m v b j e⟩
  | .atom .pointwiseEnclosure [m,v,e] => do
    let r ← readObject "model" m
    let m ← readMeanModel entries r
    let v ← readCandidate m.model v
    let e ← readTerm fuel Γ (.quantity m.model.object.payload.value.outputUnit) e
    some ⟨_,.pointwise r m v e⟩
  | .atom .expLower [z,l] => do
    let z ← readTerm fuel Γ (.quantity dimensionless) z
    let l ← readTerm fuel Γ (.quantity dimensionless) l
    some ⟨_,.expLower z l⟩
  | .atom .meanCoverage [e,p] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let e ← readObject "experiment" e
    if e = p.procedure.object.payload.value.experiment then some ⟨_,.meanCoverage r p⟩ else none
  | .atom .physicalMeanCoverage [p,t,d] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let tr ← readObject "physical-target" t
    let t ← resolveObject entries "physical-target" targetCodec tr
    if unit : t.payload.value.unit = p.procedure.experiment.model.object.payload.value.outputUnit then
      let d ← readTerm fuel Γ (.quantity p.procedure.experiment.model.object.payload.value.outputUnit) d
      some ⟨_,.physicalCoverage r p tr t unit d⟩
    else none
  | .atom .meanDiscrepancy [m,t,d] => do
    let r ← readObject "model" m
    let m ← readMeanModel entries r
    let tr ← readObject "physical-target" t
    let t ← resolveObject entries "physical-target" targetCodec tr
    if unit : t.payload.value.unit = m.model.object.payload.value.outputUnit then
      let d ← readTerm fuel Γ (.quantity m.model.object.payload.value.outputUnit) d
      some ⟨_,.discrepancy r m tr t unit d⟩
    else none
  | .atom .parameterNonempty [e] => do
    let r ← readObject "experiment" e
    let e ← resolveExperiment entries r
    some ⟨_,.parameterNonempty r e⟩
  | .atom .parameterInClass [e,t] => do
    let r ← readObject "experiment" e
    let e ← resolveExperiment entries r
    let t ← readTerm fuel Γ (.quantity dimensionless) t
    some ⟨_,.parameterInClass r e t⟩
  | .atom .coverageMembership [e,p,t,v] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let e ← readObject "experiment" e
    if e = p.procedure.object.payload.value.experiment then
      let t ← readTerm fuel Γ (.quantity dimensionless) t
      let v ← readTerm fuel Γ (observationType p.procedure.experiment) v
      some ⟨_,.coverageMembership r p t v⟩
    else none
  | _ => none

def elaborateCoreAtom (fuel : Nat) (entries : List Graph.Entry) (Γ : Context) (p : RawProposition) :
    Option (CoreAtom entries Γ (propositionValue p)) := do
  let result ← buildCoreAtom fuel entries Γ p
  if source : result.1 = propositionValue p then some (source ▸ result.2) else none

theorem elaborateCoreAtom_typed {fuel entries Γ p} {result : CoreAtom entries Γ (propositionValue p)}
    (_ : elaborateCoreAtom fuel entries Γ p = some result) : Nonempty (CoreAtom entries Γ (propositionValue p)) := ⟨result⟩

#print axioms elaborateCoreAtom_typed
end SciCert.Scientific.Claims
