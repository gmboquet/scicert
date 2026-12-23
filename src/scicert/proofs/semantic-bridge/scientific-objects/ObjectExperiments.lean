import ObjectModels

namespace SciCert.Scientific.Objects
open SciCert.Wire

structure ExperimentData where
  parameter : String
  parameterRange : RationalInterval
  count : Extent
  support : List Nat
  model : TypedRef "model"
  information : String
  deriving DecidableEq

def ExperimentValid (e : ExperimentData) : Prop :=
  Graph.identifier e.parameter = true ∧ Graph.identifier e.information = true ∧
  e.count.val ≤ 9223372036854775807 ∧ e.support = [0,1] ∧
  e.parameterRange.lower.spelling = "0/1" ∧ e.parameterRange.upper.spelling = "1/1"
instance (e : ExperimentData) : Decidable (ExperimentValid e) := by unfold ExperimentValid; infer_instance

def experimentValue (e : ExperimentData) : Json := .object [
  ("conditioning",.string "unconditional"),("family",.string "bernoulli-product/v1"),("information_id",.string e.information),
  ("model",refJson e.model),("parameter_name",.string e.parameter),("parameter_range",intervalValue e.parameterRange),
  ("sample_count",unsignedValue e.count.val),("support",unsignedListValue e.support)]

def extractExperiment : Json → Option ExperimentData
  | .object [("conditioning",.string "unconditional"),("family",.string "bernoulli-product/v1"),("information_id",.string info),
      ("model",model),("parameter_name",.string parameter),("parameter_range",range),("sample_count",count),("support",support)] => do
    let model ← decodeTypedRef "model" model
    let range ← decodeInterval range
    let count ← decodeUnsigned count
    let support ← decodeUnsignedList support
    if h : 0 < count then some ⟨parameter,range,⟨count,h⟩,support,model,info⟩ else none
  | _ => none

def decodeExperiment := Graph.checkedDecode extractExperiment experimentValue ExperimentValid

theorem decodeExperiment_sound {input e} (h : decodeExperiment input = some e) :
    input = experimentValue e ∧ ExperimentValid e := Graph.checkedDecode_sound h

theorem decodeExperiment_complete (e : ExperimentData) (valid : ExperimentValid e) :
    decodeExperiment (experimentValue e) = some e := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "model" (refJson e.model)).bind (fun model =>
    (decodeInterval (intervalValue e.parameterRange)).bind (fun range =>
    (decodeUnsigned (unsignedValue e.count.val)).bind (fun count =>
    (decodeUnsignedList (unsignedListValue e.support)).bind (fun support =>
    if h : 0 < count then some ⟨e.parameter,range,⟨count,h⟩,support,model,e.information⟩ else none))))) = some e
  rw [decodeTypedRef_complete]
  change ((decodeInterval (intervalValue e.parameterRange)).bind _) = some e
  rw [decodeInterval_complete]
  change ((decodeUnsigned (unsignedValue e.count.val)).bind _) = some e
  rw [decodeUnsigned_complete e.count.val valid.2.2.1]
  change ((decodeUnsignedList (unsignedListValue e.support)).bind _) = some e
  have supportBounds : ∀ n ∈ e.support,n ≤ 9223372036854775807 := by
    rw [valid.2.2.2.1]; intro n hn; simp at hn; rcases hn with rfl | rfl <;> decide
  rw [unsignedList_complete e.support supportBounds]
  exact dif_pos e.count.property

def experimentCodec : Codec ExperimentData :=
  ⟨experimentValue,ExperimentValid,decodeExperiment,decodeExperiment_sound,decodeExperiment_complete⟩

structure ExperimentView (entries : List Graph.Entry) (reference : TypedRef "experiment") where
  object : BoundObject entries "experiment" experimentCodec reference
  model : ModelView entries object.payload.value.model

def resolveExperiment (entries : List Graph.Entry) (reference : TypedRef "experiment") :
    Option (ExperimentView entries reference) := do
  let object ← resolveObject entries "experiment" experimentCodec reference
  let model ← resolveModel entries object.payload.value.model
  some ⟨object,model⟩

theorem resolveExperiment_complete {entries reference} (unique : Graph.UniqueEntries entries)
    (e : ExperimentView entries reference) : resolveExperiment entries reference = some e := by
  unfold resolveExperiment
  rw [resolveObject_complete unique e.object]
  change ((resolveModel entries e.object.payload.value.model).bind _) = some e
  rw [resolveModel_complete unique e.model]
  rfl

def sourcesValue (ss : List Source) : Json := .array (ss.map sourceValue)
def decodeSources : Json → Option (List Source)
  | .array ss => ss.mapM decodeSourceValue
  | _ => none

theorem sources_complete (ss : List Source) (valid : ∀ s ∈ ss,SourceValid s) :
    decodeSources (sourcesValue ss) = some ss := by
  change (ss.map sourceValue).mapM decodeSourceValue = some ss
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have head := decodeSource_complete s (valid s (by simp))
    have tail := ih (fun s hs => valid s (by simp [hs]))
    simp only [List.map_cons,List.mapM_cons,sourceValue,decodeSourceValue,head,tail]
    rfl

structure ProcedureData where
  experiment : TypedRef "experiment"
  candidate : TypedRef "vector"
  failure : RationalLiteral
  radius : RationalLiteral
  numerical : RationalLiteral
  permitted : List Source
  deriving DecidableEq

def ProcedureValid (p : ProcedureData) : Prop :=
  0 < p.failure.value ∧ p.failure.value < 1 ∧ 0 ≤ p.radius.value ∧ 0 ≤ p.numerical.value ∧
  p.permitted.Nodup ∧ ∀ s ∈ p.permitted,SourceValid s
instance (p : ProcedureData) : Decidable (ProcedureValid p) := by unfold ProcedureValid; infer_instance

def procedureValue (p : ProcedureData) : Json := .object [
  ("allowed_information",sourcesValue p.permitted),("candidate_coefficient",refJson p.candidate),("experiment",refJson p.experiment),
  ("failure_upper",literalValue p.failure),("fallback",.string "full-support-per-draw"),("numerical_bound",literalValue p.numerical),
  ("radius",literalValue p.radius),("rule",.string "enclosed-bernoulli-mean/v1"),("selection",.string "predeclared"),("stopping",.string "fixed-n")]

def extractProcedure : Json → Option ProcedureData
  | .object [("allowed_information",permitted),("candidate_coefficient",candidate),("experiment",experiment),
      ("failure_upper",failure),("fallback",.string "full-support-per-draw"),("numerical_bound",numerical),
      ("radius",radius),("rule",.string "enclosed-bernoulli-mean/v1"),("selection",.string "predeclared"),("stopping",.string "fixed-n")] => do
    let experiment ← decodeTypedRef "experiment" experiment
    let candidate ← decodeTypedRef "vector" candidate
    let failure ← decodeLiteral failure
    let radius ← decodeLiteral radius
    let numerical ← decodeLiteral numerical
    let permitted ← decodeSources permitted
    some ⟨experiment,candidate,failure,radius,numerical,permitted⟩
  | _ => none

def decodeProcedure := Graph.checkedDecode extractProcedure procedureValue ProcedureValid

theorem decodeProcedure_sound {input p} (h : decodeProcedure input = some p) :
    input = procedureValue p ∧ ProcedureValid p := Graph.checkedDecode_sound h

theorem decodeProcedure_complete (p : ProcedureData) (valid : ProcedureValid p) :
    decodeProcedure (procedureValue p) = some p := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "experiment" (refJson p.experiment)).bind (fun experiment =>
    (decodeTypedRef "vector" (refJson p.candidate)).bind (fun candidate =>
    (decodeLiteral (literalValue p.failure)).bind (fun failure =>
    (decodeLiteral (literalValue p.radius)).bind (fun radius =>
    (decodeLiteral (literalValue p.numerical)).bind (fun numerical =>
    (decodeSources (sourcesValue p.permitted)).bind (fun permitted =>
    some ⟨experiment,candidate,failure,radius,numerical,permitted⟩))))))) = some p
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "vector" (refJson p.candidate)).bind _) = some p
  rw [decodeTypedRef_complete]
  change ((decodeLiteral (literalValue p.failure)).bind _) = some p
  rw [decodeLiteral_complete]
  change ((decodeLiteral (literalValue p.radius)).bind _) = some p
  rw [decodeLiteral_complete]
  change ((decodeLiteral (literalValue p.numerical)).bind _) = some p
  rw [decodeLiteral_complete]
  change ((decodeSources (sourcesValue p.permitted)).bind _) = some p
  rw [sources_complete p.permitted valid.2.2.2.2.2]
  rfl

def procedureCodec : Codec ProcedureData :=
  ⟨procedureValue,ProcedureValid,decodeProcedure,decodeProcedure_sound,decodeProcedure_complete⟩

structure ProcedureView (entries : List Graph.Entry) (reference : TypedRef "procedure") where
  object : BoundObject entries "procedure" procedureCodec reference
  experiment : ExperimentView entries object.payload.value.experiment
  candidate : VectorView entries object.payload.value.candidate
  sameSpace : candidate.object.payload.value.space = experiment.model.matrix.object.payload.value.space
  information : object.payload.value.permitted = [.observed experiment.object.payload.value.information]

def resolveProcedure (entries : List Graph.Entry) (reference : TypedRef "procedure") : Option (ProcedureView entries reference) := do
  let object ← resolveObject entries "procedure" procedureCodec reference
  let experiment ← resolveExperiment entries object.payload.value.experiment
  let candidate ← resolveVector entries object.payload.value.candidate
  if hs : candidate.object.payload.value.space = experiment.model.matrix.object.payload.value.space then
    if hi : object.payload.value.permitted = [.observed experiment.object.payload.value.information] then
      some ⟨object,experiment,candidate,hs,hi⟩
    else none
  else none

theorem resolveProcedure_complete {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) : resolveProcedure entries reference = some p := by
  unfold resolveProcedure
  rw [resolveObject_complete unique p.object]
  change ((resolveExperiment entries p.object.payload.value.experiment).bind _) = some p
  rw [resolveExperiment_complete unique p.experiment]
  change ((resolveVector entries p.object.payload.value.candidate).bind _) = some p
  rw [resolveVector_complete unique p.candidate]
  change (if hs : p.candidate.object.payload.value.space = p.experiment.model.matrix.object.payload.value.space then
    if hi : p.object.payload.value.permitted = [.observed p.experiment.object.payload.value.information] then
      some ⟨p.object,p.experiment,p.candidate,hs,hi⟩ else none
    else none) = some p
  rw [dif_pos p.sameSpace,dif_pos p.information]

theorem procedureView_source_and_indices {entries reference} (p : ProcedureView entries reference) :
    p.object.entry.object.payload = procedureValue p.object.payload.value ∧
    p.candidate.object.payload.value.space = p.experiment.model.matrix.object.payload.value.space ∧
    p.object.payload.value.permitted = [.observed p.experiment.object.payload.value.information] ∧
    ProcedureValid p.object.payload.value :=
  ⟨p.object.payload.source,p.sameSpace,p.information,p.object.payload.valid⟩

#print axioms decodeExperiment_sound
#print axioms decodeExperiment_complete
#print axioms resolveExperiment_complete
#print axioms sources_complete
#print axioms decodeProcedure_sound
#print axioms decodeProcedure_complete
#print axioms resolveProcedure_complete
#print axioms procedureView_source_and_indices
end SciCert.Scientific.Objects
