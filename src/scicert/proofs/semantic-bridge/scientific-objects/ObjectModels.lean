import ObjectMatrices

namespace SciCert.Scientific.Objects
open SciCert.Wire

structure ModelData where
  operator : TypedRef "matrix"
  rhs : TypedRef "vector"
  support : List RationalLiteral
  coordinate : Nat
  outputUnit : Dimension
  outputRange : RationalInterval
  deriving DecidableEq

def ModelValid (m : ModelData) : Prop :=
  m.coordinate ≤ 9223372036854775807 ∧ m.support.map RationalLiteral.spelling = ["0/1","1/1"]
instance (m : ModelData) : Decidable (ModelValid m) := by unfold ModelValid; infer_instance

def modelValue (m : ModelData) : Json := .object [
  ("coordinate",unsignedValue m.coordinate),("input_support",literalListValue m.support),("operator",refJson m.operator),
  ("output_range",intervalValue m.outputRange),("output_unit",dimensionValue m.outputUnit),("rhs_coefficient",refJson m.rhs)]

def extractModel : Json → Option ModelData
  | .object [("coordinate",coordinate),("input_support",support),("operator",operator),
      ("output_range",range),("output_unit",unit),("rhs_coefficient",rhs)] => do
    let operator ← decodeTypedRef "matrix" operator
    let rhs ← decodeTypedRef "vector" rhs
    let support ← decodeLiteralList support
    let coordinate ← decodeUnsigned coordinate
    let unit ← decodeDimension unit
    let range ← decodeInterval range
    some ⟨operator,rhs,support,coordinate,unit,range⟩
  | _ => none

def decodeModel := Graph.checkedDecode extractModel modelValue ModelValid

theorem decodeModel_sound {input m} (h : decodeModel input = some m) : input = modelValue m ∧ ModelValid m :=
  Graph.checkedDecode_sound h

theorem decodeModel_complete (m : ModelData) (valid : ModelValid m) : decodeModel (modelValue m) = some m := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "matrix" (refJson m.operator)).bind (fun operator =>
    (decodeTypedRef "vector" (refJson m.rhs)).bind (fun rhs =>
    (decodeLiteralList (literalListValue m.support)).bind (fun support =>
    (decodeUnsigned (unsignedValue m.coordinate)).bind (fun coordinate =>
    (decodeDimension (dimensionValue m.outputUnit)).bind (fun unit =>
    (decodeInterval (intervalValue m.outputRange)).bind (fun range =>
    some ⟨operator,rhs,support,coordinate,unit,range⟩))))))) = some m
  rw [decodeTypedRef_complete]
  change ((decodeTypedRef "vector" (refJson m.rhs)).bind _) = some m
  rw [decodeTypedRef_complete]
  change ((decodeLiteralList (literalListValue m.support)).bind _) = some m
  rw [literalList_complete]
  change ((decodeUnsigned (unsignedValue m.coordinate)).bind _) = some m
  rw [decodeUnsigned_complete m.coordinate valid.1]
  change ((decodeDimension (dimensionValue m.outputUnit)).bind _) = some m
  rw [decodeDimension_complete]
  change ((decodeInterval (intervalValue m.outputRange)).bind _) = some m
  rw [decodeInterval_complete]
  rfl

def modelCodec : Codec ModelData := ⟨modelValue,ModelValid,decodeModel,decodeModel_sound,decodeModel_complete⟩

structure ModelView (entries : List Graph.Entry) (reference : TypedRef "model") where
  object : BoundObject entries "model" modelCodec reference
  matrix : MatrixView entries object.payload.value.operator
  rhs : VectorView entries object.payload.value.rhs
  sameSpace : rhs.object.payload.value.space = matrix.object.payload.value.space
  coordinate : object.payload.value.coordinate < matrix.space.payload.value.dimension.val
  sameUnit : object.payload.value.outputUnit = matrix.space.payload.value.unit

def resolveModel (entries : List Graph.Entry) (reference : TypedRef "model") : Option (ModelView entries reference) := do
  let object ← resolveObject entries "model" modelCodec reference
  let matrix ← resolveMatrix entries object.payload.value.operator
  let rhs ← resolveVector entries object.payload.value.rhs
  if hs : rhs.object.payload.value.space = matrix.object.payload.value.space then
    if hc : object.payload.value.coordinate < matrix.space.payload.value.dimension.val then
      if hu : object.payload.value.outputUnit = matrix.space.payload.value.unit then some ⟨object,matrix,rhs,hs,hc,hu⟩
      else none
    else none
  else none

theorem resolveModel_complete {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) : resolveModel entries reference = some m := by
  unfold resolveModel
  rw [resolveObject_complete unique m.object]
  change ((resolveMatrix entries m.object.payload.value.operator).bind _) = some m
  rw [resolveMatrix_complete unique m.matrix]
  change ((resolveVector entries m.object.payload.value.rhs).bind _) = some m
  rw [resolveVector_complete unique m.rhs]
  change (if hs : m.rhs.object.payload.value.space = m.matrix.object.payload.value.space then
    if hc : m.object.payload.value.coordinate < m.matrix.space.payload.value.dimension.val then
      if hu : m.object.payload.value.outputUnit = m.matrix.space.payload.value.unit then some ⟨m.object,m.matrix,m.rhs,hs,hc,hu⟩
      else none
    else none
    else none) = some m
  rw [dif_pos m.sameSpace,dif_pos m.coordinate,dif_pos m.sameUnit]

theorem modelView_source_and_indices {entries reference} (m : ModelView entries reference) :
    m.object.entry.object.payload = modelValue m.object.payload.value ∧
    m.rhs.object.payload.value.space = m.matrix.object.payload.value.space ∧
    m.object.payload.value.coordinate < m.matrix.space.payload.value.dimension.val ∧
    m.object.payload.value.outputUnit = m.matrix.space.payload.value.unit :=
  ⟨m.object.payload.source,m.sameSpace,m.coordinate,m.sameUnit⟩

theorem model_rhs_extent {entries reference} (unique : Graph.UniqueEntries entries)
    (m : ModelView entries reference) :
    m.rhs.object.payload.value.values.length = m.matrix.space.payload.value.dimension.val := by
  have spaceEqual := boundObject_value_unique unique m.rhs.space m.matrix.space
    (congrArg TypedRef.raw m.sameSpace)
  rw [← spaceEqual]
  exact m.rhs.extent

/- This is a typed model context, not a proof that the matrix equation has a
   solution or that its declared output range contains the true physical output. -/

#print axioms decodeModel_sound
#print axioms decodeModel_complete
#print axioms resolveModel_complete
#print axioms modelView_source_and_indices
#print axioms model_rhs_extent
end SciCert.Scientific.Objects
