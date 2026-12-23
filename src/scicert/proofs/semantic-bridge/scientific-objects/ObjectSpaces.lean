import ObjectScalars

namespace SciCert.Scientific.Objects
open SciCert.Wire

structure SpaceData where
  dimension : Extent
  unit : Dimension
  frame : String
  domain : String
  deriving DecidableEq

def SpaceValid (s : SpaceData) : Prop := s.dimension.val ≤ 9223372036854775807 ∧
  Graph.identifier s.frame = true ∧ Graph.identifier s.domain = true
instance (s : SpaceData) : Decidable (SpaceValid s) := by unfold SpaceValid; infer_instance

def spaceValue (s : SpaceData) : Json := .object [
  ("dimension",unsignedValue s.dimension.val),("domain_id",.string s.domain),("frame_id",.string s.frame),
  ("norm",.string "euclidean/v1"),("unit",dimensionValue s.unit)]

def extractSpace : Json → Option SpaceData
  | .object [("dimension",.integer (.ofNat n)),("domain_id",.string domain),("frame_id",.string frame),
      ("norm",.string "euclidean/v1"),("unit",unit)] => do
    let unit ← decodeDimension unit
    if h : 0 < n then some ⟨⟨n,h⟩,unit,frame,domain⟩ else none
  | _ => none

def decodeSpace := Graph.checkedDecode extractSpace spaceValue SpaceValid

theorem decodeSpace_sound {input s} (h : decodeSpace input = some s) : input = spaceValue s ∧ SpaceValid s :=
  Graph.checkedDecode_sound h

theorem decodeSpace_complete (s : SpaceData) (valid : SpaceValid s) : decodeSpace (spaceValue s) = some s := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeDimension (dimensionValue s.unit)).bind (fun unit =>
    if h : 0 < s.dimension.val then some ⟨⟨s.dimension.val,h⟩,unit,s.frame,s.domain⟩ else none)) = some s
  rw [decodeDimension_complete]
  exact dif_pos s.dimension.property

def spaceCodec : Codec SpaceData := ⟨spaceValue,SpaceValid,decodeSpace,decodeSpace_sound,decodeSpace_complete⟩

structure VectorData where
  space : TypedRef "space"
  values : List RationalLiteral
  deriving DecidableEq

def VectorValid (v : VectorData) : Prop := v.values ≠ []
instance (v : VectorData) : Decidable (VectorValid v) := by unfold VectorValid; infer_instance

def vectorValue (v : VectorData) : Json := .object [("space",refJson v.space),("values",literalListValue v.values)]

def extractVector : Json → Option VectorData
  | .object [("space",space),("values",values)] => do
    let space ← decodeTypedRef "space" space
    let values ← decodeLiteralList values
    some ⟨space,values⟩
  | _ => none

def decodeVector := Graph.checkedDecode extractVector vectorValue VectorValid

theorem decodeVector_sound {input v} (h : decodeVector input = some v) : input = vectorValue v ∧ VectorValid v :=
  Graph.checkedDecode_sound h

theorem decodeVector_complete (v : VectorData) (valid : VectorValid v) : decodeVector (vectorValue v) = some v := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "space" (refJson v.space)).bind (fun space =>
    (decodeLiteralList (literalListValue v.values)).bind (fun values => some ⟨space,values⟩))) = some v
  rw [decodeTypedRef_complete]
  change ((decodeLiteralList (literalListValue v.values)).bind _) = some v
  rw [literalList_complete]
  rfl

def vectorCodec : Codec VectorData := ⟨vectorValue,VectorValid,decodeVector,decodeVector_sound,decodeVector_complete⟩

structure VectorView (entries : List Graph.Entry) (reference : TypedRef "vector") where
  object : BoundObject entries "vector" vectorCodec reference
  space : BoundObject entries "space" spaceCodec object.payload.value.space
  extent : object.payload.value.values.length = space.payload.value.dimension.val

def resolveVector (entries : List Graph.Entry) (reference : TypedRef "vector") : Option (VectorView entries reference) := do
  let object ← resolveObject entries "vector" vectorCodec reference
  let space ← resolveObject entries "space" spaceCodec object.payload.value.space
  if h : object.payload.value.values.length = space.payload.value.dimension.val then some ⟨object,space,h⟩ else none

theorem resolveVector_complete {entries reference} (unique : Graph.UniqueEntries entries)
    (v : VectorView entries reference) : resolveVector entries reference = some v := by
  unfold resolveVector
  rw [resolveObject_complete unique v.object]
  change ((resolveObject entries "space" spaceCodec v.object.payload.value.space).bind _) = some v
  rw [resolveObject_complete unique v.space]
  exact dif_pos v.extent

def vectorDenote {entries reference} (v : VectorView entries reference) : Fin v.space.payload.value.dimension.val → Rat :=
  fun i => (v.object.payload.value.values[i.val]'(by rw [v.extent]; exact i.isLt)).value

theorem vectorDenote_exact {entries reference} (v : VectorView entries reference)
    (i : Fin v.space.payload.value.dimension.val) :
    vectorDenote v i = (v.object.payload.value.values[i.val]'(by rw [v.extent]; exact i.isLt)).value := rfl

theorem vectorView_source_and_scope {entries reference} (v : VectorView entries reference) :
    v.object.entry.object.payload = vectorValue v.object.payload.value ∧
    v.space.entry.object.payload = spaceValue v.space.payload.value ∧
    Graph.entryRef v.space.entry = v.object.payload.value.space.raw ∧
    v.object.payload.value.values.length = v.space.payload.value.dimension.val :=
  ⟨v.object.payload.source,v.space.payload.source,v.space.identity,v.extent⟩

#print axioms decodeSpace_sound
#print axioms decodeSpace_complete
#print axioms decodeVector_sound
#print axioms decodeVector_complete
#print axioms resolveVector_complete
#print axioms vectorDenote_exact
#print axioms vectorView_source_and_scope
end SciCert.Scientific.Objects
