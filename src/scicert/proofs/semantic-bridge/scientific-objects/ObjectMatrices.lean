import ObjectSpaces
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SciCert.Scientific.Objects
open SciCert.Wire

def unsignedListValue (ns : List Nat) : Json := .array (ns.map unsignedValue)
def decodeUnsignedList : Json → Option (List Nat)
  | .array ns => ns.mapM decodeUnsigned
  | _ => none

theorem unsignedList_complete (ns : List Nat) (valid : ∀ n ∈ ns, n ≤ 9223372036854775807) :
    decodeUnsignedList (unsignedListValue ns) = some ns := by
  change (ns.map unsignedValue).mapM decodeUnsigned = some ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have head := decodeUnsigned_complete n (valid n (by simp))
    have tail := ih (fun n hn => valid n (by simp [hn]))
    simp only [List.map_cons,List.mapM_cons,head,tail]
    rfl

structure MatrixData where
  space : TypedRef "space"
  rows : List Nat
  columns : List Nat
  values : List RationalLiteral
  deriving DecidableEq

def MatrixValid (m : MatrixData) : Prop :=
  2 ≤ m.rows.length ∧ m.columns.length = m.values.length ∧
  m.rows.head? = some 0 ∧ m.rows.getLast? = some m.columns.length ∧
  m.rows.Pairwise (· ≤ ·) ∧ (∀ n ∈ m.rows,n ≤ m.columns.length ∧ n ≤ 9223372036854775807) ∧
  (∀ n ∈ m.columns,n ≤ 9223372036854775807) ∧ (∀ q ∈ m.values,q.value ≠ 0)

instance (m : MatrixData) : Decidable (MatrixValid m) := by unfold MatrixValid; infer_instance

def matrixValue (m : MatrixData) : Json := .object [
  ("columns",unsignedListValue m.columns),("encoding",.string "csr-rational/v1"),("rows",unsignedListValue m.rows),
  ("space",refJson m.space),("values",literalListValue m.values)]

def extractMatrix : Json → Option MatrixData
  | .object [("columns",columns),("encoding",.string "csr-rational/v1"),("rows",rows),("space",space),("values",values)] => do
    let space ← decodeTypedRef "space" space
    let rows ← decodeUnsignedList rows
    let columns ← decodeUnsignedList columns
    let values ← decodeLiteralList values
    some ⟨space,rows,columns,values⟩
  | _ => none

def decodeMatrix := Graph.checkedDecode extractMatrix matrixValue MatrixValid

theorem decodeMatrix_sound {input m} (h : decodeMatrix input = some m) : input = matrixValue m ∧ MatrixValid m :=
  Graph.checkedDecode_sound h

theorem decodeMatrix_complete (m : MatrixData) (valid : MatrixValid m) : decodeMatrix (matrixValue m) = some m := by
  apply Graph.checkedDecode_complete _ rfl valid
  change ((decodeTypedRef "space" (refJson m.space)).bind (fun space =>
    (decodeUnsignedList (unsignedListValue m.rows)).bind (fun rows =>
    (decodeUnsignedList (unsignedListValue m.columns)).bind (fun columns =>
    (decodeLiteralList (literalListValue m.values)).bind (fun values => some ⟨space,rows,columns,values⟩))))) = some m
  rw [decodeTypedRef_complete]
  change ((decodeUnsignedList (unsignedListValue m.rows)).bind _) = some m
  rw [unsignedList_complete m.rows (fun n hn => (valid.2.2.2.2.2.1 n hn).2)]
  change ((decodeUnsignedList (unsignedListValue m.columns)).bind _) = some m
  rw [unsignedList_complete m.columns valid.2.2.2.2.2.2.1]
  change ((decodeLiteralList (literalListValue m.values)).bind _) = some m
  rw [literalList_complete]
  rfl

def matrixCodec : Codec MatrixData := ⟨matrixValue,MatrixValid,decodeMatrix,decodeMatrix_sound,decodeMatrix_complete⟩

def rowColumns (m : MatrixData) (i : Nat) : List Nat :=
  (m.columns.drop (m.rows.getD i 0)).take (m.rows.getD (i+1) 0-m.rows.getD i 0)

def MatrixSpaceValid (m : MatrixData) (s : SpaceData) : Prop :=
  m.rows.length = s.dimension.val+1 ∧ (∀ j ∈ m.columns,j < s.dimension.val) ∧
    ∀ i ∈ List.range s.dimension.val,(rowColumns m i).Pairwise (· < ·)

instance (m : MatrixData) (s : SpaceData) : Decidable (MatrixSpaceValid m s) := by
  unfold MatrixSpaceValid; infer_instance

structure MatrixView (entries : List Graph.Entry) (reference : TypedRef "matrix") where
  object : BoundObject entries "matrix" matrixCodec reference
  space : BoundObject entries "space" spaceCodec object.payload.value.space
  compatible : MatrixSpaceValid object.payload.value space.payload.value

def resolveMatrix (entries : List Graph.Entry) (reference : TypedRef "matrix") : Option (MatrixView entries reference) := do
  let object ← resolveObject entries "matrix" matrixCodec reference
  let space ← resolveObject entries "space" spaceCodec object.payload.value.space
  if h : MatrixSpaceValid object.payload.value space.payload.value then some ⟨object,space,h⟩ else none

theorem resolveMatrix_complete {entries reference} (unique : Graph.UniqueEntries entries)
    (m : MatrixView entries reference) : resolveMatrix entries reference = some m := by
  unfold resolveMatrix
  rw [resolveObject_complete unique m.object]
  change ((resolveObject entries "space" spaceCodec m.object.payload.value.space).bind _) = some m
  rw [resolveObject_complete unique m.space]
  exact dif_pos m.compatible

def rowEntries (m : MatrixData) (i : Nat) : List (Nat × RationalLiteral) :=
  ((m.columns.zip m.values).drop (m.rows.getD i 0)).take (m.rows.getD (i+1) 0-m.rows.getD i 0)

def coefficient (m : MatrixData) (i j : Nat) : Rat :=
  ((rowEntries m i).filter (fun p => p.1 == j)).map (fun p => p.2.value) |>.sum

def matrixDenote {entries reference} (m : MatrixView entries reference) :
    Fin m.space.payload.value.dimension.val → Fin m.space.payload.value.dimension.val → Rat :=
  fun i j => coefficient m.object.payload.value i.val j.val

theorem matrixView_source_and_scope {entries reference} (m : MatrixView entries reference) :
    m.object.entry.object.payload = matrixValue m.object.payload.value ∧
    m.space.entry.object.payload = spaceValue m.space.payload.value ∧
    Graph.entryRef m.space.entry = m.object.payload.value.space.raw ∧
    MatrixValid m.object.payload.value ∧ MatrixSpaceValid m.object.payload.value m.space.payload.value :=
  ⟨m.object.payload.source,m.space.payload.source,m.space.identity,m.object.payload.valid,m.compatible⟩

theorem matrixDenote_exact {entries reference} (m : MatrixView entries reference)
    (i j : Fin m.space.payload.value.dimension.val) :
    matrixDenote m i j = coefficient m.object.payload.value i.val j.val := rfl

#print axioms unsignedList_complete
#print axioms decodeMatrix_sound
#print axioms decodeMatrix_complete
#print axioms resolveMatrix_complete
#print axioms matrixView_source_and_scope
#print axioms matrixDenote_exact
end SciCert.Scientific.Objects
