import ScientificScalars

namespace SciCert.Scientific
open SciCert.Wire
abbrev Json := SciCert.Wire.Value

def TyValid : Ty → Prop
  | .index n => n.val ≤ 9223372036854775807
  | .vector n _ frame domain => n.val ≤ 9223372036854775807 ∧
    Graph.digestSyntax frame = true ∧ Graph.digestSyntax domain = true
  | _ => True

instance (τ : Ty) : Decidable (TyValid τ) := by cases τ <;> unfold TyValid <;> infer_instance

def typeValue : Ty → Json
  | .bool => .object [("tag",.string "bool")]
  | .nat => .object [("tag",.string "nat")]
  | .quantity u => .object [("tag",.string "quantity"),("unit",dimensionValue u)]
  | .interval u => .object [("tag",.string "interval"),("unit",dimensionValue u)]
  | .index n => .object [("extent",.integer (Int.ofNat n.val)),("tag",.string "index")]
  | .vector n u frame domain => .object [("domain",.string domain),("frame",.string frame),
    ("length",.integer (Int.ofNat n.val)),("tag",.string "vector"),("unit",dimensionValue u)]

def extractType : Json → Option Ty
  | .object [("tag",.string "bool")] => some .bool
  | .object [("tag",.string "nat")] => some .nat
  | .object [("tag",.string "quantity"),("unit",u)] => return .quantity (← decodeDimension u)
  | .object [("tag",.string "interval"),("unit",u)] => return .interval (← decodeDimension u)
  | .object [("extent",.integer (.ofNat n)),("tag",.string "index")] =>
    if h : 0 < n then some (Ty.index ⟨n,h⟩) else none
  | .object [("domain",.string domain),("frame",.string frame),("length",.integer (.ofNat n)),
      ("tag",.string "vector"),("unit",u)] => do
    let u ← decodeDimension u
    if h : 0 < n then some (Ty.vector ⟨n,h⟩ u frame domain) else none
  | _ => none

def decodeType := Graph.checkedDecode extractType typeValue TyValid

theorem decodeType_sound {v : Json} {τ : Ty} (h : decodeType v = some τ) :
    v = typeValue τ ∧ TyValid τ := Graph.checkedDecode_sound h

theorem decodeType_complete (τ : Ty) (valid : TyValid τ) : decodeType (typeValue τ) = some τ := by
  apply Graph.checkedDecode_complete _ rfl valid
  cases τ with
  | bool | nat => rfl
  | quantity u | interval u => simp [typeValue,extractType,decodeDimension_complete]
  | index n =>
    change (if h : 0 < n.val then some (Ty.index ⟨n.val,h⟩) else none) = some (Ty.index n)
    simp [n.property]
  | vector n u f d =>
    change ((decodeDimension (dimensionValue u)).bind (fun u =>
      if h : 0 < n.val then some (Ty.vector ⟨n.val,h⟩ u f d) else none)) = some (Ty.vector n u f d)
    rw [decodeDimension_complete]
    exact dif_pos n.property

def sourceNameChar (c : Char) : Bool := Graph.letter c || ('0' ≤ c && c ≤ '9') || c == '_' || c == '.' || c == '-'
def sourceName (s : String) : Bool := !s.isEmpty && s.toList.all sourceNameChar

def SourceValid : Source → Prop
  | .publicData => True
  | .observed s | .calibration s | .latent s => sourceName s = true

instance (s : Source) : Decidable (SourceValid s) := by cases s <;> unfold SourceValid <;> infer_instance

def sourceString : Source → String
  | .publicData => "Public"
  | .observed s => "Observed:"++s
  | .calibration s => "Calibration:"++s
  | .latent s => "Latent:"++s

def extractSource (s : String) : Option Source :=
  match s.toList with
  | ['P','u','b','l','i','c'] => some .publicData
  | 'O'::'b'::'s'::'e'::'r'::'v'::'e'::'d'::':'::cs => some (.observed (String.mk cs))
  | 'C'::'a'::'l'::'i'::'b'::'r'::'a'::'t'::'i'::'o'::'n'::':'::cs => some (.calibration (String.mk cs))
  | 'L'::'a'::'t'::'e'::'n'::'t'::':'::cs => some (.latent (String.mk cs))
  | _ => none

def decodeSource (s : String) : Option Source :=
  match extractSource s with
  | none => none
  | some candidate => if s = sourceString candidate ∧ SourceValid candidate then some candidate else none

theorem decodeSource_sound {s : String} {r : Source} (h : decodeSource s = some r) :
    s = sourceString r ∧ SourceValid r := by
  unfold decodeSource at h
  cases e : extractSource s with
  | none => simp [e] at h
  | some r' =>
    rw [e] at h
    change (if s = sourceString r' ∧ SourceValid r' then some r' else none) = some r at h
    split at h
    · cases h; assumption
    · contradiction

theorem extractSource_complete (s : Source) : extractSource (sourceString s) = some s := by
  cases s <;> rfl

theorem decodeSource_complete (s : Source) (valid : SourceValid s) :
    decodeSource (sourceString s) = some s := by
  simp [decodeSource,extractSource_complete,valid]

def sourceValue (s : Source) : Json := .string (sourceString s)
def decodeSourceValue : Json → Option Source
  | .string s => decodeSource s
  | _ => none

def BinderValid (b : Binder) : Prop :=
  TyValid b.type ∧ b.information.Nodup ∧ ∀ s ∈ b.information, SourceValid s

instance (b : Binder) : Decidable (BinderValid b) := by unfold BinderValid; infer_instance

def binderValue (b : Binder) : Json := .object [("information",.array (b.information.map sourceValue)),("type",typeValue b.type)]

def extractBinder : Json → Option Binder
  | .object [("information",.array labels),("type",ty)] => do
    let type ← decodeType ty
    let information ← labels.mapM decodeSourceValue
    return ⟨type,information⟩
  | _ => none

def decodeBinder := Graph.checkedDecode extractBinder binderValue BinderValid

theorem decodeBinder_sound {v : Json} {b : Binder} (h : decodeBinder v = some b) :
    v = binderValue b ∧ BinderValid b := Graph.checkedDecode_sound h

private theorem labels_roundtrip (ss : List Source) (valid : ∀ s ∈ ss, SourceValid s) :
    (ss.map sourceValue).mapM decodeSourceValue = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have head := decodeSource_complete s (valid s (by simp))
    have tail := ih (fun s hs => valid s (by simp [hs]))
    simp only [List.map_cons,List.mapM_cons,sourceValue,decodeSourceValue,head,tail]
    rfl

theorem decodeBinder_complete (b : Binder) (valid : BinderValid b) :
    decodeBinder (binderValue b) = some b := by
  apply Graph.checkedDecode_complete _ rfl valid
  change (do
    let τ ← decodeType (typeValue b.type)
    let information ← (b.information.map sourceValue).mapM decodeSourceValue
    pure ⟨τ,information⟩) = some b
  rw [decodeType_complete b.type valid.1]
  change ((b.information.map sourceValue).mapM decodeSourceValue).bind _ = some b
  rw [labels_roundtrip b.information valid.2.2]
  rfl

#print axioms decodeType_sound
#print axioms decodeType_complete
#print axioms decodeSource_sound
#print axioms extractSource_complete
#print axioms decodeSource_complete
#print axioms decodeBinder_sound
#print axioms decodeBinder_complete
end SciCert.Scientific
