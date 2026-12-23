import SciCert.Units
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

namespace SciCert.Scientific.Measures

def dimensionValid (d : SciCert.Dimension) : Prop :=
  ∀ e ∈ [d.length,d.mass,d.time,d.current,d.temperature,d.amount,d.luminousIntensity], -127 ≤ e ∧ e ≤ 127
instance (d : SciCert.Dimension) : Decidable (dimensionValid d) := by unfold dimensionValid; infer_instance

def digestSyntax (s : String) : Bool :=
  s.toList.take 7 == ['s','h','a','2','5','6',':'] && s.toList.length == 71 &&
    (s.toList.drop 7).all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

inductive Ty where
  | difference (dimension : SciCert.Dimension)
  | point (dimension : SciCert.Dimension) (origin : String)
  deriving DecidableEq

def Ty.dimension : Ty → SciCert.Dimension
  | .difference d | .point d _ => d
def Ty.Valid : Ty → Prop
  | .difference d => dimensionValid d
  | .point d origin => dimensionValid d ∧ digestSyntax origin = true
instance (ty : Ty) : Decidable ty.Valid := by cases ty <;> unfold Ty.Valid <;> infer_instance

/-- A reference coordinate in a dimensioned vector space or nominal affine line.
The origin index is not a proof of a physical datum or a 3D frame transform. -/
structure Value (ty : Ty) (Scalar : Type) where
  value : Scalar

def ofQuantity {d Scalar} (x : SciCert.Quantity d Scalar) : Value (.difference d) Scalar := ⟨x.value⟩
def toQuantity {d Scalar} (x : Value (.difference d) Scalar) : SciCert.Quantity d Scalar := ⟨x.value⟩
theorem quantity_roundtrip {d Scalar} (x : SciCert.Quantity d Scalar) : toQuantity (ofQuantity x) = x := rfl

def add {d Scalar} [Add Scalar] (a b : Value (.difference d) Scalar) : Value (.difference d) Scalar :=
  ⟨a.value+b.value⟩
def translate {d origin Scalar} [Add Scalar] (p : Value (.point d origin) Scalar)
    (v : Value (.difference d) Scalar) : Value (.point d origin) Scalar := ⟨p.value+v.value⟩
def subtractPoints {d origin Scalar} [Sub Scalar] (a b : Value (.point d origin) Scalar) :
    Value (.difference d) Scalar := ⟨a.value-b.value⟩
def multiply {d e Scalar} [Mul Scalar] (a : Value (.difference d) Scalar)
    (b : Value (.difference e) Scalar) : Value (.difference (d.product e)) Scalar := ⟨a.value*b.value⟩

theorem point_difference_translation {d origin} (a b : Value (.point d origin) ℝ) :
    translate b (subtractPoints a b) = a := by cases a; cases b; simp [translate,subtractPoints]

structure Unit where
  type : Ty
  scale : ℚ
  offset : ℚ
  deriving DecidableEq

def Unit.Valid (u : Unit) : Prop := u.type.Valid ∧ 0 < u.scale ∧
  match u.type with | .difference _ => u.offset = 0 | .point _ _ => True
instance (u : Unit) : Decidable u.Valid := by unfold Unit.Valid; cases u.type <;> infer_instance

def reference (ty : Ty) : Unit := ⟨ty,1,0⟩

structure Reading (unit : Unit) (Scalar : Type) where
  value : Scalar

def toReferenceQ (u : Unit) (x : Reading u ℚ) : Value u.type ℚ := ⟨u.scale*x.value+u.offset⟩
def fromReferenceQ (u : Unit) (x : Value u.type ℚ) : Reading u ℚ := ⟨(x.value-u.offset)/u.scale⟩
def toReference (u : Unit) (x : Reading u ℝ) : Value u.type ℝ := ⟨(u.scale : ℝ)*x.value+(u.offset : ℝ)⟩
noncomputable def fromReference (u : Unit) (x : Value u.type ℝ) : Reading u ℝ := ⟨(x.value-(u.offset : ℝ))/(u.scale : ℝ)⟩

theorem from_to_reference (u : Unit) (valid : u.Valid) (x : Reading u ℝ) :
    fromReference u (toReference u x) = x := by
  have nonzero : (u.scale : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt valid.2.1
  cases x
  simp [fromReference,toReference,nonzero]

theorem to_from_reference (u : Unit) (valid : u.Valid) (x : Value u.type ℝ) :
    toReference u (fromReference u x) = x := by
  have nonzero : (u.scale : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt valid.2.1
  cases x
  dsimp [fromReference,toReference]
  congr 1
  field_simp [nonzero]
  <;> ring

def convertQ (u v : Unit) (same : u.type = v.type) (x : Reading u ℚ) : Reading v ℚ :=
  fromReferenceQ v (same ▸ toReferenceQ u x)
noncomputable def convert (u v : Unit) (same : u.type = v.type) (x : Reading u ℝ) : Reading v ℝ :=
  fromReference v (same ▸ toReference u x)

theorem convert_preserves_reference (u v : Unit) (valid : v.Valid) (same : u.type = v.type)
    (x : Reading u ℝ) : toReference v (convert u v same x) = same ▸ toReference u x :=
  to_from_reference v valid _

theorem convert_composes (u v w : Unit) (valid : v.Valid) (first : u.type = v.type)
    (second : v.type = w.type) (x : Reading u ℝ) :
    convert v w second (convert u v first x) = convert u w (first.trans second) x := by
  unfold convert
  rw [to_from_reference v valid]
  rcases u with ⟨ut,us,uo⟩
  rcases v with ⟨vt,vs,vo⟩
  rcases w with ⟨wt,ws,wo⟩
  dsimp at first second
  cases first; cases second; rfl

theorem rational_conversion_real (u v : Unit) (same : u.type = v.type) (x : Reading u ℚ) :
    ((convertQ u v same x).value : ℝ) = (convert u v same ⟨(x.value : ℝ)⟩).value := by
  rcases u with ⟨ut,us,uo⟩
  rcases v with ⟨vt,vs,vo⟩
  dsimp at same
  cases same
  simp [convertQ,convert,fromReferenceQ,toReferenceQ,fromReference,toReference]

theorem reference_difference (u : Unit) (a b : Reading u ℝ) :
    (toReference u a).value-(toReference u b).value = (u.scale : ℝ)*(a.value-b.value) := by
  simp only [toReference]
  ring

theorem error_scales (u : Unit) (valid : u.Valid) (a b : Value u.type ℝ) :
    |(fromReference u a).value-(fromReference u b).value| = |a.value-b.value|/(u.scale : ℝ) := by
  have positive : (0 : ℝ) < (u.scale : ℝ) := by exact_mod_cast valid.2.1
  simp only [fromReference]
  rw [← sub_div,abs_div,abs_of_pos positive]
  congr 1
  congr 1
  ring

inductive Operator where | add | sub | mul | div | convert
  deriving DecidableEq

/-- An intrinsic typing derivation. There are deliberately no point+point,
point multiplication, or dimension-only point-origin conversion constructors. -/
inductive Operation : Operator → Ty → Ty → Ty → Type where
  | addDifference (d) : Operation .add (.difference d) (.difference d) (.difference d)
  | pointPlusDifference (d origin) : Operation .add (.point d origin) (.difference d) (.point d origin)
  | differencePlusPoint (d origin) : Operation .add (.difference d) (.point d origin) (.point d origin)
  | subDifference (d) : Operation .sub (.difference d) (.difference d) (.difference d)
  | pointMinusDifference (d origin) : Operation .sub (.point d origin) (.difference d) (.point d origin)
  | pointMinusPoint (d origin) : Operation .sub (.point d origin) (.point d origin) (.difference d)
  | multiply (d e) : Operation .mul (.difference d) (.difference e) (.difference (d.product e))
  | divide (d e) (result : SciCert.Dimension)
      (exact : result = ⟨d.length-e.length,d.mass-e.mass,d.time-e.time,d.current-e.current,
        d.temperature-e.temperature,d.amount-e.amount,d.luminousIntensity-e.luminousIntensity⟩) :
      Operation .div (.difference d) (.difference e) (.difference result)
  | conversion (ty) : Operation .convert ty ty ty

def infer (op : Operator) (a b : Ty) : Option ((out : Ty) × Operation op a b out) :=
  match op,a,b with
  | .add,.difference d,.difference e =>
    if h : e=d then some ⟨.difference d,by cases h; exact .addDifference d⟩ else none
  | .add,.point d origin,.difference e =>
    if h : e=d then some ⟨.point d origin,by cases h; exact .pointPlusDifference d origin⟩ else none
  | .add,.difference d,.point e origin =>
    if h : e=d then some ⟨.point d origin,by cases h; exact .differencePlusPoint d origin⟩ else none
  | .sub,.difference d,.difference e =>
    if h : e=d then some ⟨.difference d,by cases h; exact .subDifference d⟩ else none
  | .sub,.point d origin,.difference e =>
    if h : e=d then some ⟨.point d origin,by cases h; exact .pointMinusDifference d origin⟩ else none
  | .sub,.point d origin,.point e other =>
    if h : e=d then
      if j : other=origin then
        some ⟨.difference d,by cases h; cases j; exact .pointMinusPoint _ _⟩ else none
    else none
  | .mul,.difference d,.difference e => some ⟨.difference (d.product e),.multiply d e⟩
  | .div,.difference d,.difference e =>
    some ⟨.difference ⟨d.length-e.length,d.mass-e.mass,d.time-e.time,d.current-e.current,
      d.temperature-e.temperature,d.amount-e.amount,d.luminousIntensity-e.luminousIntensity⟩,.divide d e _ rfl⟩
  | .convert,a,b => if h : b=a then some ⟨a,by cases h; exact .conversion a⟩ else none
  | _,_,_ => none

theorem infer_complete {op a b out} (typed : Operation op a b out) :
    infer op a b = some ⟨out,typed⟩ := by
  cases typed with
  | divide d e result exact => cases exact; simp [infer]
  | _ => simp [infer]

def Operation.evaluateQ {op a b c} (_typed : Operation op a b c)
    (x : Value a ℚ) (y : Value b ℚ) : Value c ℚ :=
  ⟨match op with
   | .add => x.value+y.value
   | .sub => x.value-y.value
   | .mul => x.value*y.value
   | .div => x.value/y.value
   | .convert => x.value⟩

noncomputable def Operation.evaluate {op a b c} (_typed : Operation op a b c)
    (x : Value a ℝ) (y : Value b ℝ) : Value c ℝ :=
  ⟨match op with
   | .add => x.value+y.value
   | .sub => x.value-y.value
   | .mul => x.value*y.value
   | .div => x.value/y.value
   | .convert => x.value⟩

def Operation.Safe {op a b c} (_typed : Operation op a b c) (y : Value b ℚ) : Prop :=
  op = .div → y.value ≠ 0
instance {op a b c} (typed : Operation op a b c) (y : Value b ℚ) : Decidable (typed.Safe y) := by
  unfold Operation.Safe; infer_instance

theorem operation_rational_real {op a b c} (typed : Operation op a b c)
    (x : Value a ℚ) (y : Value b ℚ) :
    ((typed.evaluateQ x y).value : ℝ) = (typed.evaluate ⟨(x.value : ℝ)⟩ ⟨(y.value : ℝ)⟩).value := by
  cases op <;> simp [Operation.evaluateQ,Operation.evaluate]

#print axioms quantity_roundtrip
#print axioms point_difference_translation
#print axioms from_to_reference
#print axioms to_from_reference
#print axioms convert_preserves_reference
#print axioms convert_composes
#print axioms rational_conversion_real
#print axioms reference_difference
#print axioms error_scales
#print axioms operation_rational_real
#print axioms infer_complete
end SciCert.Scientific.Measures
