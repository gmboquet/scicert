import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Defs

/-! Experimental scientific term core. This is not an admitted wire decoder.
    The indices below are data, never producer-supplied Lean declarations. -/
namespace SciCert.Scientific

/- Current type-wire frame/domain indices are SHA256 strings, not object refs.
   Information source names are separately tagged strings. Equality is exact;
   neither a shared dimension nor a shared digest prefix induces a conversion. -/
abbrev Nominal := String

def DimensionValid (es : List Int) : Prop :=
  es.length = 7 ∧ ∀ e ∈ es, -127 ≤ e ∧ e ≤ 127

instance (es : List Int) : Decidable (DimensionValid es) := by
  unfold DimensionValid; infer_instance

abbrev Dimension := {es : List Int // DimensionValid es}
abbrev Extent := {n : Nat // 0 < n}

def dimension? (es : List Int) : Option Dimension :=
  if h : DimensionValid es then some ⟨es,h⟩ else none

theorem dimension_sound {es : List Int} {u : Dimension}
    (h : dimension? es = some u) : u.val = es ∧ DimensionValid es := by
  unfold dimension? at h
  split at h
  · cases h; exact ⟨rfl,by assumption⟩
  · contradiction

theorem dimension_complete (u : Dimension) : dimension? u.val = some u := by
  simp [dimension?,u.property]

def dimensionless : Dimension := ⟨[0,0,0,0,0,0,0],by decide⟩

inductive Ty where
  | bool | nat
  | index (extent : Extent)
  | quantity (unit : Dimension)
  | interval (unit : Dimension)
  | vector (extent : Extent) (unit : Dimension) (frame domain : Nominal)
  deriving DecidableEq

inductive Source where
  | publicData
  | observed (experiment : Nominal)
  | calibration (record : Nominal)
  | latent (parameter : Nominal)
  deriving DecidableEq, Repr

structure Binder where
  type : Ty
  information : List Source
  deriving DecidableEq

abbrev Context := List Binder

/- De Bruijn indices are represented by a scoped, typed membership proof.
   Zero is the innermost binder. There is no coercion from Bool or Nat. -/
inductive Var : Context → Ty → Type where
  | zero (b : Binder) (Γ : Context) : Var (b::Γ) b.type
  | succ {Γ τ} (b : Binder) (v : Var Γ τ) : Var (b::Γ) τ

def Var.information {Γ τ} : Var Γ τ → List Source
  | .zero b _ => b.information.filter (· != .publicData)
  | .succ _ v => v.information

def Var.index {Γ τ} : Var Γ τ → Nat
  | .zero _ _ => 0
  | .succ _ v => v.index+1

def lookupVar : (Γ : Context) → Nat → Option ((τ : Ty) × Var Γ τ)
  | [], _ => none
  | b::Γ, 0 => some ⟨b.type,.zero b Γ⟩
  | b::Γ, i+1 => do
    let ⟨τ,v⟩ ← lookupVar Γ i
    some ⟨τ,.succ b v⟩

theorem lookupVar_exact {Γ τ} (v : Var Γ τ) : lookupVar Γ v.index = some ⟨τ,v⟩ := by
  induction v with
  | zero => rfl
  | succ b v ih => simp [Var.index,lookupVar,ih]

/- Scalar models separate the exact executable rational interpretation from the
   mathematical real interpretation. The real comparison below is noncomputable;
   it is a denotation and must never be installed as an executable real oracle. -/
structure ScalarModel where
  Carrier : Type
  equal : DecidableEq Carrier
  zero : Carrier
  rational : Rat → Carrier
  add : Carrier → Carrier → Carrier
  sub : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  div : Carrier → Carrier → Carrier
  le : Carrier → Carrier → Bool


abbrev rationalModel : ScalarModel where
  Carrier := Rat
  equal := inferInstance
  zero := 0
  rational := id
  add := (·+·)
  sub := (·-·)
  mul := (·*·)
  div := (·/·)
  le := fun a b => decide (a ≤ b)

noncomputable abbrev realModel : ScalarModel := by
  classical
  exact { Carrier := ℝ
          equal := inferInstance
          zero := 0
          rational := fun q => (q : ℝ)
          add := (·+·)
          sub := (·-·)
          mul := (·*·)
          div := (·/·)
          le := fun a b => decide (a ≤ b) }

structure IntervalValue (K : ScalarModel) where
  lower : K.Carrier
  upper : K.Carrier
  ordered : K.le lower upper = true

def Value (K : ScalarModel) : Ty → Type
  | .bool => Bool
  | .nat => Nat
  | .index n => Fin n.val
  | .quantity _ => K.Carrier
  | .interval _ => IntervalValue K
  | .vector n _ _ _ => Fin n.val → K.Carrier

abbrev Env (K : ScalarModel) (Γ : Context) := ∀ {τ}, Var Γ τ → Value K τ

#print axioms dimension_sound
#print axioms dimension_complete
#print axioms lookupVar_exact
end SciCert.Scientific
