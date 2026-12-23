import ScientificSubstitution

namespace SciCert.Scientific

/- This raw algebra is AFTER scalar/field decoding. Rat and Dimension are not
   arbitrary strings. ScientificWire supplies that separate boundary. -/
inductive RawTerm where
  | var (index : Nat)
  | literal (q : Rat) (unit : Dimension)
  | boolean (b : Bool)
  | natural (n : Nat)
  | add (a b : RawTerm)
  | sub (a b : RawTerm)
  | mul (a b : RawTerm)
  | div (a b : RawTerm)
  | le (a b : RawTerm)
  | ite (c yes no : RawTerm)
  deriving DecidableEq

def erase {Γ τ} : Term Γ τ → RawTerm
  | .var v => .var v.index
  | .literal q u => .literal q u
  | .boolean b => .boolean b
  | .natural n => .natural n
  | .add a b => .add (erase a) (erase b)
  | .sub a b => .sub (erase a) (erase b)
  | .mul a b _ _ => .mul (erase a) (erase b)
  | .div a b _ _ => .div (erase a) (erase b)
  | .le a b => .le (erase a) (erase b)
  | .ite c a b => .ite (erase c) (erase a) (erase b)

def quantity {Γ} : ((τ : Ty) × Term Γ τ) → Option ((u : Dimension) × Term Γ (.quantity u))
  | ⟨.quantity u,t⟩ => some ⟨u,t⟩
  | _ => none

def expect {Γ} (τ : Ty) (result : (κ : Ty) × Term Γ κ) : Option (Term Γ τ) :=
  if h : result.1 = τ then some (h ▸ result.2) else none

def infer (Γ : Context) : RawTerm → Option ((τ : Ty) × Term Γ τ)
  | .var i => do
    let ⟨τ,v⟩ ← lookupVar Γ i
    some ⟨τ,.var v⟩
  | .literal q u => some ⟨.quantity u,.literal q u⟩
  | .boolean b => some ⟨.bool,.boolean b⟩
  | .natural n => some ⟨.nat,.natural n⟩
  | .add a b => do
    let ⟨u,a⟩ ← (infer Γ a) >>= quantity
    let b ← infer Γ b >>= expect (.quantity u)
    some ⟨.quantity u,.add a b⟩
  | .sub a b => do
    let ⟨u,a⟩ ← (infer Γ a) >>= quantity
    let b ← infer Γ b >>= expect (.quantity u)
    some ⟨.quantity u,.sub a b⟩
  | .le a b => do
    let ⟨u,a⟩ ← (infer Γ a) >>= quantity
    let b ← infer Γ b >>= expect (.quantity u)
    some ⟨.bool,.le a b⟩
  | .mul a b => do
    let ⟨u,a⟩ ← (infer Γ a) >>= quantity
    let ⟨v,b⟩ ← (infer Γ b) >>= quantity
    let es := List.zipWith (·+·) u.val v.val
    if h : DimensionValid es then
      some ⟨.quantity ⟨es,h⟩,.mul a b ⟨es,h⟩ rfl⟩
    else none
  | .div a b => do
    let ⟨u,a⟩ ← (infer Γ a) >>= quantity
    let ⟨v,b⟩ ← (infer Γ b) >>= quantity
    let es := List.zipWith (·-·) u.val v.val
    if h : DimensionValid es then
      some ⟨.quantity ⟨es,h⟩,.div a b ⟨es,h⟩ rfl⟩
    else none
  | .ite c a b => do
    let c ← infer Γ c >>= expect .bool
    let ⟨τ,a⟩ ← infer Γ a
    let b ← infer Γ b >>= expect τ
    some ⟨τ,.ite c a b⟩

theorem infer_complete {Γ τ} (t : Term Γ τ) : infer Γ (erase t) = some ⟨τ,t⟩ := by
  induction t with
  | var v => simp [erase,infer,lookupVar_exact]
  | literal | boolean | natural => rfl
  | add | sub | le | ite => simp [erase,infer,quantity,expect, *]
  | mul a b w units ia ib =>
    have valid : DimensionValid (List.zipWith (·+·) _ _) := units ▸ w.property
    cases w; cases units
    simp [erase,infer,ia,ib,quantity,valid]
  | div a b w units ia ib =>
    have valid : DimensionValid (List.zipWith (·-·) _ _) := units ▸ w.property
    cases w; cases units
    simp [erase,infer,ia,ib,quantity,valid]

/- The final equality guard makes exact source identity part of the accepting
   interface, independently of extractor control flow. It is not a type cast. -/
def elaborate (Γ : Context) (raw : RawTerm) : Option ((τ : Ty) × Term Γ τ) := do
  let result ← infer Γ raw
  if erase result.2 = raw then some result else none

def HasType (Γ : Context) (raw : RawTerm) (τ : Ty) : Prop :=
  ∃ t : Term Γ τ, erase t = raw

theorem elaborate_sound {Γ raw τ} {t : Term Γ τ}
    (h : elaborate Γ raw = some ⟨τ,t⟩) : erase t = raw ∧ HasType Γ raw τ := by
  unfold elaborate at h
  cases result : infer Γ raw with
  | none => simp [result] at h
  | some candidate =>
    rw [result] at h
    change (if erase candidate.2 = raw then some candidate else none) = some ⟨τ,t⟩ at h
    split at h
    · cases h; exact ⟨by assumption,⟨t,by assumption⟩⟩
    · contradiction

theorem elaborate_complete {Γ τ} (t : Term Γ τ) :
    elaborate Γ (erase t) = some ⟨τ,t⟩ := by
  simp [elaborate,infer_complete]

theorem typing_iff_elaboration {Γ raw τ} : HasType Γ raw τ ↔
    ∃ t : Term Γ τ, elaborate Γ raw = some ⟨τ,t⟩ := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨t,elaborate_complete t⟩
  · rintro ⟨t,h⟩; exact (elaborate_sound h).2

#print axioms infer_complete
#print axioms elaborate_sound
#print axioms elaborate_complete
#print axioms typing_iff_elaboration
end SciCert.Scientific
