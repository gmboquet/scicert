import ScientificTypes

namespace SciCert.Scientific

/- Every constructor carries its exact structural indices. In particular, a
   quantity operation cannot manufacture a nominal conversion or overflow a unit.
   Interval/vector values may be bound or selected; no unchecked constructors. -/
inductive Term (Γ : Context) : Ty → Type where
  | var {τ} (v : Var Γ τ) : Term Γ τ
  | literal (q : Rat) (u : Dimension) : Term Γ (.quantity u)
  | boolean (b : Bool) : Term Γ .bool
  | natural (n : Nat) : Term Γ .nat
  | add {u} (a b : Term Γ (.quantity u)) : Term Γ (.quantity u)
  | sub {u} (a b : Term Γ (.quantity u)) : Term Γ (.quantity u)
  | mul {u v} (a : Term Γ (.quantity u)) (b : Term Γ (.quantity v))
      (w : Dimension) (units : w.val = List.zipWith (·+·) u.val v.val) : Term Γ (.quantity w)
  | div {u v} (a : Term Γ (.quantity u)) (b : Term Γ (.quantity v))
      (w : Dimension) (units : w.val = List.zipWith (·-·) u.val v.val) : Term Γ (.quantity w)
  | le {u} (a b : Term Γ (.quantity u)) : Term Γ .bool
  | ite {τ} (c : Term Γ .bool) (yes no : Term Γ τ) : Term Γ τ

def Term.effects {Γ τ} : Term Γ τ → List Source
  | .var v => v.information
  | .literal _ _ | .boolean _ | .natural _ => []
  | .add a b | .sub a b | .mul a b _ _ | .div a b _ _ | .le a b => a.effects ++ b.effects
  | .ite c a b => c.effects ++ a.effects ++ b.effects

def denote {K Γ τ} (ρ : Env K Γ) : Term Γ τ → Value K τ
  | .var v => ρ v
  | .literal q _ => K.rational q
  | .boolean b => b
  | .natural n => n
  | .add a b => K.add (denote ρ a) (denote ρ b)
  | .sub a b => K.sub (denote ρ a) (denote ρ b)
  | .mul a b _ _ => K.mul (denote ρ a) (denote ρ b)
  | .div a b _ _ => K.div (denote ρ a) (denote ρ b)
  | .le a b => K.le (denote ρ a) (denote ρ b)
  | .ite c a b => match (denote ρ c : Bool) with
    | true => denote ρ a
    | false => denote ρ b

/- Total field division alone is not an admissible meaning for partial source
   expressions. Safe retains every inherited guard, INCLUDING dead branches. -/
def Safe {K Γ τ} (ρ : Env K Γ) : Term Γ τ → Prop
  | .var _ | .literal _ _ | .boolean _ | .natural _ => True
  | .add a b | .sub a b | .mul a b _ _ | .le a b => Safe ρ a ∧ Safe ρ b
  | .div a b _ _ => Safe ρ a ∧ Safe ρ b ∧ denote ρ b ≠ K.zero
  | .ite c a b => Safe ρ c ∧ Safe ρ a ∧ Safe ρ b

def safeDecidable {K Γ τ} (ρ : Env K Γ) : (t : Term Γ τ) → Decidable (Safe ρ t)
  | .var _ | .literal _ _ | .boolean _ | .natural _ => isTrue trivial
  | .add a b | .sub a b | .mul a b _ _ | .le a b => by
    letI := safeDecidable ρ a
    letI := safeDecidable ρ b
    change Decidable (Safe ρ a ∧ Safe ρ b)
    infer_instance
  | .div a b _ _ => by
    letI := safeDecidable ρ a
    letI := safeDecidable ρ b
    letI := K.equal
    change Decidable (Safe ρ a ∧ Safe ρ b ∧ (denote ρ b : K.Carrier) ≠ K.zero)
    infer_instance
  | .ite c a b => by
    letI := safeDecidable ρ c
    letI := safeDecidable ρ a
    letI := safeDecidable ρ b
    change Decidable (Safe ρ c ∧ Safe ρ a ∧ Safe ρ b)
    infer_instance

instance {K Γ τ} (ρ : Env K Γ) (t : Term Γ τ) : Decidable (Safe ρ t) := safeDecidable ρ t

def evaluate {K Γ τ} (ρ : Env K Γ) (t : Term Γ τ) : Option (Value K τ) :=
  if Safe ρ t then some (denote ρ t) else none

theorem evaluate_exact {K Γ τ} (ρ : Env K Γ) (t : Term Γ τ) (v : Value K τ) :
    evaluate ρ t = some v ↔ Safe ρ t ∧ denote ρ t = v := by
  unfold evaluate; split <;> simp_all

def EffectBound {Γ τ} (t : Term Γ τ) (permitted : Source → Prop) : Prop :=
  ∀ s ∈ t.effects, permitted s

/- Public binders have no source labels: related environments must agree on
   them. A label is not itself a value or evidence of a sampling mechanism. -/
def Related {K Γ} (permitted : Source → Prop) (ρ η : Env K Γ) : Prop :=
  ∀ {τ} (v : Var Γ τ), (∀ s ∈ v.information, permitted s) → ρ v = η v

private theorem bound_pair {A B : List Source} {P : Source → Prop}
    (h : ∀ s ∈ A++B, P s) : (∀ s ∈ A,P s) ∧ (∀ s ∈ B,P s) := by
  exact ⟨fun s hs => h s (List.mem_append_left B hs),
    fun s hs => h s (List.mem_append_right A hs)⟩

theorem denote_noninterference {K Γ τ} {ρ η : Env K Γ} {P : Source → Prop}
    (related : Related P ρ η) (t : Term Γ τ) (bound : EffectBound t P) :
    denote ρ t = denote η t := by
  induction t with
  | var v => exact related v bound
  | literal | boolean | natural => rfl
  | add a b ia ib | sub a b ia ib | mul a b w h ia ib | div a b w h ia ib | le a b ia ib =>
    obtain ⟨ha,hb⟩ := bound_pair bound
    simp only [denote,ia ha,ib hb]
  | ite c a b ic ia ib =>
    obtain ⟨hca,hb⟩ := bound_pair bound
    obtain ⟨hc,ha⟩ := bound_pair hca
    simp only [denote,ic hc,ia ha,ib hb]

theorem safe_noninterference {K Γ τ} {ρ η : Env K Γ} {P : Source → Prop}
    (related : Related P ρ η) (t : Term Γ τ) (bound : EffectBound t P) :
    Safe ρ t ↔ Safe η t := by
  induction t with
  | var | literal | boolean | natural => rfl
  | add a b ia ib | sub a b ia ib | mul a b w h ia ib | le a b ia ib =>
    obtain ⟨ha,hb⟩ := bound_pair bound
    simp only [Safe,ia ha,ib hb]
  | div a b w h ia ib =>
    obtain ⟨ha,hb⟩ := bound_pair bound
    simp only [Safe,ia ha,ib hb,denote_noninterference related b hb]
  | ite c a b ic ia ib =>
    obtain ⟨hca,hb⟩ := bound_pair bound
    obtain ⟨hc,ha⟩ := bound_pair hca
    simp only [Safe,ic hc,ia ha,ib hb]

#print axioms evaluate_exact
#print axioms denote_noninterference
#print axioms safe_noninterference
end SciCert.Scientific
