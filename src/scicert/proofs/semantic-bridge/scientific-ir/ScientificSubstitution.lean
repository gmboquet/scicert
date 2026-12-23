import ScientificTerms

namespace SciCert.Scientific

abbrev Substitution (Γ Δ : Context) := ∀ {τ}, Var Γ τ → Term Δ τ

def substitute {Γ Δ τ} (σ : Substitution Γ Δ) : Term Γ τ → Term Δ τ
  | .var v => σ v
  | .literal q u => .literal q u
  | .boolean b => .boolean b
  | .natural n => .natural n
  | .add a b => .add (substitute σ a) (substitute σ b)
  | .sub a b => .sub (substitute σ a) (substitute σ b)
  | .mul a b w h => .mul (substitute σ a) (substitute σ b) w h
  | .div a b w h => .div (substitute σ a) (substitute σ b) w h
  | .le a b => .le (substitute σ a) (substitute σ b)
  | .ite c a b => .ite (substitute σ c) (substitute σ a) (substitute σ b)

def pullEnv {K Γ Δ} (σ : Substitution Γ Δ) (ρ : Env K Δ) : Env K Γ :=
  fun v => denote ρ (σ v)

theorem denote_substitute {K Γ Δ τ} (σ : Substitution Γ Δ) (ρ : Env K Δ)
    (t : Term Γ τ) : denote ρ (substitute σ t) = denote (pullEnv σ ρ) t := by
  induction t <;> simp only [substitute,denote,pullEnv, *]

/- Replacements must themselves be safe. Dropping this premise would let a
   substitution hide division-by-zero inside a source variable. -/
theorem safe_substitute {K Γ Δ τ} (σ : Substitution Γ Δ) (ρ : Env K Δ)
    (replacements : ∀ {κ} (v : Var Γ κ), Safe ρ (σ v)) (t : Term Γ τ) :
    Safe ρ (substitute σ t) ↔ Safe (pullEnv σ ρ) t := by
  induction t with
  | var v => simpa only [substitute,Safe,iff_true] using replacements v
  | literal | boolean | natural => rfl
  | add | sub | mul | le | ite => simp only [substitute,Safe, *]
  | div => simp only [substitute,Safe,denote_substitute, *]

def ExpandedEffects {Γ Δ τ} (σ : Substitution Γ Δ) : Term Γ τ → List Source
  | .var v => (σ v).effects
  | .literal _ _ | .boolean _ | .natural _ => []
  | .add a b | .sub a b | .mul a b _ _ | .div a b _ _ | .le a b =>
    ExpandedEffects σ a ++ ExpandedEffects σ b
  | .ite c a b => ExpandedEffects σ c ++ ExpandedEffects σ a ++ ExpandedEffects σ b

theorem effects_substitute {Γ Δ τ} (σ : Substitution Γ Δ) (t : Term Γ τ) :
    (substitute σ t).effects = ExpandedEffects σ t := by
  induction t <;> simp only [substitute,Term.effects,ExpandedEffects, *]

def RespectsInformation {Γ Δ} (σ : Substitution Γ Δ) : Prop :=
  ∀ {τ} (v : Var Γ τ) s, s ∈ (σ v).effects → s ∈ v.information

theorem substitution_effects_subset {Γ Δ τ} (σ : Substitution Γ Δ)
    (respects : RespectsInformation σ) (t : Term Γ τ) :
    ∀ s ∈ (substitute σ t).effects, s ∈ t.effects := by
  induction t with
  | var v => exact respects v
  | literal | boolean | natural => simp [substitute,Term.effects]
  | add | sub | mul | div | le | ite =>
    simp only [substitute,Term.effects,List.mem_append] at *
    aesop

theorem substitution_preserves_policy {Γ Δ τ} (σ : Substitution Γ Δ)
    (respects : RespectsInformation σ) (t : Term Γ τ) {P : Source → Prop}
    (bound : EffectBound t P) : EffectBound (substitute σ t) P :=
  fun s hs => bound s (substitution_effects_subset σ respects t s hs)

def weaken {Γ τ} (b : Binder) (t : Term Γ τ) : Term (b::Γ) τ :=
  substitute (fun v => .var (.succ b v)) t

theorem weakening_effects {Γ τ} (b : Binder) (t : Term Γ τ) :
    (weaken b t).effects = t.effects := by
  induction t <;> simp only [weaken,substitute,Term.effects,Var.information] at * <;> simp_all

def pushEnv {K Γ} (b : Binder) (value : Value K b.type) (ρ : Env K Γ) : Env K (b::Γ)
  | _, .zero _ _ => value
  | _, .succ _ v => ρ v

theorem weakening_denote {K Γ τ} (b : Binder) (value : Value K b.type)
    (ρ : Env K Γ) (t : Term Γ τ) : denote (pushEnv b value ρ) (weaken b t) = denote ρ t := by
  rw [weaken,denote_substitute]
  rfl

theorem weakening_safe {K Γ τ} (b : Binder) (value : Value K b.type)
    (ρ : Env K Γ) (t : Term Γ τ) : Safe (pushEnv b value ρ) (weaken b t) ↔ Safe ρ t := by
  exact safe_substitute (fun v => .var (.succ b v)) (pushEnv b value ρ) (fun _ => True.intro) t

def liftSubstitution {Γ Δ} (b : Binder) (σ : Substitution Γ Δ) : Substitution (b::Γ) (b::Δ)
  | _, .zero _ _ => .var (.zero b Δ)
  | _, .succ _ v => weaken b (σ v)

theorem pullEnv_lift {K Γ Δ} (b : Binder) (value : Value K b.type)
    (σ : Substitution Γ Δ) (ρ : Env K Δ) :
    (pullEnv (liftSubstitution b σ) (pushEnv b value ρ) : Env K (b::Γ)) =
      (pushEnv b value (pullEnv σ ρ) : Env K (b::Γ)) := by
  funext τ v
  cases v with
  | zero => rfl
  | succ _ v => exact weakening_denote b value ρ (σ v)

theorem lift_safe {K Γ Δ} (b : Binder) (value : Value K b.type)
    (σ : Substitution Γ Δ) (ρ : Env K Δ)
    (h : ∀ {τ} (v : Var Γ τ), Safe ρ (σ v)) :
    ∀ {τ} (v : Var (b::Γ) τ), Safe (pushEnv b value ρ) (liftSubstitution b σ v) := by
  intro τ v
  cases v with
  | zero => trivial
  | succ _ v => exact (weakening_safe b value ρ (σ v)).mpr (h v)

theorem substitution_identity {Γ τ} (t : Term Γ τ) : substitute (fun v => .var v) t = t := by
  induction t <;> simp only [substitute, *]

theorem substitution_compose {Γ Δ Ξ τ} (σ : Substitution Γ Δ) (υ : Substitution Δ Ξ)
    (t : Term Γ τ) : substitute υ (substitute σ t) = substitute (fun v => substitute υ (σ v)) t := by
  induction t <;> simp only [substitute, *]

#print axioms denote_substitute
#print axioms safe_substitute
#print axioms effects_substitute
#print axioms substitution_effects_subset
#print axioms substitution_preserves_policy
#print axioms weakening_effects
#print axioms weakening_denote
#print axioms weakening_safe
#print axioms pullEnv_lift
#print axioms lift_safe
#print axioms substitution_identity
#print axioms substitution_compose
end SciCert.Scientific
