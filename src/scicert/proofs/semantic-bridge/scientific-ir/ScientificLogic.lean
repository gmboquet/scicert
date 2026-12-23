import ScientificElaboration

namespace SciCert.Scientific

/- These are the logical/scalar forms of the scientific IR. Registered model,
   experiment, event and procedure predicates require their own typed payload
   extension and are NOT represented by arbitrary producer-defined Lean Props. -/
inductive Formula : Context → Type where
  | truth {Γ} : Formula Γ
  | falsity {Γ} : Formula Γ
  | eq {Γ τ} (a b : Term Γ τ) : Formula Γ
  | le {Γ u} (a b : Term Γ (.quantity u)) : Formula Γ
  | and {Γ} (a b : Formula Γ) : Formula Γ
  | or {Γ} (a b : Formula Γ) : Formula Γ
  | implies {Γ} (a b : Formula Γ) : Formula Γ
  | all {Γ} (b : Binder) (body : Formula (b::Γ)) : Formula Γ
  | ex {Γ} (b : Binder) (body : Formula (b::Γ)) : Formula Γ

def truth {K Γ} (ρ : Env K Γ) : Formula Γ → Prop
  | .truth => True
  | .falsity => False
  | .eq a b => denote ρ a = denote ρ b
  | .le a b => K.le (denote ρ a) (denote ρ b) = true
  | .and a b => truth ρ a ∧ truth ρ b
  | .or a b => truth ρ a ∨ truth ρ b
  | .implies a b => truth ρ a → truth ρ b
  | .all b body => ∀ value : Value K b.type, truth (pushEnv b value ρ) body
  | .ex b body => ∃ value : Value K b.type, truth (pushEnv b value ρ) body

/- Well-definedness is outside Boolean implication/disjunction. An unsafe atom
   cannot be hidden by a false antecedent, an unused disjunct or an existential.
   This is the conservative guarded profile; more permissive guarded quantifiers
   would require a fresh explicit semantics, never silent guard deletion. -/
def WellDefined {K Γ} (ρ : Env K Γ) : Formula Γ → Prop
  | .truth | .falsity => True
  | .eq a b | .le a b => Safe ρ a ∧ Safe ρ b
  | .and a b | .or a b | .implies a b => WellDefined ρ a ∧ WellDefined ρ b
  | .all b body | .ex b body => ∀ value : Value K b.type, WellDefined (pushEnv b value ρ) body

def Meaning {K Γ} (ρ : Env K Γ) (p : Formula Γ) : Prop := WellDefined ρ p ∧ truth ρ p

def substituteFormula {Γ Δ} (σ : Substitution Γ Δ) : Formula Γ → Formula Δ
  | .truth => .truth
  | .falsity => .falsity
  | .eq a b => .eq (substitute σ a) (substitute σ b)
  | .le a b => .le (substitute σ a) (substitute σ b)
  | .and a b => .and (substituteFormula σ a) (substituteFormula σ b)
  | .or a b => .or (substituteFormula σ a) (substituteFormula σ b)
  | .implies a b => .implies (substituteFormula σ a) (substituteFormula σ b)
  | .all b body => .all b (substituteFormula (liftSubstitution b σ) body)
  | .ex b body => .ex b (substituteFormula (liftSubstitution b σ) body)

theorem truth_substitute {K Γ Δ} (σ : Substitution Γ Δ) (ρ : Env K Δ) (p : Formula Γ) :
    truth ρ (substituteFormula σ p) ↔ truth (pullEnv σ ρ) p := by
  induction p generalizing Δ with
  | truth | falsity => rfl
  | eq | le => simp only [substituteFormula,truth,denote_substitute]
  | and | or | implies => simp only [substituteFormula,truth, *]
  | all b body ih =>
    simp only [substituteFormula,truth]
    exact forall_congr' (fun value => (ih _ _).trans (by rw [pullEnv_lift]))
  | ex b body ih =>
    simp only [substituteFormula,truth]
    exact exists_congr (fun value => (ih _ _).trans (by rw [pullEnv_lift]))

theorem defined_substitute {K Γ Δ} (σ : Substitution Γ Δ) (ρ : Env K Δ)
    (safe : ∀ {τ} (v : Var Γ τ), Safe ρ (σ v)) (p : Formula Γ) :
    WellDefined ρ (substituteFormula σ p) ↔ WellDefined (pullEnv σ ρ) p := by
  induction p generalizing Δ with
  | truth | falsity => rfl
  | eq | le => simp only [substituteFormula,WellDefined,safe_substitute σ ρ safe]
  | and a b ia ib | or a b ia ib | implies a b ia ib =>
    simp only [substituteFormula,WellDefined,ia σ ρ safe,ib σ ρ safe]
  | all b body ih =>
    simp only [substituteFormula,WellDefined]
    exact forall_congr' (fun value => (ih _ _ (lift_safe b value σ ρ safe)).trans (by rw [pullEnv_lift]))
  | ex b body ih =>
    simp only [substituteFormula,WellDefined]
    exact forall_congr' (fun value => (ih _ _ (lift_safe b value σ ρ safe)).trans (by rw [pullEnv_lift]))

theorem meaning_substitute {K Γ Δ} (σ : Substitution Γ Δ) (ρ : Env K Δ)
    (safe : ∀ {τ} (v : Var Γ τ), Safe ρ (σ v)) (p : Formula Γ) :
    Meaning ρ (substituteFormula σ p) ↔ Meaning (pullEnv σ ρ) p := by
  simp only [Meaning,defined_substitute σ ρ safe,truth_substitute]

/- Mathematical authority only. These definitions do not certify empirical
   warrant, physical truth, sampling origin, or nonvacuity of the assumptions. -/
def Entails (K : ScalarModel) {Γ} (assumptions : List (Formula Γ)) (conclusion : Formula Γ) : Prop :=
  ∀ ρ : Env K Γ, (∀ p ∈ assumptions, Meaning ρ p) → Meaning ρ conclusion

theorem entails_assume {K Γ} (A : List (Formula Γ)) (p : Formula Γ) (h : p ∈ A) :
    Entails K A p := fun ρ premises => premises p h

theorem entails_cut {K Γ} (A B : List (Formula Γ)) (p c : Formula Γ)
    (source : Entails K (p::A) c) (replacement : Entails K B p) : Entails K (A++B) c := by
  intro ρ h
  apply source ρ
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact replacement ρ (fun q hq => h q (List.mem_append_right A hq))
  · exact h q (List.mem_append_left B hq)

theorem implication_elimination {K Γ} (ρ : Env K Γ) (p q : Formula Γ)
    (imp : Meaning ρ (.implies p q)) (premise : Meaning ρ p) : Meaning ρ q :=
  ⟨imp.1.2,imp.2 premise.2⟩

theorem entails_and {K Γ} (A B : List (Formula Γ)) (p q : Formula Γ)
    (hp : Entails K A p) (hq : Entails K B q) : Entails K (A++B) (.and p q) := by
  intro ρ h
  have p' := hp ρ (fun r hr => h r (List.mem_append_left B hr))
  have q' := hq ρ (fun r hr => h r (List.mem_append_right A hr))
  exact ⟨⟨p'.1,q'.1⟩,⟨p'.2,q'.2⟩⟩

/- Qualification must additionally exhibit a jointly compatible world. A
   conditional derivation itself deliberately makes no such claim. -/
def Compatible (K : ScalarModel) {Γ} (A : List (Formula Γ)) : Prop :=
  ∃ ρ : Env K Γ, ∀ p ∈ A, Meaning ρ p

#print axioms truth_substitute
#print axioms defined_substitute
#print axioms meaning_substitute
#print axioms entails_assume
#print axioms entails_cut
#print axioms implication_elimination
#print axioms entails_and
end SciCert.Scientific
