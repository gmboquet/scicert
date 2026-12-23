import ClaimTerms

namespace SciCert.Scientific.Claims
open SciCert.Wire SciCert.Scientific.Objects SciCert.Scientific.Predicates

/- Reflection is an owned evaluator of the finite term algebra. A reflected
   scalar carries its meaning for EVERY environment; evaluating one arbitrary
   latent parameter would not be a sound way to reflect an open expression. -/
structure ReflectedQuantity {Γ unit} (term : CheckedTerm Γ (.quantity unit)) where
  value : Rat
  meaning : ∀ ρ : Env realModel Γ,quantityDenote ρ term = (value : ℝ)

def reflectQuantity {Γ unit} (term : CheckedTerm Γ (.quantity unit)) : Option (ReflectedQuantity term) := do
  let closed ← Guards.close term.term
  match evaluated : evaluate (Guards.emptyEnv rationalModel) closed.term with
  | none => none
  | some value =>
    some ⟨value,by
      intro ρ
      have realEvaluation := rational_real_evaluation (Guards.emptyEnv rationalModel) closed.term value evaluated
      have realMeaning := (evaluate_exact _ _ _).mp realEvaluation |>.2
      rw [Guards.emptyEnv_unique realModel (mapEnv ratReal (Guards.emptyEnv rationalModel))] at realMeaning
      exact (closed.meaning realModel ρ).trans realMeaning⟩

theorem reflectedQuantity_unique {Γ unit} {term : CheckedTerm Γ (.quantity unit)}
    (first second : ReflectedQuantity term) (ρ : Env realModel Γ) : first.value = second.value := by
  have same := (first.meaning ρ).symm.trans (second.meaning ρ)
  exact_mod_cast same

#print axioms reflectQuantity
#print axioms reflectedQuantity_unique
end SciCert.Scientific.Claims
