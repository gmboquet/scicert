import ObjectPackets

namespace SciCert.Scientific.Guards

def emptyEnv (K : ScalarModel) : Env K [] := fun v => nomatch v

structure ClosedForm {Γ τ} (source : Term Γ τ) where
  term : Term [] τ
  meaning : ∀ K (ρ : Env K Γ), denote ρ source = denote (emptyEnv K) term
  safety : ∀ K (ρ : Env K Γ), Safe ρ source ↔ Safe (emptyEnv K) term

/- Owned closure conversion of the finite expression algebra. No producer code,
   environment value, variable, closure or source dependency is evaluated here. -/
def close {Γ τ} : (source : Term Γ τ) → Option (ClosedForm source)
  | .var _ => none
  | .literal q u => some ⟨.literal q u,by intros; rfl,by intros; rfl⟩
  | .boolean b => some ⟨.boolean b,by intros; rfl,by intros; rfl⟩
  | .natural n => some ⟨.natural n,by intros; rfl,by intros; rfl⟩
  | .add a b => do
    let a' ← close a
    let b' ← close b
    some ⟨.add a'.term b'.term,by intro K ρ; simp only [denote,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,a'.safety K ρ,b'.safety K ρ]⟩
  | .sub a b => do
    let a' ← close a
    let b' ← close b
    some ⟨.sub a'.term b'.term,by intro K ρ; simp only [denote,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,a'.safety K ρ,b'.safety K ρ]⟩
  | .mul a b w units => do
    let a' ← close a
    let b' ← close b
    some ⟨.mul a'.term b'.term w units,by intro K ρ; simp only [denote,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,a'.safety K ρ,b'.safety K ρ]⟩
  | .div a b w units => do
    let a' ← close a
    let b' ← close b
    some ⟨.div a'.term b'.term w units,by intro K ρ; simp only [denote,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,a'.safety K ρ,b'.safety K ρ,b'.meaning K ρ]⟩
  | .le a b => do
    let a' ← close a
    let b' ← close b
    some ⟨.le a'.term b'.term,by intro K ρ; simp only [denote,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,a'.safety K ρ,b'.safety K ρ]⟩
  | .ite c a b => do
    let c' ← close c
    let a' ← close a
    let b' ← close b
    some ⟨.ite c'.term a'.term b'.term,
      by intro K ρ; simp only [denote,c'.meaning K ρ,a'.meaning K ρ,b'.meaning K ρ],
      by intro K ρ; simp only [Safe,c'.safety K ρ,a'.safety K ρ,b'.safety K ρ]⟩

theorem emptyEnv_unique (K : ScalarModel) (ρ : Env K []) : (ρ : Env K []) = (emptyEnv K : Env K []) := by
  funext τ v
  cases v

def GuardCertificate {Γ τ} (t : Term Γ τ) : Prop := ∀ ρ : Env realModel Γ, Safe ρ t

/- Conservative executable refinement evidence. Only closed, safely evaluable,
   nonzero rational denominators are discharged. Unknown guards return none. -/
def discharge {Γ τ} : (t : Term Γ τ) → Option (PLift (GuardCertificate t))
  | .var _ | .literal _ _ | .boolean _ | .natural _ => some ⟨fun _ => True.intro⟩
  | .add a b | .sub a b | .mul a b _ _ | .le a b => do
    let aSafe ← discharge a
    let bSafe ← discharge b
    some ⟨fun ρ => ⟨aSafe.down ρ,bSafe.down ρ⟩⟩
  | .div a b _ _ => do
    let aSafe ← discharge a
    let bSafe ← discharge b
    let closed ← close b
    match h : evaluate (emptyEnv rationalModel) closed.term with
    | none => none
    | some value =>
      if hn : @Ne Rat value 0 then
        some ⟨by
          intro ρ
          refine ⟨aSafe.down ρ,bSafe.down ρ,?_⟩
          have realEvaluation := rational_real_evaluation (emptyEnv rationalModel) closed.term value h
          have realMeaning := (evaluate_exact _ _ _).mp realEvaluation |>.2
          rw [emptyEnv_unique realModel (mapEnv ratReal (emptyEnv rationalModel))] at realMeaning
          rw [closed.meaning realModel ρ,realMeaning]
          exact (mapped_nonzero ratReal value).mpr hn⟩
      else none
  | .ite c a b => do
    let cSafe ← discharge c
    let aSafe ← discharge a
    let bSafe ← discharge b
    some ⟨fun ρ => ⟨cSafe.down ρ,aSafe.down ρ,bSafe.down ρ⟩⟩

theorem discharge_sound {Γ τ} {t : Term Γ τ} {proof : PLift (GuardCertificate t)}
    (_ : discharge t = some proof) : ∀ ρ : Env realModel Γ, Safe ρ t := proof.down

#print axioms close
#print axioms emptyEnv_unique
#print axioms discharge
#print axioms discharge_sound
end SciCert.Scientific.Guards
