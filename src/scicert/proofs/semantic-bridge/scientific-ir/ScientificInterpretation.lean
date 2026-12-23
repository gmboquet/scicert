import ScientificTermWire
import Mathlib.Data.Rat.Cast.Order

namespace SciCert.Scientific

structure ScalarMap (K L : ScalarModel) where
  map : K.Carrier → L.Carrier
  injective : Function.Injective map
  zero : map K.zero = L.zero
  rational : ∀ q, map (K.rational q) = L.rational q
  add : ∀ a b, map (K.add a b) = L.add (map a) (map b)
  sub : ∀ a b, map (K.sub a b) = L.sub (map a) (map b)
  mul : ∀ a b, map (K.mul a b) = L.mul (map a) (map b)
  div : ∀ a b, map (K.div a b) = L.div (map a) (map b)
  le : ∀ a b, K.le a b = L.le (map a) (map b)

def mapValue {K L} (f : ScalarMap K L) : (τ : Ty) → Value K τ → Value L τ
  | .bool, b => b
  | .nat, n => n
  | .index _, i => i
  | .quantity _, q => f.map q
  | .interval _, i => ⟨f.map i.lower,f.map i.upper,by rw [← f.le]; exact i.ordered⟩
  | .vector _ _ _ _, v => fun i => f.map (v i)

def mapEnv {K L Γ} (f : ScalarMap K L) (ρ : Env K Γ) : Env L Γ :=
  fun {τ} v => mapValue f τ (ρ v)

theorem denote_map {K L Γ τ} (f : ScalarMap K L) (ρ : Env K Γ) (t : Term Γ τ) :
    mapValue f τ (denote ρ t) = denote (mapEnv f ρ) t := by
  induction t with
  | var => rfl
  | literal q u => exact f.rational q
  | boolean | natural => rfl
  | add a b ia ib => simpa only [mapValue,denote] using (f.add _ _).trans (congrArg₂ L.add ia ib)
  | sub a b ia ib => simpa only [mapValue,denote] using (f.sub _ _).trans (congrArg₂ L.sub ia ib)
  | mul a b w units ia ib => simpa only [mapValue,denote] using (f.mul _ _).trans (congrArg₂ L.mul ia ib)
  | div a b w units ia ib => simpa only [mapValue,denote] using (f.div _ _).trans (congrArg₂ L.div ia ib)
  | le a b ia ib => simpa only [mapValue,denote] using (f.le _ _).trans (congrArg₂ L.le ia ib)
  | ite c a b ic ia ib =>
    simp only [denote]
    change denote ρ c = denote (mapEnv f ρ) c at ic
    rw [← ic]
    cases denote ρ c <;> assumption

theorem mapped_nonzero {K L} (f : ScalarMap K L) (q : K.Carrier) :
    f.map q ≠ L.zero ↔ q ≠ K.zero := by rw [← f.zero]; exact not_congr f.injective.eq_iff

theorem safe_map {K L Γ τ} (f : ScalarMap K L) (ρ : Env K Γ) (t : Term Γ τ) :
    Safe (mapEnv f ρ) t ↔ Safe ρ t := by
  induction t with
  | var | literal | boolean | natural => rfl
  | add | sub | mul | le | ite => simp only [Safe, *]
  | div a b w units ia ib =>
    simp only [Safe,ia,ib,← denote_map f ρ b]
    exact and_congr_right (fun _ => and_congr_right (fun _ => mapped_nonzero f _))

/- This is an exact embedding theorem, not a floating point error theorem.
   Machine solvers still need explicit roundoff and residual certificates. -/
noncomputable def ratReal : ScalarMap rationalModel realModel where
  map := fun q => (q : ℝ)
  injective := Rat.cast_injective
  zero := Rat.cast_zero
  rational := fun _ => rfl
  add := Rat.cast_add
  sub := Rat.cast_sub
  mul := Rat.cast_mul
  div := Rat.cast_div
  le := by
    intro a b
    change decide (a ≤ b) = decide ((a : ℝ) ≤ (b : ℝ))
    simp only [Rat.cast_le]

theorem rational_real_evaluation {Γ τ} (ρ : Env rationalModel Γ) (t : Term Γ τ)
    (v : Value rationalModel τ) (h : evaluate ρ t = some v) :
    evaluate (mapEnv ratReal ρ) t = some (mapValue ratReal τ v) := by
  obtain ⟨safe,same⟩ := (evaluate_exact ρ t v).mp h
  apply (evaluate_exact _ _ _).mpr
  exact ⟨(safe_map ratReal ρ t).mpr safe,by rw [← denote_map, same]⟩

#print axioms denote_map
#print axioms mapped_nonzero
#print axioms safe_map
#print axioms ratReal
#print axioms rational_real_evaluation
end SciCert.Scientific
