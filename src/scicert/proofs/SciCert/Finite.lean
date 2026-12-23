import Std

/-!
ScienceLean's first evidence calculus. Its rules have a semantic soundness proof.
The current statistical semantics is finite, equally weighted sample spaces
(multiplicity permits rational weights). It is not an assertion of empirical truth.
-/

namespace SciCert

universe u v

/-- A sampling model, with one common denominator across its parameter worlds. -/
structure Experiment (World : Type u) (Observation : Type v) where
  outcomes : World → List Observation
  denominator : Nat
  nonempty : 0 < denominator
  normalized : ∀ w, (outcomes w).length = denominator

/-- Count observations on which a procedure's asserted statement is false. -/
def badCount {Observation : Type v} (xs : List Observation)
    (claim : Observation → Bool) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => (if claim x then 0 else 1) + badCount rest claim

theorem badCount_zero {Observation : Type v} (xs : List Observation)
    (p : Observation → Bool) (h : ∀ x, p x = true) : badCount xs p = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [badCount, h x, ih]

theorem badCount_mono {Observation : Type v} (xs : List Observation)
    (p q : Observation → Bool) (h : ∀ x, p x = true → q x = true) :
    badCount xs q ≤ badCount xs p := by
  induction xs with
  | nil => simp [badCount]
  | cons x xs ih =>
    have head : (if q x then 0 else 1) ≤ (if p x then 0 else 1) := by
      cases hp : p x <;> cases hq : q x <;> simp_all
    simp only [badCount]
    exact Nat.add_le_add head ih

theorem badCount_conj {Observation : Type v} (xs : List Observation)
    (p q : Observation → Bool) :
    badCount xs (fun x => p x && q x) ≤ badCount xs p + badCount xs q := by
  induction xs with
  | nil => simp [badCount]
  | cons x xs ih =>
    have head : (if p x && q x then 0 else 1) ≤
        (if p x then 0 else 1) + (if q x then 0 else 1) := by
      cases hp : p x <;> cases hq : q x <;> decide
    simp only [badCount]
    omega

/-- Uniform frequentist error control over all worlds satisfying assumptions.
    The error bound is `budget / E.denominator`; it is not a posterior probability. -/
def Valid {World : Type u} {Observation : Type v}
    (E : Experiment World Observation) (assumptions : World → Prop)
    (claim : World → Observation → Bool) (budget : Nat) : Prop :=
  ∀ w, assumptions w → badCount (E.outcomes w) (claim w) ≤ budget

/-- Proof objects for a small, typed scientific inference language. -/
inductive Derivation {World : Type u} {Observation : Type v}
    (E : Experiment World Observation) :
    (World → Prop) → (World → Observation → Bool) → Nat → Type (max u v)
  | deductive {A C} (proof : ∀ w, A w → ∀ x, C w x = true) :
      Derivation E A C 0
  | statistical {A C budget} (proof : Valid E A C budget) :
      Derivation E A C budget
  | conjunction {A P Q a b} (left : Derivation E A P a) (right : Derivation E A Q b) :
      Derivation E A (fun w x => P w x && Q w x) (a + b)
  | consequence {A P Q budget} (premise : Derivation E A P budget)
      (implies : ∀ w, A w → ∀ x, P w x = true → Q w x = true) :
      Derivation E A Q budget
  | restrict {A B C budget} (premise : Derivation E A C budget)
      (implies : ∀ w, B w → A w) : Derivation E B C budget
  | loosen {A C a b} (premise : Derivation E A C a) (bound : a ≤ b) :
      Derivation E A C b

/-- Every admitted derivation preserves the declared statistical semantics. -/
theorem Derivation.sound {World : Type u} {Observation : Type v}
    {E : Experiment World Observation} {A C budget}
    (derivation : Derivation E A C budget) : Valid E A C budget := by
  induction derivation with
  | deductive proof =>
    intro w hw
    rw [badCount_zero _ _ (proof w hw)]
    exact Nat.le_refl 0
  | statistical proof => exact proof
  | conjunction left right hl hr =>
    intro w hw
    exact Nat.le_trans (badCount_conj _ _ _) (Nat.add_le_add (hl w hw) (hr w hw))
  | consequence premise implies ih =>
    intro w hw
    exact Nat.le_trans (badCount_mono _ _ _ (implies w hw)) (ih w hw)
  | restrict premise implies ih =>
    intro w hw
    exact ih w (implies w hw)
  | loosen premise bound ih =>
    intro w hw
    exact Nat.le_trans (ih w hw) bound

/-- Bind a checked procedure to an observation. This type deliberately contains
    no proof that the realized claim is true in the unknown actual world. -/
structure Evidence {World : Type u} {Observation : Type v}
    (E : Experiment World Observation) (A : World → Prop)
    (C : World → Observation → Bool) (budget : Nat) (observed : Observation) where
  derivation : Derivation E A C budget

def Evidence.conjunction {World : Type u} {Observation : Type v}
    {E : Experiment World Observation} {A P Q a b observed}
    (left : Evidence E A P a observed) (right : Evidence E A Q b observed) :
    Evidence E A (fun w x => P w x && Q w x) (a + b) observed :=
  ⟨.conjunction left.derivation right.derivation⟩

/-- A positive-risk guarantee does not entail that every observed conclusion is true. -/
def certain {World : Type u} {Observation : Type v}
    (A : World → Prop) (C : World → Observation → Bool) : Prop :=
  ∀ w, A w → ∀ x, C w x = true

end SciCert
