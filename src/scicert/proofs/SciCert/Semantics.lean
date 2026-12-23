import SciCert.EventBounds
import SciCert.TotalProcedure

open scoped BigOperators
open MeasureTheory

/-! Shared mathematical meanings for serialized scientific propositions.
    Nominal indices, units and information effects are checked by the host type
    checker. This module never introduces an axiom for a scientific assumption. -/
namespace SciCert.Semantics

abbrev Interval := {p : ℝ × ℝ // p.1 ≤ p.2}

def encode {n : ℕ} (ω : Fin n → Bool) : Fin n → ℝ :=
  fun i ↦ if ω i then 1 else 0

noncomputable def decode {n : ℕ} (data : Fin n → ℝ) : Fin n → Bool :=
  fun i ↦ decide (data i = 1)

def binary {n : ℕ} (data : Fin n → ℝ) : Prop :=
  ∀ i, data i = 0 ∨ data i = 1

lemma binary_encode {n : ℕ} (ω : Fin n → Bool) : binary (encode ω) := by
  intro i
  cases h : ω i <;> simp [encode,h]

lemma decode_encode {n : ℕ} (ω : Fin n → Bool) : decode (encode ω) = ω := by
  funext i
  cases h : ω i <;> simp [decode,encode,h]

noncomputable def membership (n : ℕ) (q a b numerical radius θ : ℝ)
    (data : Fin n → ℝ) : Prop :=
  binary data ∧ ∀ trace : SciCert.Procedure.Trace n q numerical,
    SciCert.Procedure.intervalLower trace a radius (decode data) ≤ θ*q ∧
    θ*q ≤ SciCert.Procedure.intervalUpper trace b radius (decode data)

lemma membership_encode (n : ℕ) (q a b numerical radius θ : ℝ)
    (ω : Fin n → Bool) :
    membership n q a b numerical radius θ (encode ω) ↔
      ∀ trace : SciCert.Procedure.Trace n q numerical,
        SciCert.Procedure.intervalLower trace a radius ω ≤ θ*q ∧
        θ*q ≤ SciCert.Procedure.intervalUpper trace b radius ω := by
  simp only [membership,binary_encode,decode_encode,true_and]

noncomputable def meanCoverage (n : ℕ) (q a b numerical radius δ : ℝ) : Prop :=
  ∀ θ : SciCert.Bernoulli.Parameter, ∀ trace : SciCert.Procedure.Trace n q numerical,
    (SciCert.Bernoulli.law n θ).real {ω | ¬
      (SciCert.Procedure.intervalLower trace a radius ω ≤ θ.val*q ∧
       θ.val*q ≤ SciCert.Procedure.intervalUpper trace b radius ω)} ≤ δ

noncomputable def discrepancy (q : ℝ) (target : SciCert.Bernoulli.Parameter → ℝ)
    (d : ℝ) : Prop := ∀ θ, |target θ - θ.val*q| ≤ d

/-- A linear target is jointly admissible for one band whenever its slope
satisfies the band at parameter one. Repeating this theorem for each selected
assumption constructs a shared world for the restricted uniform-band class. -/
theorem linearTarget_discrepancy (q c d : ℝ) (at_one : |c - q| ≤ d) :
    discrepancy q (fun θ => θ.val * c) d := by
  intro θ
  have nonnegative : 0 ≤ θ.val := θ.property.1
  have at_most_one : θ.val ≤ 1 := θ.property.2
  have d_nonnegative : 0 ≤ d := (abs_nonneg (c - q)).trans at_one
  calc
    |θ.val * c - θ.val * q| = θ.val * |c - q| := by
      rw [show θ.val * c - θ.val * q = θ.val * (c - q) by ring, abs_mul,
        abs_of_nonneg nonnegative]
    _ ≤ θ.val * d := mul_le_mul_of_nonneg_left at_one nonnegative
    _ ≤ 1 * d := mul_le_mul_of_nonneg_right at_most_one d_nonnegative
    _ = d := one_mul d

#print axioms linearTarget_discrepancy

noncomputable def physicalCoverage (n : ℕ) (q a b numerical radius : ℝ)
    (target : SciCert.Bernoulli.Parameter → ℝ) (d δ : ℝ) : Prop :=
  ∀ θ : SciCert.Bernoulli.Parameter, ∀ trace : SciCert.Procedure.Trace n q numerical,
    (SciCert.Bernoulli.law n θ).real {ω | ¬
      (SciCert.Procedure.intervalLower trace a radius ω-d ≤ target θ ∧
       target θ ≤ SciCert.Procedure.intervalUpper trace b radius ω+d)} ≤ δ

noncomputable def falseAcceptance (n : ℕ) (q a b numerical radius : ℝ)
    (target : SciCert.Bernoulli.Parameter → ℝ) (d threshold δ : ℝ) : Prop :=
  ∀ θ : SciCert.Bernoulli.Parameter, ∀ trace : SciCert.Procedure.Trace n q numerical,
    (SciCert.Bernoulli.law n θ).real {ω |
      SciCert.Procedure.intervalUpper trace b radius ω+d ≤ threshold ∧ threshold < target θ} ≤ δ

-- These are ordinary proof applications; assumptions remain theorem arguments.
theorem assume (P : Prop) (hypothesis : P) : P := hypothesis

theorem cut (A C : Prop) (source : A → C) (replacement : A) : C := source replacement

end SciCert.Semantics
