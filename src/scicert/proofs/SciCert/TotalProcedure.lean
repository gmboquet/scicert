import SciCert.ModelMean

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace SciCert.Procedure

def bitLower (a candidate error : ℝ) (bit : Bool) : ℝ :=
  cond bit (max a (candidate-error)) 0

def bitUpper (b candidate error : ℝ) (bit : Bool) : ℝ :=
  cond bit (min b (candidate+error)) 0

/-- A clipped interval uses a separately proved model range and coordinate error.
    A declared range alone never justifies clipping. -/
lemma bit_enclosure (q a b candidate error : ℝ) (haq : a ≤ q) (hqb : q ≤ b)
    (distance : |q-candidate| ≤ error) :
    ∀ bit, bitLower a candidate error bit ≤ SciCert.Bernoulli.output q bit ∧
      SciCert.Bernoulli.output q bit ≤ bitUpper b candidate error bit := by
  intro bit
  cases bit
  · simp [bitLower,bitUpper,SciCert.Bernoulli.output]
  · have bounds := abs_le.mp distance
    simp only [bitLower,bitUpper,SciCert.Bernoulli.output,cond_true,max_le_iff,le_min_iff]
    exact ⟨⟨haq,by linarith [bounds.1]⟩,⟨hqb,by linarith [bounds.2]⟩⟩

/-- A total proof-carrying numerical execution. Its decisions may depend on all
    observed inputs. No draw can be omitted, and failures use the proved range. -/
structure Trace (n : ℕ) (q numerical : ℝ) where
  candidate : Fin n → (Fin n → Bool) → ℝ
  error : Fin n → (Fin n → Bool) → ℝ
  fallback : Fin n → (Fin n → Bool) → Bool
  valid : ∀ i ω, fallback i ω = false →
    0 ≤ error i ω ∧ error i ω ≤ numerical ∧
    |SciCert.Bernoulli.sample n q i ω - candidate i ω| ≤ error i ω

def lower {n : ℕ} {q numerical : ℝ} (trace : Trace n q numerical) (a : ℝ)
    (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  if trace.fallback i ω then a else max a (trace.candidate i ω - trace.error i ω)

def upper {n : ℕ} {q numerical : ℝ} (trace : Trace n q numerical) (b : ℝ)
    (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  if trace.fallback i ω then b else min b (trace.candidate i ω + trace.error i ω)

lemma trace_enclosure {n : ℕ} {q numerical : ℝ} (trace : Trace n q numerical)
    (a b : ℝ) (ha0 : a ≤ 0) (h0b : 0 ≤ b) (haq : a ≤ q) (hqb : q ≤ b) :
    ∀ i ω, lower trace a i ω ≤ SciCert.Bernoulli.sample n q i ω ∧
      SciCert.Bernoulli.sample n q i ω ≤ upper trace b i ω := by
  intro i ω
  have range := SciCert.Bernoulli.sample_bounded n q a b ha0 h0b haq hqb i ω
  cases h : trace.fallback i ω
  · have valid := trace.valid i ω h
    have bounds := abs_le.mp valid.2.2
    simp only [lower,upper,h,Bool.false_eq_true,ite_false,max_le_iff,le_min_iff]
    exact ⟨⟨range.1,by linarith [bounds.1]⟩,⟨range.2,by linarith [bounds.2]⟩⟩
  · simpa [lower,upper,h] using range

noncomputable def intervalLower {n : ℕ} {q numerical : ℝ} (trace : Trace n q numerical)
    (a radius : ℝ) (ω : Fin n → Bool) : ℝ :=
  (∑ i, lower trace a i ω)/(n:ℝ)-radius

noncomputable def intervalUpper {n : ℕ} {q numerical : ℝ} (trace : Trace n q numerical)
    (b radius : ℝ) (ω : Fin n → Bool) : ℝ :=
  (∑ i, upper trace b i ω)/(n:ℝ)+radius

/-- A valid trace family is closed under arbitrary pointwise selection by data.
    This is the property needed to make one canonical event cover all numerical
    execution choices, rather than treating different choices as independent. -/
def diagonal {n : ℕ} {q numerical : ℝ}
    (select : (Fin n → Bool) → Trace n q numerical) : Trace n q numerical where
  candidate := fun i ω ↦ (select ω).candidate i ω
  error := fun i ω ↦ (select ω).error i ω
  fallback := fun i ω ↦ (select ω).fallback i ω
  valid := fun i ω h ↦ (select ω).valid i ω h

def fullFallback (n : ℕ) (q numerical : ℝ) : Trace n q numerical where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun _ _ ↦ true
  valid := by intro i ω impossible; cases impossible

/-- The quantifier exchange is justified by closure under pointwise selection,
    not by the generally false inference that separate event bounds bound their
    union. The finite sample space also has no measurability-of-selection gap. -/
theorem simultaneous_of_uniform {n : ℕ} {q numerical : ℝ}
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (a b radius mean δ : ℝ)
    (coverage : ∀ trace : Trace n q numerical, μ.real {ω | ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)} ≤ δ) :
    μ.real {ω | ∃ trace : Trace n q numerical, ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)} ≤ δ := by
  classical
  let select (ω : Fin n → Bool) : Trace n q numerical :=
    if h : ∃ trace : Trace n q numerical, ¬
        (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)
    then Classical.choose h else fullFallback n q numerical
  have inclusion : {ω | ∃ trace : Trace n q numerical, ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)} ⊆
      {ω | ¬ (intervalLower (diagonal select) a radius ω ≤ mean ∧
        mean ≤ intervalUpper (diagonal select) b radius ω)} := by
    intro ω h
    change ∃ trace : Trace n q numerical, ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω) at h
    have selected : ¬ (intervalLower (select ω) a radius ω ≤ mean ∧
        mean ≤ intervalUpper (select ω) b radius ω) := by
      simpa only [select,dif_pos h] using Classical.choose_spec h
    exact selected
  exact (measureReal_mono inclusion).trans (coverage (diagonal select))

/-- Uniform repeated-sampling coverage for every conforming retained execution,
    including failure patterns correlated with inputs. -/
theorem mean_coverage (n : ℕ) (hn : 0 < n) (q a b numerical radius δ : ℝ)
    (hab : a < b) (ha0 : a ≤ 0) (h0b : 0 ≤ b) (haq : a ≤ q) (hqb : q ≤ b)
    (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (witness : 2/δ ≤ Real.exp (2*n*radius^2/(b-a)^2)) :
    ∀ θ : SciCert.Bernoulli.Parameter, ∀ trace : Trace n q numerical,
      (SciCert.Bernoulli.law n θ).real {ω | ¬
        (intervalLower trace a radius ω ≤ θ.val*q ∧
         θ.val*q ≤ intervalUpper trace b radius ω)} ≤ δ := by
  intro θ trace
  exact SciCert.Bernoulli.enclosed_mean n hn θ q a b radius δ
    (lower trace a) (upper trace b) hab ha0 h0b haq hqb hradius hδ
    (trace_enclosure trace a b ha0 h0b haq hqb) witness

end SciCert.Procedure
