import SciCert.TotalProcedure
import Mathlib.Data.Rat.BigOperators

open scoped BigOperators

namespace SciCert.RecordedRun

/-- Exact data retained for a mathematical report. Process chronology and origin
    are separate attestations, not fields that confer mathematical authority. -/
structure Entry where
  input : ℚ
  bit : Bool
  candidate : ℚ
  error : ℚ
  fallback : Bool
  lower : ℚ
  upper : ℚ

def Valid (q : ℝ) (a b numerical : ℚ) (entry : Entry) : Prop :=
  entry.input = cond entry.bit 1 0 ∧
  entry.lower = (if entry.fallback then a else max a (entry.candidate-entry.error)) ∧
  entry.upper = (if entry.fallback then b else min b (entry.candidate+entry.error)) ∧
  (entry.fallback = false → 0 ≤ (entry.error:ℝ) ∧ (entry.error:ℝ) ≤ (numerical:ℝ) ∧
    |SciCert.Bernoulli.output q entry.bit-(entry.candidate:ℝ)| ≤ (entry.error:ℝ))

structure Block where
  count : ℕ
  entry : Entry

abbrev Index {k : ℕ} (blocks : Fin k → Block) := (j : Fin k) × Fin (blocks j).count

def entryAt {k : ℕ} (blocks : Fin k → Block) (i : Index blocks) : Entry :=
  (blocks i.1).entry

/-- A bijection retains every multiplicity. Weighted reporting is independent of
    the chosen enumeration, rather than silently discarding failed observations. -/
noncomputable def ordering {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) : Index blocks ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using count)

noncomputable def atSlot {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (i : Fin n) : Entry :=
  entryAt blocks ((ordering blocks count).symm i)

noncomputable def observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (i : Fin n) : Bool :=
  (atSlot blocks count i).bit

/-- All unobserved data vectors get full-support fallback. The observed record
    carries actual checked per-draw bounds; no fixed-target membership is asserted. -/
noncomputable def trace {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) :
    SciCert.Procedure.Trace n q (numerical:ℝ) := by
  classical
  exact {
    candidate := fun i ω ↦ if ω=observed blocks count then ((atSlot blocks count i).candidate:ℝ) else 0
    error := fun i ω ↦ if ω=observed blocks count then ((atSlot blocks count i).error:ℝ) else 0
    fallback := fun i ω ↦ if ω=observed blocks count then (atSlot blocks count i).fallback else true
    valid := by
      intro i ω h
      split_ifs at h with same
      · subst ω
        have property := (valid ((ordering blocks count).symm i).1).2.2.2 h
        simpa only [ite_true,SciCert.Bernoulli.sample,observed] using property
  }

lemma lower_observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) (i : Fin n) :
    SciCert.Procedure.lower (trace blocks count q a b numerical valid) (a:ℝ) i
      (observed blocks count) = ((atSlot blocks count i).lower:ℝ) := by
  classical
  have bounds := (valid ((ordering blocks count).symm i).1).2.1
  change (atSlot blocks count i).lower = (if (atSlot blocks count i).fallback then a
    else max a ((atSlot blocks count i).candidate-(atSlot blocks count i).error)) at bounds
  simp only [SciCert.Procedure.lower,trace,ite_true]
  rw [bounds]
  cases h : (atSlot blocks count i).fallback <;>
    simp [Rat.cast_max,Rat.cast_sub]

lemma upper_observed {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) (i : Fin n) :
    SciCert.Procedure.upper (trace blocks count q a b numerical valid) (b:ℝ) i
      (observed blocks count) = ((atSlot blocks count i).upper:ℝ) := by
  classical
  have bounds := (valid ((ordering blocks count).symm i).1).2.2.1
  change (atSlot blocks count i).upper = (if (atSlot blocks count i).fallback then b
    else min b ((atSlot blocks count i).candidate+(atSlot blocks count i).error)) at bounds
  simp only [SciCert.Procedure.upper,trace,ite_true]
  rw [bounds]
  cases h : (atSlot blocks count i).fallback <;>
    simp [Rat.cast_min,Rat.cast_add]

lemma sum_reindex {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (f : Entry → ℝ) :
    (∑ i : Fin n, f (atSlot blocks count i)) =
      ∑ j : Fin k, ((blocks j).count:ℝ)*f (blocks j).entry := by
  have reindex := ((ordering blocks count).symm).sum_comp (fun x ↦ f (entryAt blocks x))
  change (∑ i, (fun x ↦ f (entryAt blocks x)) ((ordering blocks count).symm i)) = _
  rw [reindex,Fintype.sum_sigma]
  simp only [entryAt,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The realized interval is exactly the total procedure's interval on all retained
    entries, with block multiplicities checked and no posterior/certainty coercion. -/
theorem report_interval {k n : ℕ} (blocks : Fin k → Block)
    (count : (∑ j, (blocks j).count) = n) (q : ℝ) (a b numerical radius : ℚ)
    (valid : ∀ j, Valid q a b numerical (blocks j).entry) :
    SciCert.Procedure.intervalLower (trace blocks count q a b numerical valid) a radius
      (observed blocks count) =
        ((∑ j : Fin k, ((blocks j).count:ℚ)*(blocks j).entry.lower)/(n:ℚ)-radius:ℚ) ∧
    SciCert.Procedure.intervalUpper (trace blocks count q a b numerical valid) b radius
      (observed blocks count) =
        ((∑ j : Fin k, ((blocks j).count:ℚ)*(blocks j).entry.upper)/(n:ℚ)+radius:ℚ) := by
  constructor
  · unfold SciCert.Procedure.intervalLower
    simp_rw [lower_observed]
    rw [sum_reindex blocks count (fun e ↦ (e.lower:ℝ))]
    simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
  · unfold SciCert.Procedure.intervalUpper
    simp_rw [upper_observed]
    rw [sum_reindex blocks count (fun e ↦ (e.upper:ℝ))]
    simp only [Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]

end SciCert.RecordedRun
