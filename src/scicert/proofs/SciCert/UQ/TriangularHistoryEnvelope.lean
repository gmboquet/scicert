import SciCert.UQ.Transport

/-! Likelihood and evidence bounds for conditionally independent triangular
instrument errors on one shared history. Each response may depend on every
coordinate, and the prior measure may couple those coordinates. -/

open MeasureTheory
open scoped BigOperators

namespace SciCert.UQ.TriangularHistoryEnvelope
noncomputable section

/-- The centered affine approximation to a quadratic has uniform error at
most half the squared half-width times the absolute quadratic coefficient. -/
theorem centered_quadratic_error {elapsed mid span curvature : ℝ}
    (within : |elapsed - mid| ≤ span) :
    |curvature * (elapsed ^ 2 - (2 * mid * elapsed - mid ^ 2 + span ^ 2 / 2))| ≤
      |curvature| * span ^ 2 / 2 := by
  obtain ⟨hl, hr⟩ := abs_le.mp within
  have hsq : (elapsed - mid) ^ 2 ≤ span ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ span + (elapsed - mid) by linarith)
    nlinarith only [hprod]
  have centered : |(elapsed - mid) ^ 2 - span ^ 2 / 2| ≤ span ^ 2 / 2 := by
    rw [abs_le]
    exact ⟨by linarith [sq_nonneg (elapsed - mid)], by linarith⟩
  rw [show elapsed ^ 2 - (2 * mid * elapsed - mid ^ 2 + span ^ 2 / 2) =
    (elapsed - mid) ^ 2 - span ^ 2 / 2 by ring, abs_mul]
  calc
    _ ≤ |curvature| * (span ^ 2 / 2) := mul_le_mul_of_nonneg_left centered (abs_nonneg _)
    _ = _ := by ring

/-- The symmetric triangular density as a function of absolute residual. -/
def kernel (width distance : ℝ) : ℝ := max 0 (width - distance) / width ^ 2

theorem kernel_nonneg (width distance : ℝ) : 0 ≤ kernel width distance :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

private theorem kernel_antitone (width : ℝ) {a b : ℝ} (h : a ≤ b) :
    kernel width b ≤ kernel width a :=
  div_le_div_of_nonneg_right (max_le_max le_rfl (sub_le_sub_left h width)) (sq_nonneg _)

theorem density_enclosed {observed actual nominal radius width : ℝ} (_positive : 0 < width)
    (bound : |actual - nominal| ≤ radius) :
    kernel width (|observed - nominal| + radius) ≤ kernel width |observed - actual| ∧
    kernel width |observed - actual| ≤ kernel width (max 0 (|observed - nominal| - radius)) := by
  have reverse : |nominal - actual| ≤ radius := (abs_sub_comm nominal actual).le.trans bound
  have far := abs_sub_le observed nominal actual
  have near := abs_sub_le observed actual nominal
  exact ⟨kernel_antitone _ (by linarith), kernel_antitone _ (max_le (abs_nonneg _) (by linarith))⟩

structure Instrument (Θ : Type*) where
  observed : ℝ
  width : ℝ
  nominal : Θ → ℝ
  actual : Θ → ℝ
  radius : Θ → ℝ

variable {Θ ι : Type*}

def Instrument.lower (c : Instrument Θ) (θ : Θ) : ℝ :=
  kernel c.width (|c.observed - c.nominal θ| + c.radius θ)

def Instrument.density (c : Instrument Θ) (θ : Θ) : ℝ :=
  kernel c.width |c.observed - c.actual θ|

def Instrument.upper (c : Instrument Θ) (θ : Θ) : ℝ :=
  kernel c.width (max 0 (|c.observed - c.nominal θ| - c.radius θ))

def joint [Fintype ι] (factor : Instrument Θ → Θ → ℝ) (roster : ι → Instrument Θ)
    (θ : Θ) : ℝ := ∏ i, factor (roster i) θ

theorem joint_enclosed [Fintype ι] (roster : ι → Instrument Θ) (θ : Θ)
    (width : ∀ i, 0 < (roster i).width)
    (bounds : ∀ i, |(roster i).actual θ - (roster i).nominal θ| ≤ (roster i).radius θ) :
    joint Instrument.lower roster θ ≤ joint Instrument.density roster θ ∧
      joint Instrument.density roster θ ≤ joint Instrument.upper roster θ := by
  have h (i : ι) : (roster i).lower θ ≤ (roster i).density θ ∧
      (roster i).density θ ≤ (roster i).upper θ :=
    density_enclosed (observed := (roster i).observed) (width i) (bounds i)
  unfold joint
  exact ⟨Finset.prod_le_prod (fun i _ => kernel_nonneg _ _) (fun i _ => (h i).1),
         Finset.prod_le_prod (fun i _ => kernel_nonneg _ _) (fun i _ => (h i).2)⟩

/-- Integrated lower and upper likelihoods bound evidence on a common prior. -/
theorem evidence_enclosed [MeasurableSpace Θ] [Fintype ι] (prior : Measure Θ)
    (roster : ι → Instrument Θ) (width : ∀ i, 0 < (roster i).width)
    (bounds : ∀ᵐ θ ∂prior, ∀ i, |(roster i).actual θ - (roster i).nominal θ| ≤ (roster i).radius θ)
    (hl : Integrable (joint Instrument.lower roster) prior)
    (hd : Integrable (joint Instrument.density roster) prior)
    (hu : Integrable (joint Instrument.upper roster) prior) :
    (∫ θ, joint Instrument.lower roster θ ∂prior) ≤ (∫ θ, joint Instrument.density roster θ ∂prior) ∧
      (∫ θ, joint Instrument.density roster θ ∂prior) ≤ (∫ θ, joint Instrument.upper roster θ ∂prior) := by
  constructor
  · apply integral_mono_ae hl hd
    filter_upwards [bounds] with θ hθ
    exact (joint_enclosed roster θ width hθ).1
  · apply integral_mono_ae hd hu
    filter_upwards [bounds] with θ hθ
    exact (joint_enclosed roster θ width hθ).2

theorem closed_event_enclosed {value nominal radius lo hi : ℝ} (bound : |value - nominal| ≤ radius) :
    (lo + radius ≤ nominal ∧ nominal ≤ hi - radius → lo ≤ value ∧ value ≤ hi) ∧
    (lo ≤ value ∧ value ≤ hi → lo - radius ≤ nominal ∧ nominal ≤ hi + radius) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp bound
  constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith

theorem strict_order_enclosed {first second a b r s : ℝ}
    (hfirst : |first - a| ≤ r) (hsecond : |second - b| ≤ s) :
    (r + s < b - a → first < second) ∧ (first < second → -(r + s) < b - a) := by
  obtain ⟨flo, fhi⟩ := abs_le.mp hfirst
  obtain ⟨slo, shi⟩ := abs_le.mp hsecond
  constructor <;> intro h <;> linarith

theorem tie_requires_overlapping_responses {first second a b r s : ℝ}
    (hfirst : |first - a| ≤ r) (hsecond : |second - b| ≤ s) (tie : first = second) :
    |b - a| ≤ r + s := by
  obtain ⟨flo, fhi⟩ := abs_le.mp hfirst
  obtain ⟨slo, shi⟩ := abs_le.mp hsecond
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem indicator_mono {s t : Set Θ} {f g : Θ → ℝ} (sub : s ⊆ t)
    (nonnegative : ∀ θ, 0 ≤ g θ) (bound : ∀ θ, f θ ≤ g θ) :
    s.indicator f ≤ t.indicator g := by
  classical
  intro θ
  by_cases hs : θ ∈ s
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (sub hs)]
    exact bound θ
  · rw [Set.indicator_of_notMem hs]
    by_cases ht : θ ∈ t
    · rw [Set.indicator_of_mem ht]
      exact nonnegative θ
    · simp only [Set.indicator_of_notMem ht, le_refl]

/-- Inner and outer event subsets can be combined with the corresponding
likelihood envelopes before integrating over the same reference measure. -/
theorem event_evidence_enclosed [MeasurableSpace Θ] (prior : Measure Θ)
    {inner actual outer : Set Θ} {low likelihood high : Θ → ℝ}
    (inner_sub : inner ⊆ actual) (outer_sub : actual ⊆ outer)
    (h0 : ∀ θ, 0 ≤ low θ) (hl : ∀ θ, low θ ≤ likelihood θ) (hu : ∀ θ, likelihood θ ≤ high θ)
    (il : Integrable (inner.indicator low) prior) (idens : Integrable (actual.indicator likelihood) prior)
    (iu : Integrable (outer.indicator high) prior) :
    (∫ θ, inner.indicator low θ ∂prior) ≤ (∫ θ, actual.indicator likelihood θ ∂prior) ∧
    (∫ θ, actual.indicator likelihood θ ∂prior) ≤ (∫ θ, outer.indicator high θ ∂prior) := by
  exact ⟨integral_mono il idens (indicator_mono inner_sub (fun θ => (h0 θ).trans (hl θ)) hl),
    integral_mono idens iu (indicator_mono outer_sub (fun θ => ((h0 θ).trans (hl θ)).trans (hu θ)) hu)⟩

/-- The lower and upper integrands for a signed first moment select the
density bound according to the sign of the corresponding response endpoint. -/
theorem signed_integrand_enclosed {l v u a w b : ℝ} (lv : l ≤ v) (vu : v ≤ u)
    (aw : a ≤ w) (wb : w ≤ b) (nonnegative : 0 ≤ w) :
    (if 0 ≤ l then l * a else l * b) ≤ v * w ∧
    v * w ≤ (if 0 ≤ u then u * b else u * a) := by
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right lv nonnegative)
    by_cases h : 0 ≤ l
    · simpa only [if_pos h] using mul_le_mul_of_nonneg_left aw h
    · simpa only [if_neg h] using mul_le_mul_of_nonpos_left wb (le_of_lt (lt_of_not_ge h))
  · refine le_trans (mul_le_mul_of_nonneg_right vu nonnegative) ?_
    by_cases h : 0 ≤ u
    · simpa only [if_pos h] using mul_le_mul_of_nonneg_left wb h
    · simpa only [if_neg h] using mul_le_mul_of_nonpos_left aw (le_of_lt (lt_of_not_ge h))

/-- Normalize enclosed event and complement masses whenever the exact and
enclosing denominators are positive. -/
theorem event_probability_enclosed {a b al au bl bu : ℝ}
    (hal : 0 ≤ al) (hbl : 0 ≤ bl) (hla : al ≤ a) (hau : a ≤ au) (hlb : bl ≤ b) (hbu : b ≤ bu)
    (z : 0 < a + b) (zl : 0 < al + bu) (zu : 0 < au + bl) :
    al / (al + bu) ≤ a / (a + b) ∧ a / (a + b) ≤ au / (au + bl) := by
  have lower : al * b ≤ a * bu := mul_le_mul hla hbu (hbl.trans hlb) (hal.trans hla)
  have upper : a * bl ≤ au * b := mul_le_mul hau hlb hbl ((hal.trans hla).trans hau)
  exact ⟨(div_le_div_iff₀ zl z).2 (by nlinarith only [lower]),
         (div_le_div_iff₀ z zu).2 (by nlinarith only [upper])⟩

#print axioms centered_quadratic_error
#print axioms density_enclosed
#print axioms joint_enclosed
#print axioms evidence_enclosed
#print axioms closed_event_enclosed
#print axioms strict_order_enclosed
#print axioms tie_requires_overlapping_responses
#print axioms event_evidence_enclosed
#print axioms signed_integrand_enclosed
#print axioms event_probability_enclosed

end
end SciCert.UQ.TriangularHistoryEnvelope
