import SciCert.UQ.ProxyCalibration
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Value of a prospective binary experiment under the binary Brier loss.
The conditional probabilities share a target and a fitted population. -/
namespace SciCert.UQ.CoupledPlannedBrier

open ProxyCalibration (Band inside)
open MeasureTheory

def valid (b : Band) : Prop := 0 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1

instance (b : Band) : Decidable (valid b) := by unfold valid; infer_instance

/-- Expected squared loss when the true probability is `truth`. -/
noncomputable def risk (truth forecast : ℝ) : ℝ :=
  truth * (1-forecast)^2 + (1-truth) * forecast^2

/-- The probability in the Brier risk comes from the actual target event.
Its Bernoulli indicator is scored on the original probability space. -/
theorem expected_loss {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (target : Set Ω) (meas : MeasurableSet target) (prediction : ℝ) :
    risk (μ.real target) prediction =
      ∫ x, (target.indicator (fun _ => (1 : ℝ)) x - prediction)^2 ∂μ := by
  classical
  have part (s : Set Ω) (hs : MeasurableSet s) (loss : ℝ) :
      (∫ x, s.indicator (fun _ => loss) x ∂μ) = μ.real s * loss := by
    simp only [integral_indicator hs,setIntegral_const,smul_eq_mul]
  let hit := (1-prediction)^2
  let miss := prediction^2
  calc
    risk (μ.real target) prediction = μ.real target * hit + μ.real targetᶜ * miss := by
      simp only [risk,hit,miss,measureReal_compl meas,measureReal_univ_eq_one]
    _ = (∫ x, target.indicator (fun _ => hit) x ∂μ) +
        ∫ x, targetᶜ.indicator (fun _ => miss) x ∂μ := by
      rw [part target meas hit,part targetᶜ meas.compl miss]
    _ = _ := by
      rw [← integral_add ((integrable_const hit).indicator meas) ((integrable_const miss).indicator meas.compl)]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases h : x ∈ target <;> simp [h,hit,miss]

noncomputable def optimalRisk (truth : ℝ) : ℝ := risk truth truth

noncomputable def gain (p a b : ℝ) : ℝ := p * (1-p) * (a-b)^2

theorem excess_risk (truth forecast : ℝ) :
    risk truth forecast - optimalRisk truth = (forecast-truth)^2 := by
  simp only [optimalRisk,risk]
  ring

theorem optimal (truth forecast : ℝ) : risk truth truth ≤ risk truth forecast := by
  have h := excess_risk truth forecast
  change optimalRisk truth ≤ _
  linarith [sq_nonneg (forecast-truth)]

/-- Before seeing the outcome, the target probability is `p*a+(1-p)*b`.
Afterwards the optimal forecasts are `a` and `b` for the respective outcomes. -/
theorem risk_reduction (p a b : ℝ) :
    optimalRisk (p*a+(1-p)*b) - (p*optimalRisk a+(1-p)*optimalRisk b) = gain p a b := by
  simp only [optimalRisk,risk,gain]
  ring

theorem gain_unit (p a b : ℝ) (hp : p ∈ Set.Icc 0 1)
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    0 ≤ gain p a b ∧ gain p a b ≤ 1/4 := by
  have pv : 0 ≤ p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have top : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have d : (a-b)^2 ≤ 1 := by
    have l : 0 ≤ 1-(a-b) := by linarith [ha.2,hb.1]
    have r : 0 ≤ 1+(a-b) := by linarith [ha.1,hb.2]
    nlinarith [mul_nonneg l r]
  exact ⟨mul_nonneg pv (sq_nonneg _),by
    change p*(1-p)*(a-b)^2 ≤ 1/4
    calc
      _ ≤ (1/4 : ℝ)*1 := mul_le_mul top d (sq_nonneg _) (by norm_num)
      _ = _ := mul_one _⟩

@[simp] theorem gain_zero (a b : ℝ) : gain 0 a b = 0 := by simp [gain]
@[simp] theorem gain_one (a b : ℝ) : gain 1 a b = 0 := by simp [gain]

private def varianceBand (p : Band) : Band :=
  let lo := p.1 * (1-p.1)
  let hi := p.2 * (1-p.2)
  (min lo hi, if p.1 ≤ 1/2 ∧ 1/2 ≤ p.2 then 1/4 else max lo hi)

/-- Range of the absolute difference between values drawn from two closed bands. -/
def distanceBand (a b : Band) : Band :=
  (max 0 (max (a.1-b.2) (b.1-a.2)),max (a.2-b.1) (b.2-a.1))

def gainBand (p a b : Band) : Band :=
  let v := varianceBand p
  let d := distanceBand a b
  (v.1*d.1^2,v.2*d.2^2)

private theorem variance_left {a b : ℝ} (ab : a ≤ b) (bmid : b ≤ 1/2) :
    a*(1-a) ≤ b*(1-b) := by
  have h : 0 ≤ 1-a-b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) h]

private theorem variance_right {a b : ℝ} (amid : 1/2 ≤ a) (ab : a ≤ b) :
    b*(1-b) ≤ a*(1-a) := by
  have h : 0 ≤ a+b-1 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ab) h]

private theorem variance_enclosed (s : Band) (p : ℝ) (hp : inside s p) :
    inside (varianceBand s) (p*(1-p)) := by
  refine ⟨?_,?_⟩
  · simp only [varianceBand,Rat.cast_min,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
    by_cases h : p ≤ 1/2
    · exact (min_le_left _ _).trans (variance_left hp.1 h)
    · exact (min_le_right _ _).trans (variance_right (le_of_not_ge h) hp.2)
  · by_cases h : s.1 ≤ 1/2 ∧ 1/2 ≤ s.2
    · simp only [varianceBand,if_pos h,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
      nlinarith [sq_nonneg (p-1/2)]
    · simp only [varianceBand,if_neg h,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
      by_cases left : s.1 ≤ 1/2
      · have right : s.2 ≤ 1/2 := le_of_not_ge (fun h' => h ⟨left,h'⟩)
        have rt : (s.2 : ℝ) ≤ 1/2 := by
          have cast : (s.2 : ℝ) ≤ ((1/2 : ℚ) : ℝ) := Rat.cast_le.mpr right
          simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast
        exact (variance_left hp.2 rt).trans (le_max_right _ _)
      · have lt : (1/2 : ℝ) ≤ s.1 := by
          have cast : ((1/2 : ℚ) : ℝ) ≤ (s.1 : ℝ) := Rat.cast_le.mpr (le_of_not_ge left)
          simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using cast
        exact (variance_right lt hp.1).trans (le_max_left _ _)

theorem distance_enclosed (s t : Band) (a b : ℝ) (ha : inside s a) (hb : inside t b) :
    inside (distanceBand s t) |a-b| := by
  simp only [inside,distanceBand,Rat.cast_max,Rat.cast_zero,Rat.cast_sub]
  refine ⟨max_le (abs_nonneg _) (max_le ?_ ?_),abs_le.mpr ⟨?_,?_⟩⟩
  · exact (sub_le_sub ha.1 hb.2).trans (le_abs_self _)
  · have h := sub_le_sub hb.1 ha.2
    linarith [neg_le_abs (a-b)]
  · have h := le_max_right ((s.2 : ℝ)-t.1) ((t.2 : ℝ)-s.1)
    linarith [ha.1,hb.2]
  · exact (sub_le_sub ha.2 hb.1).trans (le_max_left _ _)

/-- Bounds are computed over the three probability bands. No independence
between the numerical errors of the probabilities is required. -/
theorem gain_enclosed (ps as_ bs : Band) (p a b : ℝ)
    (vp : valid ps) (_va : valid as_) (_vb : valid bs)
    (hp : inside ps p) (ha : inside as_ a) (hb : inside bs b) :
    inside (gainBand ps as_ bs) (gain p a b) := by
  have v := variance_enclosed ps p hp
  have d := distance_enclosed as_ bs a b ha hb
  have vlow : 0 ≤ (varianceBand ps).1 := by
    exact le_min (mul_nonneg vp.1 (sub_nonneg.mpr (vp.2.1.trans vp.2.2)))
      (mul_nonneg (vp.1.trans vp.2.1) (sub_nonneg.mpr vp.2.2))
  have dl : 0 ≤ (distanceBand as_ bs).1 := le_max_left _ _
  have vl : 0 ≤ ((varianceBand ps).1 : ℝ) := by exact_mod_cast vlow
  have dl' : 0 ≤ ((distanceBand as_ bs).1 : ℝ) := by exact_mod_cast dl
  have sqlo : ((distanceBand as_ bs).1 : ℝ)^2 ≤ |a-b|^2 :=
    pow_le_pow_left₀ dl' d.1 2
  have sqhi : |a-b|^2 ≤ ((distanceBand as_ bs).2 : ℝ)^2 :=
    pow_le_pow_left₀ (abs_nonneg _) d.2 2
  rw [sq_abs] at sqlo sqhi
  simp only [inside,gainBand,gain,Rat.cast_mul,Rat.cast_pow]
  exact ⟨mul_le_mul v.1 sqlo (sq_nonneg _) (vl.trans v.1),
    mul_le_mul v.2 sqhi (sq_nonneg _) (vl.trans (v.1.trans v.2))⟩

/-- The published rational endpoints also respect the universal upper bound. -/
theorem gainBand_range (ps as_ bs : Band) (vp : valid ps) (va : valid as_) (vb : valid bs) :
    let r := gainBand ps as_ bs
    0 ≤ r.1 ∧ r.1 ≤ r.2 ∧ r.2 ≤ 1/4 := by
  have vlo : 0 ≤ (varianceBand ps).1 := le_min
    (mul_nonneg vp.1 (sub_nonneg.mpr (vp.2.1.trans vp.2.2)))
    (mul_nonneg (vp.1.trans vp.2.1) (sub_nonneg.mpr vp.2.2))
  have vhi : (varianceBand ps).2 ≤ 1/4 := by
    have top (x : ℚ) : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    by_cases h : ps.1 ≤ 1/2 ∧ 1/2 ≤ ps.2
    · simp only [varianceBand,if_pos h,le_refl]
    · simpa only [varianceBand,if_neg h] using max_le (top ps.1) (top ps.2)
  have dx : (distanceBand as_ bs).2 ≤ 1 := max_le
    (by linarith [va.2.2,vb.1]) (by linarith [vb.2.2,va.1])
  have dx0 : 0 ≤ (distanceBand as_ bs).2 := by
    change 0 ≤ max (as_.2-bs.1) (bs.2-as_.1)
    by_cases h : bs.1 ≤ as_.2
    · exact (sub_nonneg.mpr h).trans (le_max_left _ _)
    · exact (sub_nonneg.mpr (va.2.1.trans ((le_of_not_ge h).trans vb.2.1))).trans (le_max_right _ _)
  have d2 : (distanceBand as_ bs).2^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ dx0 dx 2
  have member (b : Band) (v : valid b) : inside b (b.1 : ℝ) :=
    ⟨le_rfl,by exact_mod_cast v.2.1⟩
  have attained := gain_enclosed ps as_ bs ps.1 as_.1 bs.1 vp va vb (member ps vp) (member as_ va) (member bs vb)
  refine ⟨mul_nonneg vlo (sq_nonneg _),by exact_mod_cast (attained.1.trans attained.2),?_⟩
  simpa using mul_le_mul vhi d2 (sq_nonneg _) (by norm_num : (0:ℚ) ≤ 1/4)

#print axioms expected_loss
#print axioms optimal
#print axioms risk_reduction
#print axioms gain_unit
#print axioms gain_enclosed
#print axioms gainBand_range
end SciCert.UQ.CoupledPlannedBrier
