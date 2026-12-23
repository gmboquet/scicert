import SciCert.UQ.CoupledPlannedBrier

/-! Discrimination between two equally weighted worlds from the observed
inside/outside bit. A randomized classifier has one choice probability
for each reported value of that bit. -/
namespace SciCert.UQ.CoupledBinaryDiscrimination

open Set MeasureTheory
open ProxyCalibration (Band inside)
open CoupledPlannedBrier (valid)

noncomputable def separation (p q : ℝ) : ℝ := |p-q|
noncomputable def accuracy (p q : ℝ) : ℝ := (1+separation p q)/2

/-- Probability of any event of the reported binary experiment, given its
inside probability. The labels are `true` for inside and `false` for outside. -/
noncomputable def eventProbability (p : ℝ) (s : Set Bool) : ℝ := by
  classical
  exact (if true ∈ s then p else 0) + (if false ∈ s then 1-p else 0)

private theorem binary_events (s : Set Bool) : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = univ := by
  classical
  by_cases hi : true ∈ s <;> by_cases ho : false ∈ s
  · right; right; right; ext b; cases b <;> simp [hi,ho]
  · right; left; ext b; cases b <;> simp [hi,ho]
  · right; right; left; ext b; cases b <;> simp [hi,ho]
  · left; ext b; cases b <;> simp [hi,ho]

/-- An actual law on any history and noise space induces precisely this event
probability after reporting the binary outcome. -/
theorem observation_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (read : Ω → Bool) (measured : MeasurableSet (read ⁻¹' ({true} : Set Bool))) (s : Set Bool) :
    μ.real (read ⁻¹' s) = eventProbability (μ.real (read ⁻¹' ({true} : Set Bool))) s := by
  classical
  have whole (r : ℝ) : r+(1-r) = 1 := by ring
  rcases binary_events s with h | h | h | h <;> subst s
  · simp [eventProbability]
  · simp [eventProbability]
  · have outside : read ⁻¹' ({false} : Set Bool) = (read ⁻¹' ({true} : Set Bool))ᶜ := by
      ext z
      cases hz : read z <;> simp [hz]
    simp [eventProbability,outside,measureReal_compl measured,measureReal_univ_eq_one]
  · rw [Set.preimage_univ,measureReal_univ_eq_one]
    simp [eventProbability,whole]

/-- The maximum absolute difference over all events is the total variation
distance of the reported binary distributions. The inside event attains it. -/
theorem total_variation (p q : ℝ) :
    IsGreatest (range (fun s : Set Bool => |eventProbability p s-eventProbability q s|)) (separation p q) := by
  classical
  refine ⟨⟨{true},by simp [eventProbability,separation]⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  have whole (r : ℝ) : r+(1-r) = 1 := by ring
  rcases binary_events s with h | h | h | h <;> subst s
  · simp [eventProbability,separation]
  · simp [eventProbability,separation]
  · have neg : (1-p)-(1-q) = -(p-q) := by ring
    simp [eventProbability,separation,neg,abs_sub_comm q p]
  · simp [eventProbability,separation,whole]

/-- Total variation over the reported events of two actual fitted laws. -/
theorem observable_total_variation {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (read : Ω → Bool) (read' : Ω' → Bool)
    (meas : MeasurableSet (read ⁻¹' ({true} : Set Bool))) (meas' : MeasurableSet (read' ⁻¹' ({true} : Set Bool))) :
    IsGreatest (range (fun s : Set Bool => |μ.real (read ⁻¹' s)-ν.real (read' ⁻¹' s)|))
      (separation (μ.real (read ⁻¹' ({true} : Set Bool))) (ν.real (read' ⁻¹' ({true} : Set Bool)))) := by
  let p := μ.real (read ⁻¹' ({true} : Set Bool))
  let q := ν.real (read' ⁻¹' ({true} : Set Bool))
  have identity : (fun s : Set Bool => |μ.real (read ⁻¹' s)-ν.real (read' ⁻¹' s)|) =
      fun s => |eventProbability p s-eventProbability q s| := by
    funext s
    exact congrArg₂ (fun x y : ℝ => |x-y|) (observation_probability μ read meas s)
      (observation_probability ν read' meas' s)
  rw [identity]
  exact total_variation p q

/-- The two conditional probabilities specify how often the procedure guesses
the first world on an inside or outside reading. Each world gets weight 1/2. -/
noncomputable def balanced (p q onInside onOutside : ℝ) : ℝ :=
  ((p*onInside+(1-p)*onOutside) + (q*(1-onInside)+(1-q)*(1-onOutside)))/2

/-- Probability of choosing the first world, conditional on the reported bit. -/
noncomputable def guessProbability {Ω : Type*} (s : Set Ω) (i o : ℝ) (x : Ω) : ℝ :=
  s.indicator (fun _ => i) x + sᶜ.indicator (fun _ => o) x

private theorem expected_guess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) (hs : MeasurableSet s) (i o : ℝ) :
    (∫ x, guessProbability s i o x ∂μ) = μ.real s*i+(1-μ.real s)*o := by
  unfold guessProbability
  rw [integral_add ((integrable_const i).indicator hs) ((integrable_const o).indicator hs.compl)]
  simp only [integral_indicator hs,integral_indicator hs.compl,setIntegral_const,smul_eq_mul,
    measureReal_compl hs,measureReal_univ_eq_one]

/-- Average actual correctness under the two equally weighted fitted laws.
Their latent history and noise spaces may differ. -/
theorem expected_balanced {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set Ω) (t : Set Ω') (hs : MeasurableSet s) (ht : MeasurableSet t) (i o : ℝ) :
    balanced (μ.real s) (ν.real t) i o =
      ((∫ x, guessProbability s i o x ∂μ) + ∫ y, guessProbability t (1-i) (1-o) y ∂ν)/2 := by
  simp only [balanced,expected_guess μ s hs,expected_guess ν t ht]

theorem balanced_eq (p q i o : ℝ) : balanced p q i o = (1+(p-q)*(i-o))/2 := by
  unfold balanced
  ring

theorem optimal (p q onInside onOutside : ℝ) (hi : onInside ∈ Icc 0 1) (ho : onOutside ∈ Icc 0 1) :
    balanced p q onInside onOutside ≤ accuracy p q := by
  have d : |onInside-onOutside| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hi.1,ho.2],by linarith [hi.2,ho.1]⟩
  have bound : (p-q)*(onInside-onOutside) ≤ |p-q| :=
    calc
      _ ≤ |(p-q)*(onInside-onOutside)| := le_abs_self _
      _ = |p-q| * |onInside-onOutside| := abs_mul _ _
      _ ≤ |p-q| * 1 := mul_le_mul_of_nonneg_left d (abs_nonneg _)
      _ = _ := mul_one _
  rw [balanced_eq]
  unfold accuracy separation
  linarith

/-- The deterministic optimal rule chooses the first world on inside readings
if its inside probability is at least as large, and reverses the decision otherwise. -/
noncomputable def best (p q : ℝ) (hit : Bool) : ℝ :=
  if q ≤ p then (if hit then 1 else 0) else (if hit then 0 else 1)

theorem best_rule (p q : ℝ) :
    best p q true ∈ Icc 0 1 ∧ best p q false ∈ Icc 0 1 ∧
      balanced p q (best p q true) (best p q false) = accuracy p q := by
  by_cases h : q ≤ p
  · simp [best,h,balanced_eq,accuracy,separation,abs_of_nonneg (sub_nonneg.mpr h)]
  · have rev : p ≤ q := le_of_not_ge h
    simp [best,h,balanced_eq,accuracy,separation,abs_of_nonpos (sub_nonpos.mpr rev)]

theorem attained (p q : ℝ) :
    ∃ i ∈ Icc (0:ℝ) 1, ∃ o ∈ Icc (0:ℝ) 1, balanced p q i o = accuracy p q := by
  obtain ⟨hi,ho,eq⟩ := best_rule p q
  exact ⟨_,hi,_,ho,eq⟩

theorem tie (p i o : ℝ) : balanced p p i o = 1/2 ∧ accuracy p p = 1/2 := by
  simp [balanced_eq,accuracy,separation]

abbrev separationBand := CoupledPlannedBrier.distanceBand

def accuracyBand (d : Band) : Band := ((1+d.1)/2,(1+d.2)/2)

theorem separation_enclosed (a b : Band) (p q : ℝ) (hp : inside a p) (hq : inside b q) :
    inside (separationBand a b) (separation p q) :=
  CoupledPlannedBrier.distance_enclosed a b p q hp hq

theorem accuracy_enclosed (d : Band) (p q : ℝ) (h : inside d (separation p q)) :
    inside (accuracyBand d) (accuracy p q) := by
  simp only [inside,accuracy,accuracyBand,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem separationBand_range (a b : Band) (va : valid a) (vb : valid b) : valid (separationBand a b) := by
  have member (s : Band) (v : valid s) : inside s (s.1 : ℝ) := ⟨le_rfl,by exact_mod_cast v.2.1⟩
  have h := separation_enclosed a b a.1 b.1 (member a va) (member b vb)
  exact ⟨le_max_left _ _,by exact_mod_cast h.1.trans h.2,
    max_le (by linarith [va.2.2,vb.1]) (by linarith [vb.2.2,va.1])⟩

theorem accuracyBand_range (d : Band) (v : valid d) :
    1/2 ≤ (accuracyBand d).1 ∧ (accuracyBand d).1 ≤ (accuracyBand d).2 ∧ (accuracyBand d).2 ≤ 1 := by
  simp only [accuracyBand]
  exact ⟨by linarith [v.1],by linarith [v.2.1],by linarith [v.2.2]⟩

#print axioms observation_probability
#print axioms total_variation
#print axioms observable_total_variation
#print axioms expected_balanced
#print axioms optimal
#print axioms best_rule
#print axioms attained
#print axioms tie
#print axioms separation_enclosed
#print axioms accuracy_enclosed
#print axioms separationBand_range
#print axioms accuracyBand_range
end SciCert.UQ.CoupledBinaryDiscrimination
