import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Closed-time-window statistics of an original quadratic trajectory. -/
namespace SciCert.UQ.PhysicalWindowCalculus

inductive Statistic where
  | minimum | maximum | mean
  deriving DecidableEq

def Statistic.name : Statistic → String
  | .minimum => "minimum" | .maximum => "maximum" | .mean => "mean"

structure Law where
  start : ℚ
  rate : ℚ
  curvature : ℚ
  deriving DecidableEq

def Law.eval (p : Law) (t : ℚ) := p.rate*(t-p.start) + p.curvature*(t-p.start)^2
noncomputable def Law.path (p : Law) (t : ℝ) : ℝ :=
  (p.rate : ℝ)*(t-p.start) + (p.curvature : ℝ)*(t-p.start)^2
def Law.opposite (p : Law) : Law := ⟨p.start,-p.rate,-p.curvature⟩
@[simp] theorem Law.path_rat (p : Law) (t : ℚ) : p.path (t : ℝ) = p.eval t := by
  simp [Law.path, Law.eval]
@[simp] theorem Law.path_opposite (p : Law) (t : ℝ) : p.opposite.path t = -p.path t := by
  simp [Law.path, Law.opposite] <;> ring

def Law.lowTime (p : Law) (a b : ℚ) : ℚ :=
  if 0 < p.curvature then max a (min b (p.start - p.rate/(2*p.curvature)))
  else if p.eval a ≤ p.eval b then a else b

def Law.arg (p : Law) (a b : ℚ) : Statistic → Option ℚ
  | .minimum => some (p.lowTime a b)
  | .maximum => some (p.opposite.lowTime a b)
  | .mean => none

def Law.meanOffset (p : Law) (a b : ℚ) : ℚ :=
  let l := a-p.start
  let u := b-p.start
  p.rate*(l+u)/2 + p.curvature*(l*l+l*u+u*u)/3

def Law.offset (p : Law) (a b : ℚ) : Statistic → ℚ
  | .minimum => p.eval (p.lowTime a b)
  | .maximum => p.eval (p.opposite.lowTime a b)
  | .mean => p.meanOffset a b

/-- The secant slope from u to t is affine in t, including its derivative at u=t. -/
def Law.slope (p : Law) (u t : ℚ) := p.rate+p.curvature*(u+t-2*p.start)
def Law.lowOK (p : Law) (a b u : ℚ) : Prop :=
  a ≤ u ∧ u ≤ b ∧
  ((a=b) ∨ (u=a ∧ 0 ≤ p.slope u a ∧ 0 ≤ p.slope u b) ∨
   (u=b ∧ p.slope u a < 0 ∧ p.slope u b ≤ 0) ∨
   (0 < p.curvature ∧ p.slope u u = 0))
instance (p : Law) (a b u : ℚ) : Decidable (p.lowOK a b u) := by
  unfold Law.lowOK; infer_instance

def Law.valid (p : Law) (a b : ℚ) : Statistic → Prop
  | .minimum => p.lowOK a b (p.lowTime a b)
  | .maximum => p.opposite.lowOK a b (p.opposite.lowTime a b)
  | .mean => a < b
instance (p : Law) (a b : ℚ) (s : Statistic) : Decidable (p.valid a b s) := by
  cases s <;> dsimp [Law.valid] <;> infer_instance

private theorem secant_lower (s r k a b u t : ℝ) (ha : a ≤ u) (hb : u ≤ b)
    (hta : a ≤ t) (htb : t ≤ b)
    (h : a=b ∨ (u=a ∧ 0 ≤ r+k*(u+a-2*s) ∧ 0 ≤ r+k*(u+b-2*s)) ∨
       (u=b ∧ r+k*(u+a-2*s) < 0 ∧ r+k*(u+b-2*s) ≤ 0) ∨
       (0 < k ∧ r+k*(u+u-2*s)=0)) :
    0 ≤ (t-u)*(r+k*(u+t-2*s)) ∧ ((t-u)*(r+k*(u+t-2*s))=0 → u ≤ t) := by
  rcases h with eq | ⟨left,hl,hr⟩ | ⟨right,hl,hr⟩ | ⟨hk,hv⟩
  · have hu : u = a := by linarith
    have ht : t = a := by linarith
    simp [hu,ht]
  · subst u
    refine ⟨mul_nonneg (sub_nonneg.mpr hta) ?_, fun _ => hta⟩
    rcases le_total 0 k with hk | hk
    · nlinarith [mul_nonneg hk (sub_nonneg.mpr hta)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr htb)]
  · subst u
    have slope : r+k*(b+t-2*s) ≤ 0 := by
      rcases le_total 0 k with hk | hk
      · nlinarith [mul_nonneg hk (sub_nonneg.mpr htb)]
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hta)]
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htb) slope, ?_⟩
    intro eq
    by_contra! lt
    have z := (mul_eq_zero.mp eq).resolve_left (ne_of_lt (sub_neg.mpr lt))
    rcases lt_or_ge 0 k with hk | hk
    · nlinarith [mul_pos hk (sub_pos.mpr lt)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hta)]
  · have eq : (t-u)*(r+k*(u+t-2*s)) = k*(t-u)^2 := by
      have hlin : r+k*(u+t-2*s) = k*(t-u) := by nlinarith
      rw [hlin]; ring
    rw [eq]
    refine ⟨mul_nonneg hk.le (sq_nonneg _), ?_⟩
    intro hz
    have hs := (mul_eq_zero.mp hz).resolve_left hk.ne'
    by_contra! lt
    exact pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_lt lt)) hs

/-- A checked argmin attains the lower bound and is the earliest attaining time. -/
theorem Law.low_spec (p : Law) (a b u : ℚ) (h : p.lowOK a b u) (t : ℝ)
    (ht : t ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    p.path u ≤ p.path t ∧ (p.path u = p.path t → (u : ℝ) ≤ t) := by
  obtain ⟨lo,hi,cert⟩ := h
  have hc : (a:ℝ)=b ∨ ((u:ℝ)=a ∧ 0 ≤ (p.rate:ℝ)+p.curvature*(u+(a:ℝ)-2*p.start) ∧
      0 ≤ (p.rate:ℝ)+p.curvature*(u+(b:ℝ)-2*p.start)) ∨
      ((u:ℝ)=b ∧ (p.rate:ℝ)+p.curvature*(u+(a:ℝ)-2*p.start)<0 ∧
      (p.rate:ℝ)+p.curvature*(u+(b:ℝ)-2*p.start)≤0) ∨
      (0<(p.curvature:ℝ) ∧ (p.rate:ℝ)+p.curvature*(u+(u:ℝ)-2*p.start)=0) := by
    unfold Law.slope at cert
    exact_mod_cast cert
  obtain ⟨nonneg,earliest⟩ := secant_lower p.start p.rate p.curvature a b u t
    (by exact_mod_cast lo) (by exact_mod_cast hi) ht.1 ht.2 hc
  have delta : p.path t - p.path u = (t-u)*((p.rate:ℝ)+p.curvature*(u+t-2*p.start)) := by
    unfold Law.path; ring
  exact ⟨by linarith, fun eq => earliest (by linarith)⟩

def Represents (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : Statistic → Prop
  | .minimum => (∃ t ∈ Set.Icc a b, f t = y) ∧ ∀ t ∈ Set.Icc a b, y ≤ f t
  | .maximum => (∃ t ∈ Set.Icc a b, f t = y) ∧ ∀ t ∈ Set.Icc a b, f t ≤ y
  | .mean => y = (∫ t in a..b, f t)/(b-a)

theorem mean_integral (p : Law) (a b : ℚ) (h : a < b) (v : ℝ) :
    (∫ t in (a:ℝ)..(b:ℝ), v+p.path t)/((b:ℝ)-a) = v+p.meanOffset a b := by
  have expand : (fun t : ℝ => v+p.path t) = fun t : ℝ =>
      ((v-p.rate*p.start+(p.curvature:ℝ)*p.start^2)+t*((p.rate:ℝ)-2*p.curvature*p.start))+
        t^2*(p.curvature:ℝ) := by
    funext t; unfold Law.path; push_cast; ring
  rw [expand, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_pow, integral_id, intervalIntegral.integral_const]
  have nonzero : (b:ℝ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  unfold Law.meanOffset
  push_cast
  simp only [smul_eq_mul]
  field_simp
  <;> ring

theorem nominal_represents (p : Law) (a b : ℚ) (s : Statistic) (ok : p.valid a b s) (v : ℝ) :
    Represents a b (fun t => v+p.path t) (v+p.offset a b s) s := by
  cases s with
  | minimum =>
    let u := p.lowTime a b
    have hu : p.lowOK a b u := ok
    exact ⟨⟨u, ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2.1⟩, by simp [u,Law.offset]⟩,
      fun t ht => by simpa [Law.offset,u] using add_le_add_left ((p.low_spec a b u hu t ht).1) v⟩
  | maximum =>
    let u := p.opposite.lowTime a b
    have hu : p.opposite.lowOK a b u := ok
    refine ⟨⟨u, ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2.1⟩, by simp [u,Law.offset]⟩, ?_⟩
    intro t ht
    have e : -p.path u ≤ -p.path t := by
      simpa only [Law.path_opposite] using (p.opposite.low_spec a b u hu t ht).1
    have high : p.path t ≤ (p.eval u : ℝ) := by
      simpa only [Law.path_rat] using (neg_le_neg_iff.mp e)
    exact add_le_add_left high v
  | mean => exact (mean_integral p a b ok v).symm

/-- Thresholds on extrema quantify over the original trajectory, including both endpoints. -/
theorem minimum_at_least {a b y k : ℝ} {f} (h : Represents a b f y .minimum) :
    k ≤ y ↔ ∀ t ∈ Set.Icc a b, k ≤ f t := by
  obtain ⟨⟨t,ht,rfl⟩,low⟩ := h
  exact ⟨fun hk u hu => hk.trans (low u hu), fun hall => hall t ht⟩
theorem minimum_at_most {a b y k : ℝ} {f} (h : Represents a b f y .minimum) :
    y ≤ k ↔ ∃ t ∈ Set.Icc a b, f t ≤ k := by
  obtain ⟨⟨t,ht,rfl⟩,low⟩ := h
  exact ⟨fun hk => ⟨t,ht,hk⟩, fun ⟨u,hu,hk⟩ => (low u hu).trans hk⟩
theorem maximum_at_least {a b y k : ℝ} {f} (h : Represents a b f y .maximum) :
    k ≤ y ↔ ∃ t ∈ Set.Icc a b, k ≤ f t := by
  obtain ⟨⟨t,ht,rfl⟩,high⟩ := h
  exact ⟨fun hk => ⟨t,ht,hk⟩, fun ⟨u,hu,hk⟩ => hk.trans (high u hu)⟩
theorem maximum_at_most {a b y k : ℝ} {f} (h : Represents a b f y .maximum) :
    y ≤ k ↔ ∀ t ∈ Set.Icc a b, f t ≤ k := by
  obtain ⟨⟨t,ht,rfl⟩,high⟩ := h
  exact ⟨fun hk u hu => (high u hu).trans hk, fun hall => hall t ht⟩

def Meets (atLeast : Bool) (threshold y : ℝ) : Prop :=
  if atLeast then threshold ≤ y else y ≤ threshold

def PathEvent (a b : ℝ) (f : ℝ → ℝ) (k : ℝ) : Statistic → Bool → Prop
  | .minimum, true => ∀ t ∈ Set.Icc a b, k ≤ f t
  | .minimum, false => ∃ t ∈ Set.Icc a b, f t ≤ k
  | .maximum, true => ∃ t ∈ Set.Icc a b, k ≤ f t
  | .maximum, false => ∀ t ∈ Set.Icc a b, f t ≤ k
  | .mean, flag => Meets flag k ((∫ t in a..b, f t)/(b-a))

theorem event_iff {a b y k : ℝ} {f} (s : Statistic) (flag : Bool) (h : Represents a b f y s) :
    Meets flag k y ↔ PathEvent a b f k s flag := by
  cases s with
  | minimum => cases flag <;> first | exact minimum_at_most h | exact minimum_at_least h
  | maximum => cases flag <;> first | exact maximum_at_most h | exact maximum_at_least h
  | mean =>
    change y = _ at h
    simpa only [PathEvent,h]

private theorem mean_bound {a b : ℝ} (hab : a < b) {g : ℝ → ℝ} (cont : ContinuousOn g (Set.Icc a b))
    (e : ℝ) (bound : ∀ t ∈ Set.Icc a b, |g t| ≤ e) : |(∫ t in a..b, g t)/(b-a)| ≤ e := by
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le (cont.intervalIntegrable_of_Icc hab.le)
    (g := fun _ => e) intervalIntegrable_const (fun t ht => (abs_le.mp (bound t ht)).2)
  have lo := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab.le (f := fun _ => -e) intervalIntegrable_const
    (cont.intervalIntegrable_of_Icc hab.le) (fun t ht => (abs_le.mp (bound t ht)).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo hi
  exact abs_le.mpr ⟨(le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [lo, mul_comm (b-a) (-e)]),
    (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith only [hi, mul_comm (b-a) e])⟩

theorem discrepancy_bound (p : Law) (a b : ℚ) (s : Statistic) (v e y : ℝ) (d : ℝ → ℝ)
    (ok : p.valid a b s) (cont : ContinuousOn d (Set.Icc (a:ℝ) (b:ℝ)))
    (bound : ∀ t ∈ Set.Icc (a:ℝ) (b:ℝ), |d t| ≤ e)
    (stat : Represents a b (fun t => (v+p.path t)+d t) y s) :
    |y-(v+p.offset a b s)| ≤ e := by
  have nominal := nominal_represents p a b s ok v
  cases s with
  | minimum =>
    obtain ⟨⟨t,ht,et⟩, actual⟩ := stat
    obtain ⟨⟨u,hu,eu⟩, nom⟩ := nominal
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (bound t ht)).1, nom t ht],
      by linarith [(abs_le.mp (bound u hu)).2, actual u hu]⟩
  | maximum =>
    obtain ⟨⟨t,ht,et⟩, actual⟩ := stat
    obtain ⟨⟨u,hu,eu⟩, nom⟩ := nominal
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (bound u hu)).1, actual u hu],
      by linarith [(abs_le.mp (bound t ht)).2, nom t ht]⟩
  | mean =>
    have hab : (a:ℝ) < b := by exact_mod_cast (show a < b from ok)
    have integral := mean_bound hab cont e bound
    change y = _ at stat
    change v+(p.meanOffset a b:ℝ) = _ at nominal
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; unfold Law.path; fun_prop)
      (cont.intervalIntegrable_of_Icc hab.le), add_div, ← nominal] at stat
    change |y-(v+(p.meanOffset a b:ℝ))| ≤ e
    rw [stat, add_sub_cancel_left]
    exact integral

#print axioms Law.low_spec
#print axioms mean_integral
#print axioms nominal_represents
#print axioms minimum_at_least
#print axioms minimum_at_most
#print axioms maximum_at_least
#print axioms maximum_at_most
#print axioms event_iff
#print axioms discrepancy_bound
end SciCert.UQ.PhysicalWindowCalculus
