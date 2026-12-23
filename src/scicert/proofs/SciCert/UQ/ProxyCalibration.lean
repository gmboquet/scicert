import Mathlib.Tactic

/-! Rational inverse intervals for a polygonal calibration curve. A segment
owns both input endpoints. Adjacent segments of a continuous curve therefore
agree at a shared knot. Flat segments may contribute their entire domain. -/

namespace SciCert.UQ.ProxyCalibration

abbrev Band := ℚ × ℚ

structure Segment where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
  deriving DecidableEq

def inside (p : Band) (x : ℝ) : Prop := (p.1 : ℝ) ≤ x ∧ x ≤ (p.2 : ℝ)

def optionalInside : Option Band → ℝ → Prop
  | none, _ => False
  | some p, x => inside p x

def Segment.slope (s : Segment) : ℚ := (s.y1 - s.y0) / (s.x1 - s.x0)

noncomputable def Segment.value (s : Segment) (x : ℝ) : ℝ :=
  (s.y0 : ℝ) + (s.slope : ℝ) * (x - (s.x0 : ℝ))

def Segment.inverseAt (s : Segment) (y : ℚ) : ℚ := s.x0 + (y - s.y0) / s.slope

private def bottom (s : Segment) (r : Band) := max (min s.y0 s.y1) r.1
private def top (s : Segment) (r : Band) := min (max s.y0 s.y1) r.2

def inverseSegment (s : Segment) (r : Band) : Option Band :=
  if s.y0 = s.y1 then
    if r.1 ≤ s.y0 ∧ s.y0 ≤ r.2 then some (s.x0, s.x1) else none
  else if bottom s r ≤ top s r then
    let a := s.inverseAt (bottom s r)
    let b := s.inverseAt (top s r)
    some (min a b, max a b)
  else none

private theorem left_value (s : Segment) : s.value (s.x0 : ℝ) = s.y0 := by
  simp [Segment.value]

private theorem right_value (s : Segment) (h : s.x0 < s.x1) : s.value (s.x1 : ℝ) = s.y1 := by
  have nonzero : (s.x1 : ℝ) - s.x0 ≠ 0 := by exact_mod_cast (sub_pos.mpr h).ne'
  simp only [Segment.value, Segment.slope, Rat.cast_div, Rat.cast_sub]
  field_simp [nonzero] <;> ring

theorem adjacent_values_agree (s t : Segment) (valid : s.x0 < s.x1)
    (knot : s.x1 = t.x0) (reading : s.y1 = t.y0) : s.value s.x1 = t.value s.x1 := by
  calc
    s.value s.x1 = ↑s.y1 := right_value s valid
    _ = ↑t.y0 := by rw [reading]
    _ = t.value s.x1 := by rw [knot, left_value]

private theorem inverse_value (s : Segment) (nonzero : s.slope ≠ 0) (y : ℚ) :
    s.value (s.inverseAt y : ℝ) = (y : ℝ) := by
  have real_ne : (s.slope : ℝ) ≠ 0 := by exact_mod_cast nonzero
  simp only [Segment.value, Segment.inverseAt, Rat.cast_add, Rat.cast_sub, Rat.cast_div]
  field_simp [real_ne] <;> ring

private theorem monotone_or_antitone (s : Segment) (nonzero : s.slope ≠ 0) :
    StrictMono s.value ∨ StrictAnti s.value := by
  have real_ne : (s.slope : ℝ) ≠ 0 := by exact_mod_cast nonzero
  rcases lt_or_gt_of_ne real_ne with neg | pos
  · right
    intro x y h
    exact add_lt_add_left (mul_lt_mul_of_neg_left (sub_lt_sub_right h (s.x0 : ℝ)) neg) _
  · left
    intro x y h
    exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right h (s.x0 : ℝ)) pos) _

private theorem between_map {f : ℝ → ℝ} (direction : StrictMono f ∨ StrictAnti f) (a b x : ℝ) :
    (min a b ≤ x ∧ x ≤ max a b) ↔ (min (f a) (f b) ≤ f x ∧ f x ≤ max (f a) (f b)) := by
  rcases direction with inc | dec
  · simp only [min_le_iff, le_max_iff, inc.le_iff_le]
  · simp only [min_le_iff, le_max_iff, dec.le_iff_ge]
    tauto

theorem Segment.value_inside_endpoints (s : Segment) (valid : s.x0 < s.x1)
    {x : ℝ} (member : inside (s.x0,s.x1) x) :
    inside (min s.y0 s.y1,max s.y0 s.y1) (s.value x) := by
  by_cases flat : s.y0 = s.y1
  · simp [inside, Segment.value, Segment.slope, flat]
  · have nz : s.slope ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm flat)) (sub_pos.mpr valid).ne'
    have ordered : (s.x0 : ℝ) ≤ s.x1 := by exact_mod_cast valid.le
    have h := between_map (monotone_or_antitone s nz) s.x0 s.x1 x
    simp only [min_eq_left ordered, max_eq_right ordered, left_value, right_value s valid] at h
    simpa only [inside, Rat.cast_min, Rat.cast_max] using h.mp member

theorem inverse_segment_iff (s : Segment) (valid : s.x0 < s.x1) (r : Band) (x : ℝ) :
    optionalInside (inverseSegment s r) x ↔ inside (s.x0, s.x1) x ∧ inside r (s.value x) := by
  by_cases flat : s.y0 = s.y1
  · have val : s.value x = s.y0 := by simp [Segment.value, Segment.slope, flat]
    have fits : inside r (s.value x) ↔ r.1 ≤ s.y0 ∧ s.y0 ≤ r.2 := by simp [inside, val]
    simp only [inverseSegment, if_pos flat, fits]
    split <;> simp_all [optionalInside]
  · have nonzero : s.slope ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm flat)) (sub_pos.mpr valid).ne'
    have direction := monotone_or_antitone s nonzero
    have xr : (s.x0 : ℝ) ≤ s.x1 := by exact_mod_cast valid.le
    have domain : inside (s.x0, s.x1) x ↔
        min (s.y0 : ℝ) s.y1 ≤ s.value x ∧ s.value x ≤ max (s.y0 : ℝ) s.y1 := by
      simpa only [inside, min_eq_left xr, max_eq_right xr, left_value, right_value s valid]
        using between_map direction s.x0 s.x1 x
    have clipped : ((bottom s r : ℝ) ≤ s.value x ∧ s.value x ≤ (top s r : ℝ)) ↔
        inside (s.x0, s.x1) x ∧ inside r (s.value x) := by
      rw [domain]
      simp only [bottom, top, inside, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
      tauto
    by_cases overlap : bottom s r ≤ top s r
    · have yr : (bottom s r : ℝ) ≤ (top s r : ℝ) := by exact_mod_cast overlap
      rw [inverseSegment, if_neg flat, if_pos overlap]
      refine Iff.trans ?_ clipped
      simpa only [optionalInside, inside, Rat.cast_min, Rat.cast_max, inverse_value s nonzero,
        min_eq_left yr, max_eq_right yr] using
        between_map direction (s.inverseAt (bottom s r)) (s.inverseAt (top s r)) x
    · rw [inverseSegment, if_neg flat, if_neg overlap]
      change False ↔ _
      constructor
      · exact False.elim
      · intro fit
        obtain ⟨low, high⟩ := clipped.mpr fit
        exact overlap (by exact_mod_cast low.trans high)

def inverseCurve (curve : List Segment) (reading : Band) : List Band :=
  curve.filterMap (fun s => inverseSegment s reading)

def covers (bands : List Band) (x : ℝ) : Prop := ∃ p ∈ bands, inside p x

def fits (curve : List Segment) (reading : Band) (x : ℝ) : Prop :=
  ∃ s ∈ curve, inside (s.x0, s.x1) x ∧ inside reading (s.value x)

theorem curve_inverse_iff {curve : List Segment} (valid : ∀ s ∈ curve, s.x0 < s.x1) (r : Band) (x : ℝ) :
    covers (inverseCurve curve r) x ↔ fits curve r x := by
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨s, hs, eq⟩ := List.mem_filterMap.mp hp
    refine ⟨s, hs, (inverse_segment_iff s (valid s hs) r x).mp ?_⟩
    rw [eq]
    exact hx
  · rintro ⟨s, hs, hx⟩
    have inv := (inverse_segment_iff s (valid s hs) r x).mpr hx
    cases eq : inverseSegment s r with
    | none => simp only [eq, optionalInside] at inv
    | some p =>
      exact ⟨p, List.mem_filterMap.mpr ⟨s, hs, eq⟩, by simpa only [eq, optionalInside] using inv⟩

def widen (p : Band) (radius : ℚ) : Band := (p.1 - radius, p.2 + radius)

def relaxed (curve : List Segment) (reading : Band) (outputError inputError : ℚ) : List Band :=
  (inverseCurve curve (widen reading outputError)).map (fun p => widen p inputError)

private theorem widened_mem {p : Band} {a b : ℝ} {radius : ℚ}
    (inside_a : inside p a) (error : |a - b| ≤ (radius : ℝ)) : inside (widen p radius) b := by
  obtain ⟨lo, hi⟩ := inside_a
  obtain ⟨left, right⟩ := abs_le.mp error
  simp only [widen, inside, Rat.cast_add, Rat.cast_sub]
  constructor <;> linarith

/-- Widen in sensor-output units, invert on the physical support, then widen
in input units. Every actual compatible reading survives this relaxation. -/
theorem relaxed_reading_sound {curve : List Segment} (valid : ∀ s ∈ curve, s.x0 < s.x1)
    {r : Band} {s : Segment} (used : s ∈ curve) {actual nominal reading : ℝ}
    {outputError inputError : ℚ} (domain : inside (s.x0, s.x1) actual) (accepted : inside r reading)
    (output_bound : |reading - s.value actual| ≤ (outputError : ℝ))
    (input_bound : |actual - nominal| ≤ (inputError : ℝ)) :
    covers (relaxed curve r outputError inputError) nominal := by
  have found := (curve_inverse_iff valid (widen r outputError) actual).mpr
    ⟨s, used, domain, widened_mem accepted output_bound⟩
  obtain ⟨p, hp, ha⟩ := found
  exact ⟨widen p inputError, List.mem_map.mpr ⟨p, hp, rfl⟩, widened_mem ha input_bound⟩

@[simp] theorem widen_zero (p : Band) : widen p 0 = p := by
  cases p
  simp [widen]

@[simp] theorem relaxed_zero (curve : List Segment) (r : Band) :
    relaxed curve r 0 0 = inverseCurve curve r := by simp [relaxed]

/-- Every calibrated reading and the scientific target use the same history
assignment. At zero error inverse-band membership is equivalent in both directions. -/
theorem joint_exact {Θ ι : Type*} (curve : ι → List Segment) (reading : ι → Band)
    (signal : ι → Θ → ℝ) (prior : Θ → Prop) (target : Θ → ℝ) (y : ℝ)
    (valid : ∀ i, ∀ s ∈ curve i, s.x0 < s.x1) :
    (∃ θ, prior θ ∧ target θ = y ∧ ∀ i, covers (relaxed (curve i) (reading i) 0 0) (signal i θ)) ↔
    (∃ θ, prior θ ∧ target θ = y ∧ ∀ i, fits (curve i) (reading i) (signal i θ)) := by
  simp only [relaxed_zero]
  constructor <;> rintro ⟨θ, hp, hy, hc⟩ <;> refine ⟨θ, hp, hy, fun i => ?_⟩
  · exact (curve_inverse_iff (valid i) _ _).mp (hc i)
  · exact (curve_inverse_iff (valid i) _ _).mpr (hc i)

theorem target_enclosed {p : Band} {nominal actual : ℝ} {radius : ℚ}
    (nominal_bound : inside p nominal) (remainder : |actual - nominal| ≤ (radius : ℝ)) :
    inside (widen p radius) actual :=
  widened_mem nominal_bound ((abs_sub_comm nominal actual).le.trans remainder)

#print axioms adjacent_values_agree
#print axioms inverse_segment_iff
#print axioms curve_inverse_iff
#print axioms relaxed_reading_sound
#print axioms joint_exact
#print axioms target_enclosed

end SciCert.UQ.ProxyCalibration
