import SciCert.UQ.ProxyCalibration
import SciCert.Statistics.AffineProjection

/-! The forward image of a finite union of physical input bands under the
original polygonal proxy curve. Each segment is restricted to its own domain
before its endpoints are mapped. -/
namespace SciCert.UQ.ProxyPrediction

open ProxyCalibration (Band Segment inside optionalInside widen)
open SciCert.Statistics

private def valueAt (s : Segment) (x : ℚ) : ℚ :=
  s.y0 + s.slope * (x - s.x0)

private theorem cast_valueAt (s : Segment) (x : ℚ) :
    (valueAt s x : ℝ) = s.value (x : ℝ) := by
  simp [valueAt, ProxyCalibration.Segment.value]

def imageSegment (s : Segment) (p : Band) : Option Band :=
  let l := max p.1 s.x0
  let u := min p.2 s.x1
  if l ≤ u then some (min (valueAt s l) (valueAt s u), max (valueAt s l) (valueAt s u))
  else none

private theorem affine_range (s : Segment) (a b y : ℝ) (hab : a ≤ b) :
    (min (s.value a) (s.value b) ≤ y ∧ y ≤ max (s.value a) (s.value b)) ↔
      ∃ x, (a ≤ x ∧ x ≤ b) ∧ s.value x = y := by
  by_cases flat : (s.slope : ℝ) = 0
  · simp only [ProxyCalibration.Segment.value, flat, zero_mul, add_zero, min_self, max_self]
    constructor
    · rintro ⟨l, u⟩
      exact ⟨a, ⟨le_rfl, hab⟩, le_antisymm l u⟩
    · rintro ⟨_, _, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have direction : StrictMono s.value ∨ StrictAnti s.value := by
    rcases lt_or_gt_of_ne flat with neg | pos
    · right
      intro x z h
      exact add_lt_add_left (mul_lt_mul_of_neg_left (sub_lt_sub_right h (s.x0 : ℝ)) neg) _
    · left
      intro x z h
      exact add_lt_add_left (mul_lt_mul_of_pos_left (sub_lt_sub_right h (s.x0 : ℝ)) pos) _
  have between (x : ℝ) : (a ≤ x ∧ x ≤ b) ↔
      min (s.value a) (s.value b) ≤ s.value x ∧ s.value x ≤ max (s.value a) (s.value b) := by
    rcases direction with inc | dec
    · simp only [min_eq_left (inc.monotone hab), max_eq_right (inc.monotone hab), inc.le_iff_le]
    · simp only [min_eq_right (dec.antitone hab), max_eq_left (dec.antitone hab), dec.le_iff_ge, and_comm]
  constructor
  · intro hy
    let x := (s.x0 : ℝ) + (y - s.y0) / (s.slope : ℝ)
    have hx : s.value x = y := by
      dsimp only [ProxyCalibration.Segment.value, x]
      field_simp [flat] <;> ring
    exact ⟨x, (between x).mpr (by simpa only [hx] using hy), hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact (between x).mp hx

theorem image_segment_iff (s : Segment) (p : Band) (y : ℝ) :
    optionalInside (imageSegment s p) y ↔
      ∃ x, inside p x ∧ inside (s.x0, s.x1) x ∧ s.value x = y := by
  let l := max p.1 s.x0
  let u := min p.2 s.x1
  have clip (x : ℝ) : ((l : ℝ) ≤ x ∧ x ≤ (u : ℝ)) ↔
      inside p x ∧ inside (s.x0, s.x1) x := by
    simp only [l, u, inside, Rat.cast_min, Rat.cast_max, max_le_iff, le_min_iff]
    tauto
  change optionalInside (if l ≤ u then some (min (valueAt s l) (valueAt s u),
    max (valueAt s l) (valueAt s u)) else none) y ↔ _
  by_cases valid : l ≤ u
  · rw [if_pos valid]
    have ordered : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast valid
    have mapped : inside (min (valueAt s l) (valueAt s u), max (valueAt s l) (valueAt s u)) y ↔
        ∃ x : ℝ, ((l : ℝ) ≤ x ∧ x ≤ (u : ℝ)) ∧ s.value x = y := by
      simpa only [inside, Rat.cast_min, Rat.cast_max, cast_valueAt] using affine_range s l u y ordered
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := mapped.mp hy
      exact ⟨x, ((clip x).mp hx).1, ((clip x).mp hx).2, hxy⟩
    · rintro ⟨x, hb, hs, hxy⟩
      exact mapped.mpr ⟨x, (clip x).mpr ⟨hb, hs⟩, hxy⟩
  · rw [if_neg valid]
    constructor
    · exact False.elim
    · rintro ⟨x, hb, hs, _⟩
      obtain ⟨low, high⟩ := (clip x).mpr ⟨hb, hs⟩
      exact valid (by exact_mod_cast low.trans high)

private def pieces (curve : List Segment) (inputs : List Band) : List Band :=
  curve.flatMap fun s => inputs.filterMap (imageSegment s)

def image (curve : List Segment) (inputs : List Band) : List Band :=
  AffineProjection.normalize (pieces curve inputs)

/-- Extremal output errors in the registered sensor coordinate. -/
def prediction (curve : List Segment) (inputs : List Band) (radius : ℚ) : List Band :=
  AffineProjection.normalize ((pieces curve inputs).map fun p => widen p radius)

theorem covers_iff (x : ℝ) (ps : List Band) :
    AffineProjection.covers x ps ↔ ProxyCalibration.covers ps x := by
  induction ps with
  | nil => simp [AffineProjection.covers, ProxyCalibration.covers]
  | cons p ps ih =>
    rw [AffineProjection.covers, ih]
    constructor
    · rintro (hx | ⟨q, hq, hx⟩)
      · exact ⟨p, by simp, hx⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hx⟩
    · rintro ⟨q, hq, hx⟩
      rcases List.mem_cons.mp hq with eq | tail
      · subst q
        exact Or.inl hx
      · exact Or.inr ⟨q, tail, hx⟩

private theorem pieces_iff (curve : List Segment) (inputs : List Band) (y : ℝ) :
    ProxyCalibration.covers (pieces curve inputs) y ↔
      ∃ x, AffineProjection.covers x inputs ∧ ∃ s ∈ curve, inside (s.x0,s.x1) x ∧ s.value x = y := by
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp member
    obtain ⟨x, hx, hdom, hval⟩ := (image_segment_iff s b y).mp (by simpa only [eq, optionalInside] using hy)
    exact ⟨x, (covers_iff _ _).mpr ⟨b, hb, hx⟩, s, hs, hdom, hval⟩
  · rintro ⟨x, hx, s, hs, hdom, hval⟩
    obtain ⟨b, hb, hx⟩ := (covers_iff x inputs).mp hx
    have mapped := (image_segment_iff s b y).mpr ⟨x, hx, hdom, hval⟩
    cases eq : imageSegment s b with
    | none => simp only [eq, optionalInside] at mapped
    | some p =>
      exact ⟨p, List.mem_flatMap.mpr ⟨s, hs, List.mem_filterMap.mpr ⟨b, hb, eq⟩⟩,
        by simpa only [eq, optionalInside] using mapped⟩

theorem image_iff (curve : List Segment) (inputs : List Band) (y : ℝ) :
    AffineProjection.covers y (image curve inputs) ↔
      ∃ x, AffineProjection.covers x inputs ∧ ∃ s ∈ curve, inside (s.x0,s.x1) x ∧ s.value x = y := by
  rw [image, AffineProjection.covers_normalize, covers_iff]
  exact pieces_iff curve inputs y

private theorem piece_ordered {curve inputs p} (h : p ∈ pieces curve inputs) : p.1 ≤ p.2 := by
  obtain ⟨s, _, member⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, eq⟩ := List.mem_filterMap.mp member
  simp only [imageSegment] at eq
  split at eq
  · cases eq
    exact (min_le_left _ _).trans (le_max_left _ _)
  · contradiction

theorem widen_iff (p : Band) (radius : ℚ) (hp : p.1 ≤ p.2) (hr : 0 ≤ radius) (y : ℝ) :
    inside (widen p radius) y ↔ ∃ z, inside p z ∧ |y - z| ≤ (radius : ℝ) := by
  have ordered : (p.1 : ℝ) ≤ p.2 := by exact_mod_cast hp
  have positive : (0 : ℝ) ≤ radius := by exact_mod_cast hr
  simp only [widen, inside, Rat.cast_sub, Rat.cast_add]
  constructor
  · rintro ⟨low, high⟩
    by_cases hl : y < (p.1 : ℝ)
    · exact ⟨p.1, ⟨le_rfl, ordered⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    by_cases hu : (p.2 : ℝ) < y
    · exact ⟨p.2, ⟨ordered, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨y, ⟨le_of_not_gt hl, le_of_not_gt hu⟩, by simpa using positive⟩
  · rintro ⟨z, ⟨low, high⟩, bound⟩
    obtain ⟨a,b⟩ := abs_le.mp bound
    exact ⟨by linarith, by linarith⟩

theorem prediction_iff (curve : List Segment) (inputs : List Band) (radius : ℚ)
    (hr : 0 ≤ radius) (y : ℝ) :
    AffineProjection.covers y (prediction curve inputs radius) ↔
      ∃ x, AffineProjection.covers x inputs ∧ ∃ s ∈ curve,
        inside (s.x0,s.x1) x ∧ |y - s.value x| ≤ (radius : ℝ) := by
  rw [prediction, AffineProjection.covers_normalize, covers_iff]
  constructor
  · rintro ⟨q, hq, hy⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨z, hz, bound⟩ := (widen_iff p radius (piece_ordered hp) hr y).mp hy
    obtain ⟨x, hx, s, hs, hdom, hval⟩ := (pieces_iff curve inputs z).mp ⟨p, hp, hz⟩
    exact ⟨x, hx, s, hs, hdom, by simpa only [hval] using bound⟩
  · rintro ⟨x, hx, s, hs, hdom, bound⟩
    obtain ⟨p, hp, hz⟩ := (pieces_iff curve inputs (s.value x)).mpr ⟨x, hx, s, hs, hdom, rfl⟩
    exact ⟨widen p radius, List.mem_map.mpr ⟨p, hp, rfl⟩,
      (widen_iff p radius (piece_ordered hp) hr y).mpr ⟨s.value x, hz, bound⟩⟩

/-- Any compatible physical state inside an input enclosure has every allowed
future reading in the predicted set. This direction also holds for outer inputs. -/
theorem future_reading_mem {curve : List Segment} {inputs : List Band} {radius : ℚ}
    {x y : ℝ} {s : Segment} (hr : 0 ≤ radius)
    (hx : AffineProjection.covers x inputs) (hs : s ∈ curve)
    (hd : inside (s.x0,s.x1) x) (he : |y - s.value x| ≤ (radius : ℝ)) :
    AffineProjection.covers y (prediction curve inputs radius) :=
  (prediction_iff curve inputs radius hr y).mpr ⟨x, hx, s, hs, hd, he⟩

#print axioms image_segment_iff
#print axioms image_iff
#print axioms prediction_iff
#print axioms future_reading_mem
end SciCert.UQ.ProxyPrediction
