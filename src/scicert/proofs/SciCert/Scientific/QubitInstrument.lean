import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-! Exact Bloch-coordinate semantics for ideal single-qubit projective measurement. -/
namespace SciCert.Qubit

structure BlochVector where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

def BlochVector.dot (u v : BlochVector) : ℚ :=
  u.x * v.x + u.y * v.y + u.z * v.z

def BlochVector.normSq (u : BlochVector) : ℚ := u.dot u

def BlochVector.scale (k : ℚ) (u : BlochVector) : BlochVector :=
  ⟨k * u.x, k * u.y, k * u.z⟩

def BlochVector.Valid (u : BlochVector) : Prop := u.normSq ≤ 1

def BlochVector.UnitAxis (u : BlochVector) : Prop := u.normSq = 1

structure HermitianEntries where
  diagonal00 : ℚ
  diagonal11 : ℚ
  real01 : ℚ
  imag01 : ℚ
  deriving DecidableEq

def HermitianEntries.trace (m : HermitianEntries) : ℚ := m.diagonal00 + m.diagonal11

def HermitianEntries.determinant (m : HermitianEntries) : ℚ :=
  m.diagonal00 * m.diagonal11 - m.real01 ^ 2 - m.imag01 ^ 2

def HermitianEntries.NonnegativePrincipalMinors (m : HermitianEntries) : Prop :=
  0 ≤ m.diagonal00 ∧ 0 ≤ m.diagonal11 ∧ 0 ≤ m.determinant

def toDensity (u : BlochVector) : HermitianEntries :=
  ⟨(1 + u.z) / 2, (1 - u.z) / 2, u.x / 2, -u.y / 2⟩

def ofDensity (m : HermitianEntries) : BlochVector :=
  ⟨2 * m.real01, -2 * m.imag01, m.diagonal00 - m.diagonal11⟩

theorem density_trace (u : BlochVector) : (toDensity u).trace = 1 := by
  unfold toDensity HermitianEntries.trace
  ring

theorem density_roundtrip (u : BlochVector) : ofDensity (toDensity u) = u := by
  rcases u with ⟨x, y, z⟩
  simp only [toDensity, ofDensity, BlochVector.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem normalized_entries_roundtrip (m : HermitianEntries) (h : m.trace = 1) :
    toDensity (ofDensity m) = m := by
  rcases m with ⟨a, b, r, i⟩
  change a + b = 1 at h
  simp only [toDensity, ofDensity, HermitianEntries.mk.injEq]
  exact ⟨by linarith, by linarith, by ring, by ring⟩

theorem density_principal_minors_iff (u : BlochVector) :
    (toDensity u).NonnegativePrincipalMinors ↔ u.Valid := by
  rcases u with ⟨x, y, z⟩
  simp only [HermitianEntries.NonnegativePrincipalMinors, HermitianEntries.determinant,
    toDensity, BlochVector.Valid, BlochVector.normSq, BlochVector.dot]
  constructor
  · rintro ⟨_, _, h⟩
    nlinarith
  · intro h
    have hz : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have lo : -1 ≤ z := by nlinarith [sq_nonneg (z + 1)]
    have hi : z ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
    exact ⟨by linarith, by linarith, by nlinarith⟩

theorem normSq_scale (u : BlochVector) (k : ℚ) : (u.scale k).normSq = k ^ 2 * u.normSq := by
  simp only [BlochVector.normSq, BlochVector.dot, BlochVector.scale]
  ring

theorem dot_bounds (u axis : BlochVector) (hu : u.Valid) (ha : axis.UnitAxis) :
    -1 ≤ axis.dot u ∧ axis.dot u ≤ 1 := by
  rcases u with ⟨x, y, z⟩
  rcases axis with ⟨a, b, c⟩
  simp only [BlochVector.Valid, BlochVector.UnitAxis, BlochVector.normSq, BlochVector.dot] at *
  constructor
  · nlinarith [sq_nonneg (x + a), sq_nonneg (y + b), sq_nonneg (z + c)]
  · nlinarith [sq_nonneg (x - a), sq_nonneg (y - b), sq_nonneg (z - c)]

def plusProbability (u axis : BlochVector) : ℚ := (1 + axis.dot u) / 2

def minusProbability (u axis : BlochVector) : ℚ := 1 - plusProbability u axis

-- The real trace of the product of two Hermitian 2-by-2 matrices.
def HermitianEntries.traceProduct (a b : HermitianEntries) : ℚ :=
  a.diagonal00 * b.diagonal00 + a.diagonal11 * b.diagonal11 +
    2 * (a.real01 * b.real01 + a.imag01 * b.imag01)

theorem plus_born_weight (u axis : BlochVector) :
    (toDensity axis).traceProduct (toDensity u) = plusProbability u axis := by
  simp only [HermitianEntries.traceProduct, toDensity, plusProbability, BlochVector.dot]
  ring

theorem minus_born_weight (u axis : BlochVector) :
    (toDensity (axis.scale (-1))).traceProduct (toDensity u) = minusProbability u axis := by
  simp only [HermitianEntries.traceProduct, toDensity, plusProbability, minusProbability,
    BlochVector.scale, BlochVector.dot]
  ring

theorem axis_projector_determinant (axis : BlochVector) (ha : axis.UnitAxis) :
    (toDensity axis).determinant = 0 := by
  unfold BlochVector.UnitAxis BlochVector.normSq BlochVector.dot at ha
  simp only [HermitianEntries.determinant, toDensity]
  linear_combination -ha / 4

def conditionalState (plus : Bool) (u axis : BlochVector) : Option BlochVector :=
  if plus then
    if plusProbability u axis = 0 then none else some axis
  else
    if minusProbability u axis = 0 then none else some (axis.scale (-1))

def unconditionalState (u axis : BlochVector) : BlochVector := axis.scale (axis.dot u)

theorem probability_law (u axis : BlochVector) (hu : u.Valid) (ha : axis.UnitAxis) :
    0 ≤ plusProbability u axis ∧ 0 ≤ minusProbability u axis ∧
      plusProbability u axis + minusProbability u axis = 1 := by
  obtain ⟨lo, hi⟩ := dot_bounds u axis hu ha
  unfold minusProbability plusProbability
  exact ⟨by linarith, by linarith, by ring⟩

theorem conditional_valid (plus : Bool) (u axis state : BlochVector) (ha : axis.UnitAxis)
    (h : conditionalState plus u axis = some state) : state.Valid := by
  cases plus <;> simp only [conditionalState, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    split at h
    · contradiction
    · cases h
      unfold BlochVector.Valid
      unfold BlochVector.UnitAxis at ha
      first | rw [normSq_scale, ha]; norm_num | rw [ha]

theorem unconditional_valid (u axis : BlochVector) (hu : u.Valid) (ha : axis.UnitAxis) :
    (unconditionalState u axis).Valid := by
  obtain ⟨lo, hi⟩ := dot_bounds u axis hu ha
  unfold BlochVector.Valid unconditionalState
  unfold BlochVector.UnitAxis at ha
  rw [normSq_scale, ha, mul_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + axis.dot u by linarith)]

def BlochVector.add (u v : BlochVector) : BlochVector :=
  ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

theorem unconditional_is_mixture (u axis : BlochVector) :
    unconditionalState u axis =
      (axis.scale (plusProbability u axis)).add
        ((axis.scale (-1)).scale (minusProbability u axis)) := by
  simp only [unconditionalState, BlochVector.add, BlochVector.scale, BlochVector.mk.injEq,
    minusProbability, plusProbability]
  exact ⟨by ring, by ring, by ring⟩

-- Orthogonality preserves positivity. The host additionally checks determinant +1
-- to restrict transformations to active rotations.
theorem orthogonal_transform_norm (u a b c : BlochVector)
    (ha : a.UnitAxis) (hb : b.UnitAxis) (hc : c.UnitAxis)
    (hab : a.dot b = 0) (hac : a.dot c = 0) (hbc : b.dot c = 0) :
    (((a.scale u.x).add (b.scale u.y)).add (c.scale u.z)).normSq = u.normSq := by
  simp only [BlochVector.UnitAxis, BlochVector.normSq, BlochVector.dot] at ha hb hc hab hac hbc
  simp only [BlochVector.add, BlochVector.scale, BlochVector.normSq, BlochVector.dot]
  linear_combination u.x ^ 2 * ha + u.y ^ 2 * hb + u.z ^ 2 * hc +
    2 * u.x * u.y * hab + 2 * u.x * u.z * hac + 2 * u.y * u.z * hbc

def zAxis : BlochVector := ⟨0, 0, 1⟩
def xAxis : BlochVector := ⟨1, 0, 0⟩

theorem repeated_z : plusProbability (unconditionalState zAxis zAxis) zAxis = 1 := by
  norm_num [plusProbability, unconditionalState, BlochVector.dot, BlochVector.scale, zAxis]

theorem z_x_z :
    plusProbability (unconditionalState (unconditionalState zAxis zAxis) xAxis) zAxis =
      1 / 2 := by
  norm_num [plusProbability, unconditionalState, BlochVector.dot, BlochVector.scale, xAxis, zAxis]

theorem impossible_z_minus : conditionalState false zAxis zAxis = none := by
  norm_num [conditionalState, minusProbability, plusProbability, BlochVector.dot, zAxis]

#print axioms density_trace
#print axioms density_roundtrip
#print axioms normalized_entries_roundtrip
#print axioms density_principal_minors_iff
#print axioms plus_born_weight
#print axioms minus_born_weight
#print axioms axis_projector_determinant
#print axioms probability_law
#print axioms conditional_valid
#print axioms unconditional_valid
#print axioms unconditional_is_mixture
#print axioms orthogonal_transform_norm
#print axioms repeated_z
#print axioms z_x_z
#print axioms impossible_z_minus

end SciCert.Qubit
