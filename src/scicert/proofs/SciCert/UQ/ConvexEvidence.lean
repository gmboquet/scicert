import SciCert.UQ.CalibratedPosteriorBounds

/-! Finite mixtures with real prior coefficients and a possibly zero observational likelihood. -/
namespace SciCert.UQ.ConvexEvidence

open scoped BigOperators
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains)

structure Combination (n : Nat) where
  value : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ value i
  normalized : ∑ i, value i = 1

noncomputable section

def average {n} (p : Combination n) (f : Fin n → ℝ) : ℝ := ∑ i, p.value i * f i

def vertex {n} (i : Fin n) : Combination n where
  value j := if i = j then 1 else 0
  nonnegative j := by split <;> norm_num
  normalized := by simp

theorem at_vertex {n} (i : Fin n) (f : Fin n → ℝ) : average (vertex i) f = f i := by
  simp [average,vertex,ite_mul]

theorem positive_iff {n} (p : Combination n) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    0 < average p z ↔ ∃ i, 0 < p.value i ∧ 0 < z i := by
  constructor
  · intro positive
    by_contra absent
    have vanishes (i) : p.value i * z i = 0 := by
      by_cases hi : 0 < p.value i
      · have zero := le_antisymm (le_of_not_gt (fun h => absent ⟨i,hi,h⟩)) (hz i)
        rw [zero,mul_zero]
      · rw [le_antisymm (le_of_not_gt hi) (p.nonnegative i), zero_mul]
    simp [average,vanishes] at positive
  · rintro ⟨i,hi,pos⟩
    exact (mul_pos hi pos).trans_le (Finset.single_le_sum (fun j _ => mul_nonneg (p.nonnegative j) (hz j))
      (Finset.mem_univ i))

theorem average_contains {n} (p : Combination n) (z : Fin n → ℝ) (band : Band)
    (within : ∀ i, Contains band (z i)) : Contains band (average p z) := by
  constructor
  · calc
      (band.1 : ℝ) = (∑ i, p.value i) * (band.1 : ℝ) := by rw [p.normalized,one_mul]
      _ ≤ average p z := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (within i).1 (p.nonnegative i))
  · calc
      average p z ≤ ∑ i, p.value i * (band.2 : ℝ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (within i).2 (p.nonnegative i)
      _ = (band.2 : ℝ) := by rw [← Finset.sum_mul,p.normalized,one_mul]

/-- A generator with zero evidence has zero posterior weight, regardless of its prior weight. -/
def posteriorWeights {n} (p : Combination n) (z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) (positive : 0 < average p z) : Combination n where
  value i := p.value i * z i / average p z
  nonnegative i := div_nonneg (mul_nonneg (p.nonnegative i) (hz i)) positive.le
  normalized := by rw [← Finset.sum_div]; exact div_self positive.ne'

theorem ratio_average {n} (p : Combination n) (a z : Fin n → ℝ)
    (hz : ∀ i, 0 ≤ z i) (zero : ∀ i, z i = 0 → a i = 0) (positive : 0 < average p z) :
    average p a / average p z = average (posteriorWeights p z hz positive) (fun i => a i / z i) := by
  change (∑ i, p.value i * a i) / average p z = ∑ i, (p.value i * z i / average p z) * (a i / z i)
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : z i = 0
  · simp [h,zero i h]
  · field_simp [h,positive.ne'] <;> ring

theorem ratio_enclosed {n} (p : Combination n) (a z : Fin n → ℝ) (band : Band)
    (hz : ∀ i, 0 ≤ z i) (zero : ∀ i, z i = 0 → a i = 0)
    (within : ∀ i, 0 < z i → Contains band (a i / z i)) (positive : 0 < average p z) :
    Contains band (average p a / average p z) := by
  have entry (i) : (band.1 : ℝ) * z i ≤ a i ∧ a i ≤ (band.2 : ℝ) * z i := by
    by_cases hi : 0 < z i
    · exact ⟨(le_div_iff₀ hi).mp (within i hi).1,(div_le_iff₀ hi).mp (within i hi).2⟩
    · have empty := le_antisymm (le_of_not_gt hi) (hz i)
      simp [empty,zero i empty]
  constructor
  · apply (le_div_iff₀ positive).mpr
    unfold average
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (entry i).1 (p.nonnegative i)
  · apply (div_le_iff₀ positive).mpr
    unfold average
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (entry i).2 (p.nonnegative i)

/-- Reweight two registered generators before conditioning, allowing repeated vertices. -/
def blend {n} (i j : Fin n) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (unit : s+t=1) : Combination n where
  value k := s * (vertex i).value k + t * (vertex j).value k
  nonnegative k := add_nonneg (mul_nonneg hs ((vertex i).nonnegative k)) (mul_nonneg ht ((vertex j).nonnegative k))
  normalized := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    (vertex i).normalized,(vertex j).normalized,mul_one,mul_one,unit]

theorem blend_average {n} (i j : Fin n) (s t : ℝ) (hs ht unit) (f : Fin n → ℝ) :
    average (blend i j s t hs ht unit) f = s * f i + t * f j := by
  change (∑ k, (s * (vertex i).value k + t * (vertex j).value k) * f k) = _
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  change s * average (vertex i) f + t * average (vertex j) f = _
  rw [at_vertex,at_vertex]

/-- Every interior ratio is attainable even when the two likelihood normalizers differ.
The prior weights depend on the actual, common physical evidence. -/
theorem attain_between {n} (a z : Fin n → ℝ) (i j : Fin n) (zi : 0 < z i) (zj : 0 < z j)
    (x : ℝ) (lo : a i / z i ≤ x) (hi : x ≤ a j / z j) :
    ∃ p : Combination n, 0 < average p z ∧ average p a / average p z = x := by
  let l := a i / z i
  let u := a j / z j
  change l ≤ x at lo
  change x ≤ u at hi
  by_cases equal : l = u
  · exact ⟨vertex i,by simpa only [at_vertex] using zi,
      by rw [at_vertex,at_vertex]; exact le_antisymm lo (hi.trans (le_of_eq equal.symm))⟩
  have gap : 0 < u-l := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) equal)
  let A := (u-x) * z j
  let B := (x-l) * z i
  have ha : 0 ≤ A := mul_nonneg (sub_nonneg.mpr hi) zj.le
  have hb : 0 ≤ B := mul_nonneg (sub_nonneg.mpr lo) zi.le
  have denom : A * z i + B * z j = (u-l) * z i * z j := by dsimp [A,B]; ring
  have total : 0 < A * z i + B * z j := denom.symm ▸ mul_pos (mul_pos gap zi) zj
  have weights : 0 < A+B := by
    by_contra! missing
    have za : A=0 := by linarith
    have zb : B=0 := by linarith
    simp [za,zb] at total
  have norm : A/(A+B) + B/(A+B) = 1 := by rw [← add_div,div_self weights.ne']
  let p := blend i j (A/(A+B)) (B/(A+B)) (div_nonneg ha weights.le) (div_nonneg hb weights.le) norm
  have value (f : Fin n → ℝ) : average p f = (A * f i + B * f j) / (A+B) := by
    rw [show average p f = _ from blend_average i j _ _ _ _ _ f]
    ring
  have positive : 0 < average p z := (value z).symm ▸ div_pos total weights
  have ai : a i = l * z i := (div_mul_cancel₀ (a i) zi.ne').symm
  have aj : a j = u * z j := (div_mul_cancel₀ (a j) zj.ne').symm
  have mass : A * a i + B * a j = x * (A * z i + B * z j) := by
    rw [ai,aj]
    dsimp [A,B]
    ring
  have balance : average p a = x * average p z := by
    rw [value a,value z,mass]
    ring
  exact ⟨p,positive,by rw [balance]; field_simp [positive.ne']⟩

end
#print axioms positive_iff
#print axioms ratio_average
#print axioms ratio_enclosed
#print axioms attain_between
end SciCert.UQ.ConvexEvidence
