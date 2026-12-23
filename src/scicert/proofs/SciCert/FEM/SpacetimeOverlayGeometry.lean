import SciCert.FEM.SpacetimeOverlaySource
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The oriented rational planes have a real interpretation in the original
spatial coordinates and physical time. -/
namespace SciCert.FEM.SpacetimeOverlayGeometry

open SciCert.FEM.SpacetimeOverlay
open scoped BigOperators

noncomputable section

abbrev Position := Fin 3 → ℝ

def position (p : Point) : Position := ![(p.x : ℝ), (p.y : ℝ), (p.t : ℝ)]

theorem position_injective : Function.Injective position := by
  intro p q equal
  have sameX := congrFun equal (0 : Fin 3)
  have sameY := congrFun equal (1 : Fin 3)
  have sameT := congrFun equal (2 : Fin 3)
  change (p.x : ℝ) = (q.x : ℝ) at sameX
  change (p.y : ℝ) = (q.y : ℝ) at sameY
  change (p.t : ℝ) = (q.t : ℝ) at sameT
  cases p
  cases q
  simp only [Point.mk.injEq]
  exact ⟨by exact_mod_cast sameX, by exact_mod_cast sameY, by exact_mod_cast sameT⟩

theorem position_zero : position ⟨0, 0, 0⟩ = (0 : Position) := by
  funext i
  fin_cases i <;> simp [position, Matrix.cons_val_two]

def realDot (u v : Position) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def realCross (u v : Position) : Position :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private def determinant (u v w : Position) : ℝ := realDot u (realCross v w)

private theorem position_sub (a b : Point) : position (sub a b) = position a - position b := by
  funext i
  fin_cases i <;> simp [position, sub, Pi.sub_apply, Matrix.cons_val_two]

private theorem position_add (a b : Point) : position (add a b) = position a + position b := by
  funext i
  fin_cases i <;> simp [position, add, Pi.add_apply, Matrix.cons_val_two]

private theorem position_scale (k : ℚ) (a : Point) : position (scale k a) = (k : ℝ) • position a := by
  funext i
  fin_cases i <;> simp [position, scale, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]

theorem position_affine_mix (a b : Point) (t : ℚ) :
    position (add (scale (1 - t) a) (scale t b)) = (1 - (t : ℝ)) • position a + (t : ℝ) • position b := by
  simp only [position_add, position_scale, Rat.cast_sub, Rat.cast_one]

private theorem position_fold_add (vertices : List Point) (initial : Point) :
    position (vertices.foldl add initial) = position initial + (vertices.map position).sum := by
  induction vertices generalizing initial with
  | nil => simp
  | cons point rest ih =>
    simp only [List.foldl_cons, ih, position_add, List.map_cons, List.sum_cons, add_assoc]

theorem position_vertexMean (vertices : List Point) :
    position (vertexMean vertices) = (1 / (vertices.length : ℝ)) • (vertices.map position).sum := by
  simp [vertexMean, position_scale, position_fold_add, position_zero]

theorem vertexMean_mem_convex {region : Set Position} (convex : Convex ℝ region) (vertices : List Point)
    (nonempty : 0 < vertices.length) (inside : ∀ p ∈ vertices, position p ∈ region) :
    position (vertexMean vertices) ∈ region := by
  have positive : 0 < (vertices.length : ℝ) := by exact_mod_cast nonempty
  have weightsSum : (∑ _i : Fin vertices.length, (1 / (vertices.length : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
      one_div_mul_cancel positive.ne']
  rw [position_vertexMean, ← Fin.sum_univ_fun_getElem vertices position, Finset.smul_sum]
  exact convex.sum_mem
    (fun _ _ => div_nonneg zero_le_one positive.le) weightsSum
    (fun i _ => inside _ (List.getElem_mem i.isLt))

private theorem position_cross (a b : Point) : position (cross a b) = realCross (position a) (position b) := by
  funext i
  fin_cases i <;> simp [position, cross, realCross, Matrix.cons_val_two]

theorem cast_dot (a b : Point) : (dot a b : ℝ) = realDot (position a) (position b) := by
  simp [dot, realDot, position, Matrix.cons_val_two]

def halfspace (plane : Plane) : Set Position :=
  {p | realDot (position plane.normal) p ≤ (plane.offset : ℝ)}

theorem halfspace_closed (plane : Plane) : IsClosed (halfspace plane) := by
  apply isClosed_le _ continuous_const
  let n := position plane.normal
  exact (((continuous_const (y := n 0)).mul (continuous_apply 0)).add
    ((continuous_const (y := n 1)).mul (continuous_apply 1))).add
    ((continuous_const (y := n 2)).mul (continuous_apply 2))

theorem halfspace_convex (plane : Plane) : Convex ℝ (halfspace plane) := by
  rw [convex_iff_add_mem]
  intro x insideX y insideY u v hu hv total
  let normal := position plane.normal
  change realDot normal x ≤ (plane.offset : ℝ) at insideX
  change realDot normal y ≤ (plane.offset : ℝ) at insideY
  change realDot normal (u • x + v • y) ≤ (plane.offset : ℝ)
  have evaluation : realDot normal (u • x + v • y) = u * realDot normal x + v * realDot normal y := by
    simp only [realDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [evaluation]
  calc
    _ ≤ u * (plane.offset : ℝ) + v * (plane.offset : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left insideX hu) (mul_le_mul_of_nonneg_left insideY hv)
    _ = _ := by rw [← add_mul, total, one_mul]

def regionOfPlanes (planes : List Plane) : Set Position :=
  ⋂ plane : {plane // plane ∈ planes}, halfspace plane.val

theorem mem_regionOfPlanes {planes : List Plane} {p : Position} :
    p ∈ regionOfPlanes planes ↔ ∀ plane ∈ planes, p ∈ halfspace plane := by
  simp [regionOfPlanes]

theorem regionOfPlanes_convex (planes : List Plane) : Convex ℝ (regionOfPlanes planes) :=
  convex_iInter fun row => halfspace_convex row.val

theorem regionOfPlanes_append (left right : List Plane) :
    regionOfPlanes (left ++ right) = regionOfPlanes left ∩ regionOfPlanes right := by
  ext p
  simp only [Set.mem_inter_iff, mem_regionOfPlanes]
  exact ⟨fun both => ⟨fun row h => both row (List.mem_append.mpr (.inl h)),
    fun row h => both row (List.mem_append.mpr (.inr h))⟩,
    fun sides row h => (List.mem_append.mp h).elim (sides.1 row) (sides.2 row)⟩

def tetrahedronRegion (tetrahedron : Tetrahedron) : Set Position :=
  regionOfPlanes tetrahedron.planes

theorem mem_tetrahedronRegion {tetrahedron : Tetrahedron} {p : Position} :
    p ∈ tetrahedronRegion tetrahedron ↔ ∀ plane ∈ tetrahedron.planes, p ∈ halfspace plane :=
  mem_regionOfPlanes

theorem regionOfPlanes_closed (planes : List Plane) : IsClosed (regionOfPlanes planes) :=
  isClosed_iInter fun plane => halfspace_closed plane.val

theorem tetrahedronRegion_closed (tetrahedron : Tetrahedron) : IsClosed (tetrahedronRegion tetrahedron) :=
  regionOfPlanes_closed tetrahedron.planes

def combination (a b c d : Position) (u v w z : ℝ) : Position :=
  u • a + v • b + w • c + z • d

/-- Real points on the closed simplex, including points on its faces. -/
def simplexRegion (a b c d : Point) : Set Position :=
  {p | ∃ u v w z : ℝ, u + v + w + z = 1 ∧
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧ p = combination (position a) (position b) (position c) (position d) u v w z}

theorem simplexRegion_subset_convex {region : Set Position} (convex : Convex ℝ region) {a b c d : Point}
    (first : position a ∈ region) (second : position b ∈ region)
    (third : position c ∈ region) (fourth : position d ∈ region) :
    simplexRegion a b c d ⊆ region := by
  rintro p ⟨u, v, w, z, total, hu, hv, hw, hz, rfl⟩
  let coefficients : Fin 4 → ℝ := ![u, v, w, z]
  let vertices : Fin 4 → Position := ![position a, position b, position c, position d]
  have positive : ∀ i : Fin 4, 0 ≤ coefficients i := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
    · exact hz
  have contained : ∀ i : Fin 4, vertices i ∈ region := by
    intro i
    fin_cases i
    · exact first
    · exact second
    · exact third
    · exact fourth
  have combined := convex.sum_mem (t := Finset.univ) (w := coefficients) (z := vertices)
    (fun i _ => positive i)
    (by simpa [coefficients, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, add_assoc] using total)
    (fun i _ => contained i)
  simpa [coefficients, vertices, combination, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three, add_assoc] using combined

set_option maxHeartbeats 800000 in
private theorem affine_coordinates (a b c d p : Position)
    (nonzero : determinant (a - d) (b - d) (c - d) ≠ 0) :
    ∃ u v w z : ℝ, u + v + w + z = 1 ∧ p = combination a b c d u v w z := by
  let den := determinant (a - d) (b - d) (c - d)
  let u := determinant (p - d) (b - d) (c - d) / den
  let v := determinant (a - d) (p - d) (c - d) / den
  let w := determinant (a - d) (b - d) (p - d) / den
  have den_ne : den ≠ 0 := nonzero
  have displacement : p - d = u • (a - d) + v • (b - d) + w • (c - d) := by
    funext i
    fin_cases i <;>
      simp only [u, v, w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      field_simp [den_ne] <;>
      simp [den, determinant, realDot, realCross, Pi.sub_apply, Matrix.cons_val_two] <;> ring
  refine ⟨u, v, w, 1 - u - v - w, by ring, ?_⟩
  funext i
  have coordinate := congrFun displacement i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at coordinate
  simp only [combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination coordinate

private theorem through_face {normal start : Point} {p : Position} :
    p ∈ halfspace ⟨normal, dot normal start⟩ ↔ realDot (position normal) (p - position start) ≤ 0 := by
  have difference : realDot (position normal) (p - position start) =
      realDot (position normal) p - realDot (position normal) (position start) := by
    simp only [realDot, Pi.sub_apply]
    ring
  rw [difference, sub_nonpos]
  simp only [halfspace, Set.mem_setOf_eq, cast_dot]

private def faceNormal (a b c : Point) : Point := cross (sub b a) (sub c a)

private def faceHeight (a b c opposite : Point) : ℝ :=
  realDot (position (faceNormal a b c)) (position opposite - position a)

private theorem faceNormal_real (a b c : Point) :
    position (faceNormal a b c) = realCross (position b - position a) (position c - position a) := by
  simp only [faceNormal, position_cross, position_sub]

private theorem boundary_iff (a b c opposite : Point) {u v w z : ℝ}
    (total : u + v + w + z = 1) (nonflat : faceHeight a b c opposite ≠ 0) :
    combination (position a) (position b) (position c) (position opposite) u v w z ∈
      halfspace (boundary a b c opposite) ↔ 0 ≤ z := by
  let p := combination (position a) (position b) (position c) (position opposite) u v w z
  let normal := faceNormal a b c
  have difference : p - position a = v • (position b - position a) +
      w • (position c - position a) + z • (position opposite - position a) := by
    funext i
    simp only [p, combination, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (position a i) * total
  have evaluation : realDot (position normal) (p - position a) = z * faceHeight a b c opposite := by
    rw [difference]
    simp [normal, faceHeight, faceNormal_real, realDot, realCross,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two] <;> ring
  let height := dot normal (sub opposite a)
  have heightCast : (height : ℝ) = faceHeight a b c opposite := by
    simp only [height, faceHeight, normal, cast_dot, position_sub]
  change p ∈ halfspace ⟨(if 0 < height then scale (-1) normal else normal),
    dot (if 0 < height then scale (-1) normal else normal) a⟩ ↔ 0 ≤ z
  by_cases positive : 0 < height
  · have realPositive : 0 < faceHeight a b c opposite := by
      rw [← heightCast]
      exact_mod_cast positive
    have reverseNormal : realDot (position (scale (-1) normal)) (p - position a) =
        -realDot (position normal) (p - position a) := by
      rw [position_scale]
      simp [realDot, Pi.smul_apply, smul_eq_mul] <;> ring
    rw [if_pos positive, through_face, reverseNormal, evaluation, neg_nonpos]
    exact mul_nonneg_iff_of_pos_right realPositive
  · have realNonpos : faceHeight a b c opposite ≤ 0 := by
      rw [← heightCast]
      exact_mod_cast le_of_not_gt positive
    have realNegative := lt_of_le_of_ne realNonpos nonflat
    rw [if_neg positive, through_face, evaluation]
    constructor
    · intro bound
      by_contra! negativeWeight
      exact (not_lt_of_ge bound) (mul_pos_of_neg_of_neg negativeWeight realNegative)
    · intro nonnegativeWeight
      exact mul_nonpos_of_nonneg_of_nonpos nonnegativeWeight realNonpos

set_option maxHeartbeats 800000 in
private theorem face_heights (a b c d : Point) :
    let det := determinant (position a - position d) (position b - position d) (position c - position d)
    faceHeight b c d a = det ∧ faceHeight a c d b = -det ∧
      faceHeight a b d c = det ∧ faceHeight a b c d = -det := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [faceHeight, faceNormal_real, determinant, realDot, realCross, Pi.sub_apply, Matrix.cons_val_two] <;> ring

private theorem face_conditions (a b c d : Point) {u v w z : ℝ} (total : u + v + w + z = 1)
    (nonzero : determinant (position a - position d) (position b - position d) (position c - position d) ≠ 0) :
    (∀ plane ∈ boundaries a b c d,
      combination (position a) (position b) (position c) (position d) u v w z ∈ halfspace plane) ↔
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z := by
  obtain ⟨heightA, heightB, heightC, heightD⟩ := face_heights a b c d
  have first := boundary_iff b c d a (u := v) (v := w) (w := z) (z := u)
    (by linarith only [total]) (by simpa only [heightA] using nonzero)
  have second := boundary_iff a c d b (u := u) (v := w) (w := z) (z := v)
    (by linarith only [total]) (by simpa only [heightB, neg_ne_zero] using nonzero)
  have third := boundary_iff a b d c (u := u) (v := v) (w := z) (z := w)
    (by linarith only [total]) (by simpa only [heightC] using nonzero)
  have fourth := boundary_iff a b c d total (by simpa only [heightD, neg_ne_zero] using nonzero)
  have reorderA : combination (position b) (position c) (position d) (position a) v w z u =
      combination (position a) (position b) (position c) (position d) u v w z := by
    simp only [combination, add_comm, add_left_comm, add_assoc]
  have reorderB : combination (position a) (position c) (position d) (position b) u w z v =
      combination (position a) (position b) (position c) (position d) u v w z := by
    simp only [combination, add_comm, add_left_comm, add_assoc]
  have reorderC : combination (position a) (position b) (position d) (position c) u v z w =
      combination (position a) (position b) (position c) (position d) u v w z := by
    simp only [combination, add_comm, add_left_comm, add_assoc]
  rw [reorderA] at first
  rw [reorderB] at second
  rw [reorderC] at third
  simp only [boundaries, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    first, second, third, fourth]

private theorem simplex_det_nonzero {a b c d : Point} (positive : 0 < simplexVolume a b c d) :
    determinant (position a - position d) (position b - position d) (position c - position d) ≠ 0 := by
  have volume : (0 : ℝ) < (simplexVolume a b c d : ℝ) := by exact_mod_cast positive
  have castVolume : (simplexVolume a b c d : ℝ) =
      |determinant (position a - position d) (position b - position d) (position c - position d)| / 6 := by
    simp [simplexVolume, cast_dot, position_cross, position_sub, determinant]
  intro zero
  rw [castVolume, zero, abs_zero, zero_div] at volume
  exact (lt_irrefl 0) volume

private theorem boundary_normal_nonzero {a b c opposite : Point} (nonzeroHeight : faceHeight a b c opposite ≠ 0) :
    position (boundary a b c opposite).normal ≠ 0 := by
  let normal := faceNormal a b c
  have normalNonzero : position normal ≠ 0 := by
    intro zero
    apply nonzeroHeight
    change realDot (position normal) (position opposite - position a) = 0
    simp [zero, realDot]
  intro zero
  change position (if 0 < dot normal (sub opposite a) then scale (-1) normal else normal) = 0 at zero
  split at zero
  · rw [position_scale] at zero
    have negated : -position normal = 0 := by simpa only [Rat.cast_neg, Rat.cast_one, neg_one_smul] using zero
    exact normalNonzero (neg_eq_zero.mp negated)
  · exact normalNonzero zero

theorem tetrahedron_planes_nonzero {a b c d : Point} {tetrahedron : Tetrahedron}
    (accepted : tetrahedron? a b c d = some tetrahedron) :
    ∀ plane ∈ tetrahedron.planes, position plane.normal ≠ 0 := by
  by_cases positive : 0 < simplexVolume a b c d
  · have planes : tetrahedron.planes = boundaries a b c d := by
      simp [tetrahedron?, guard, positive] at accepted
      subst tetrahedron
      rfl
    have det := simplex_det_nonzero positive
    obtain ⟨heightA, heightB, heightC, heightD⟩ := face_heights a b c d
    intro plane listed
    simp only [planes, boundaries, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl
    · exact boundary_normal_nonzero (by simpa only [heightA] using det)
    · exact boundary_normal_nonzero (by simpa only [heightB, neg_ne_zero] using det)
    · exact boundary_normal_nonzero (by simpa only [heightC] using det)
    · exact boundary_normal_nonzero (by simpa only [heightD, neg_ne_zero] using det)
  · simp [tetrahedron?, guard, positive] at accepted

/-- The real region represented by an accepted tetrahedron is precisely the
barycentric simplex on the four input vertices. -/
theorem tetrahedron_region_of_accept {a b c d : Point} {tetrahedron : Tetrahedron}
    (accepted : tetrahedron? a b c d = some tetrahedron) :
    tetrahedronRegion tetrahedron = simplexRegion a b c d := by
  by_cases positive : 0 < simplexVolume a b c d
  · have planes : tetrahedron.planes = boundaries a b c d := by
      unfold tetrahedron? at accepted
      simp [guard, positive] at accepted
      subst tetrahedron
      rfl
    have nonzero := simplex_det_nonzero positive
    ext p
    rw [mem_tetrahedronRegion, planes]
    constructor
    · intro contained
      obtain ⟨u, v, w, z, total, reconstruction⟩ :=
        affine_coordinates (position a) (position b) (position c) (position d) p nonzero
      rw [reconstruction] at contained
      obtain ⟨first, second, third, fourth⟩ := (face_conditions a b c d total nonzero).mp contained
      exact ⟨u, v, w, z, total, first, second, third, fourth, reconstruction⟩
    · rintro ⟨u, v, w, z, total, first, second, third, fourth, rfl⟩
      exact (face_conditions a b c d total nonzero).mpr ⟨first, second, third, fourth⟩
  · simp [tetrahedron?, guard, positive] at accepted

/-- Resolve the region using exactly the four positions selected by the
original element record and its mesh's decoded vertex array. -/
theorem original_element_region {vertices : Array Point} {value : SciCert.Wire.Value}
    {element : Tetrahedron} {indices : List Nat}
    (accepted : SpacetimeOverlaySource.element? vertices value = some (element, indices)) :
    ∃ a b c d, SpacetimeOverlaySource.elementPoints? vertices value = some (indices, a, b, c, d) ∧
      tetrahedronRegion element = simplexRegion a b c d := by
  obtain ⟨a, b, c, d, points, built⟩ := SpacetimeOverlaySource.elementPoints_of_accept accepted
  exact ⟨a, b, c, d, points, tetrahedron_region_of_accept built⟩

end

#print axioms tetrahedronRegion_closed
#print axioms tetrahedron_region_of_accept
#print axioms tetrahedron_planes_nonzero
#print axioms original_element_region

end SciCert.FEM.SpacetimeOverlayGeometry
