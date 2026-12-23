import Mathlib.Tactic

/-! Facet geometry used by the rational 2D/3D flux and stress checkers.
A raw facet normal depends on the face alone. Only its sign depends on the
cell apex. A barycentric gradient has an extra inverse-height factor and must
not be compared directly across two cells. This module proves the geometric
and trace algebra; it does not identify an entire mesh with a Sobolev domain. -/
namespace SciCert.Geometry.FacetConormal
open scoped BigOperators

abbrev Vector (d : Nat) := Fin d → ℝ

def dot {d : Nat} (u v : Vector d) : ℝ := ∑ i, u i * v i

def normal2 (a b : Vector 2) : Vector 2 := ![b 1-a 1, a 0-b 0]
def normal3 (a b c : Vector 3) : Vector 3 :=
  ![(b 1-a 1)*(c 2-a 2)-(b 2-a 2)*(c 1-a 1),
    (b 2-a 2)*(c 0-a 0)-(b 0-a 0)*(c 2-a 2),
    (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)]

noncomputable def orient {d : Nat} (normal : Vector d) (side : ℝ) : Vector d :=
  if 0 < side then -normal else normal

noncomputable def conormal {d : Nat} (normal base apex : Vector d) : Vector d :=
  orient normal (dot normal (apex-base))

theorem dot_scale_right {d : Nat} (u v : Vector d) (s : ℝ) :
    dot u (fun i => s*v i) = s*dot u v := by
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem dot_scale_left {d : Nat} (u v : Vector d) (s : ℝ) :
    dot (fun i => s*u i) v = s*dot u v := by
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem dot_neg_left {d : Nat} (u v : Vector d) : dot (-u) v = -dot u v := by
  simpa using dot_scale_left u v (-1)

theorem dot_neg_right {d : Nat} (u v : Vector d) : dot u (-v) = -dot u v := by
  simpa using dot_scale_right u v (-1)

theorem normal2_tangent (a b : Vector 2) : dot (normal2 a b) (b-a) = 0 := by
  simp [dot, normal2, Fin.sum_univ_succ]; ring

theorem normal3_first_tangent (a b c : Vector 3) : dot (normal3 a b c) (b-a) = 0 := by
  simp [dot, normal3, Fin.sum_univ_succ]; ring

theorem normal3_second_tangent (a b c : Vector 3) : dot (normal3 a b c) (c-a) = 0 := by
  simp [dot, normal3, Fin.sum_univ_succ]; ring

theorem normal2_length_squared (a b : Vector 2) :
    dot (normal2 a b) (normal2 a b) = dot (b-a) (b-a) := by
  simp [dot, normal2, Fin.sum_univ_succ]; ring

theorem normal3_length_squared (a b c : Vector 3) :
    dot (normal3 a b c) (normal3 a b c) =
    dot (b-a) (b-a) * dot (c-a) (c-a) - (dot (b-a) (c-a))^2 := by
  simp [dot, normal3, Fin.sum_univ_succ]; ring

theorem normal2_affine_face (a b : Vector 2) (s : ℝ) :
    dot (normal2 a b) ((fun i => a i+s*(b i-a i))-a) = 0 := by
  simp [dot, normal2, Fin.sum_univ_succ]; ring

theorem normal3_affine_face (a b c : Vector 3) (s t : ℝ) :
    dot (normal3 a b c) ((fun i => a i+s*(b i-a i)+t*(c i-a i))-a) = 0 := by
  simp [dot, normal3, Fin.sum_univ_succ]; ring

theorem outward {d : Nat} (normal base apex : Vector d)
    (off_face : dot normal (apex-base) ≠ 0) :
    dot (conormal normal base apex) (apex-base) < 0 := by
  unfold conormal orient
  split_ifs with positive
  · rw [dot_neg_left]; linarith
  · exact lt_of_le_of_ne (le_of_not_gt positive) off_face

theorem nonzero {d : Nat} (normal base apex : Vector d)
    (off_face : dot normal (apex-base) ≠ 0) : conormal normal base apex ≠ 0 := by
  intro zero
  have negative := outward normal base apex off_face
  rw [zero] at negative
  simpa [dot] using negative

theorem opposite_sides {d : Nat} (normal base left right : Vector d)
    (opposite : dot normal (left-base)*dot normal (right-base) < 0) :
    conormal normal base left = -conormal normal base right := by
  unfold conormal orient
  by_cases lp : 0 < dot normal (left-base)
  · have rn : ¬ 0 < dot normal (right-base) := by nlinarith
    simp [lp,rn]
  · have rp : 0 < dot normal (right-base) := by nlinarith
    simp [lp,rp]

theorem normalized_trace_zero_iff {d : Nat} (field normal : Vector d) (scale : ℝ)
    (nonzero_scale : scale ≠ 0) :
    dot field (fun i => normal i/scale) = 0 ↔ dot field normal = 0 := by
  have same : (fun i => normal i/scale) = (fun i => scale⁻¹*normal i) := by
    funext i; simp [div_eq_mul_inv,mul_comm]
  rw [same,dot_scale_right]
  exact mul_eq_zero.trans (or_iff_right (inv_ne_zero nonzero_scale))

theorem interior_trace_iff_jump {d : Nat} (left right normal : Vector d) :
    dot left normal + dot right (-normal) = 0 ↔ dot (left-right) normal = 0 := by
  have same : dot left normal + dot right (-normal) = dot (left-right) normal := by
    rw [dot_neg_right]
    change (∑ i, left i*normal i)-(∑ i, right i*normal i) = ∑ i, (left i-right i)*normal i
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  rw [same]

theorem traction_continuity_iff {d : Nat} (left right : Fin d → Vector d) (normal : Vector d) :
    (∀ row, dot (left row) normal + dot (right row) (-normal) = 0) ↔
    (∀ row, dot (left row-right row) normal = 0) := by
  simp only [interior_trace_iff_jump]

/-- Concrete shape-independent counterexample to comparing inverse-height normals. -/
theorem inverse_height_counterexample {d : Nat} (normal : Vector d)
    (nonzero_energy : dot normal normal ≠ 0) :
    dot normal (-normal) + dot (fun i => 2*normal i) (fun i => normal i/2) = 0 ∧
    dot normal (-normal) + dot (fun i => 2*normal i) normal ≠ 0 := by
  rw [dot_neg_right]
  have division : (fun i => normal i/2) = (fun i => (1/2 : ℝ)*normal i) := by
    funext i; ring
  rw [division,dot_scale_right]
  simp only [dot_scale_left]
  constructor
  · ring
  · intro zero
    apply nonzero_energy
    linarith

#print axioms dot_scale_right
#print axioms dot_scale_left
#print axioms dot_neg_left
#print axioms dot_neg_right
#print axioms normal2_tangent
#print axioms normal3_first_tangent
#print axioms normal3_second_tangent
#print axioms normal2_length_squared
#print axioms normal3_length_squared
#print axioms normal2_affine_face
#print axioms normal3_affine_face
#print axioms outward
#print axioms nonzero
#print axioms opposite_sides
#print axioms normalized_trace_zero_iff
#print axioms interior_trace_iff_jump
#print axioms traction_continuity_iff
#print axioms inverse_height_counterexample
end SciCert.Geometry.FacetConormal
