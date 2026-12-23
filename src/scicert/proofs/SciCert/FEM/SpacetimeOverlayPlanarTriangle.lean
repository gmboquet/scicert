import SciCert.FEM.SpacetimeOverlayFacetAngles

/-! The three directed half-plane tests are the signed barycentric
numerators. A zero numerator on an anchor ray removes the opposite
vertex from the combination. -/
namespace SciCert.FEM.SpacetimeOverlayPlanarTriangle

open Set
open scoped BigOperators
open SciCert.FEM.SpacetimeOverlayGeometry (Position)
open SciCert.FEM.SpacetimeOverlayFacetCoordinates (planarTurn planarTurn_swap_last)

noncomputable section

private theorem triangle_weights {anchor a b p : Position} (inside : p ∈ convexHull ℝ {anchor, a, b}) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s + t + u = 1 ∧ s • anchor + t • a + u • b = p := by
  rw [convexHull_insert (Set.insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left] at inside
  obtain ⟨q, edge, along⟩ := Set.mem_iUnion₂.mp inside
  obtain ⟨v, w, nonnegativeV, nonnegativeW, edgeTotal, rfl⟩ := edge
  obtain ⟨s, h, nonnegativeS, nonnegativeH, rayTotal, rfl⟩ := along
  refine ⟨s, h * v, h * w, nonnegativeS,
    mul_nonneg nonnegativeH nonnegativeV, mul_nonneg nonnegativeH nonnegativeW, ?_, ?_⟩
  · linear_combination h * edgeTotal + rayTotal
  · simp only [smul_add, smul_smul, add_assoc]

private theorem triangle_of_weights (anchor a b : Position) {s t u : ℝ}
    (nonnegativeS : 0 ≤ s) (nonnegativeT : 0 ≤ t) (nonnegativeU : 0 ≤ u) (total : s + t + u = 1) :
    s • anchor + t • a + u • b ∈ convexHull ℝ {anchor, a, b} := by
  let weights : Fin 3 → ℝ := ![s, t, u]
  let vertices : Fin 3 → Position := ![anchor, a, b]
  have inside : (∑ i : Fin 3, weights i • vertices i) ∈ convexHull ℝ {anchor, a, b} :=
    (convex_convexHull ℝ _).sum_mem
      (by intro i _; fin_cases i <;> simp [weights, Matrix.cons_val_two, nonnegativeS, nonnegativeT, nonnegativeU])
      (by simpa [weights, Fin.sum_univ_three, Matrix.cons_val_two, add_assoc] using total)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp [vertices, Matrix.cons_val_two]))
  simpa [weights, vertices, Fin.sum_univ_three, Matrix.cons_val_two, add_assoc] using inside

/-- On a plane where the coordinates are injective, the closed wedges
and the edge opposite the anchor characterize the triangle. -/
theorem mem_triangle_of_turns {coordinates : Position →ₗ[ℝ] ℝ × ℝ} {region : Set Position}
    (injective : Set.InjOn coordinates region) (convex : Convex ℝ region)
    {anchor a b p : Position} (anchorIn : anchor ∈ region) (aIn : a ∈ region)
    (bIn : b ∈ region) (pIn : p ∈ region)
    (positive : 0 < planarTurn (coordinates anchor) (coordinates a) (coordinates b))
    (fromA : 0 ≤ planarTurn (coordinates anchor) (coordinates a) (coordinates p))
    (toB : 0 ≤ planarTurn (coordinates anchor) (coordinates p) (coordinates b))
    (oppositeEdge : 0 ≤ planarTurn (coordinates a) (coordinates b) (coordinates p)) :
    p ∈ convexHull ℝ {anchor, a, b} := by
  let determinant := planarTurn (coordinates anchor) (coordinates a) (coordinates b)
  let s := planarTurn (coordinates a) (coordinates b) (coordinates p) / determinant
  let t := planarTurn (coordinates anchor) (coordinates p) (coordinates b) / determinant
  let u := planarTurn (coordinates anchor) (coordinates a) (coordinates p) / determinant
  have nonzero : determinant ≠ 0 := positive.ne'
  have total : s + t + u = 1 := by
    simp only [s, t, u, ← add_div]
    rw [div_eq_iff nonzero]
    simp only [one_mul, determinant, planarTurn]
    ring
  let q := s • anchor + t • a + u • b
  have qInTriangle : q ∈ convexHull ℝ {anchor, a, b} :=
    triangle_of_weights anchor a b (div_nonneg oppositeEdge positive.le)
      (div_nonneg toB positive.le) (div_nonneg fromA positive.le) total
  have qIn : q ∈ region := by
    refine convexHull_min ?_ convex qInTriangle
    intro r listed
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at listed
    rcases listed with rfl | rfl | rfl
    · exact anchorIn
    · exact aIn
    · exact bIn
  have sameCoordinates : coordinates q = coordinates p := by
    apply Prod.ext <;>
      simp only [q, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        s, t, u, div_mul_eq_mul_div₀, ← add_div] <;>
      rw [div_eq_iff nonzero] <;> simp only [determinant, planarTurn] <;> ring
  have equal := injective qIn pIn sameCoordinates
  rwa [equal] at qInTriangle

private theorem triangle_turn_weights (coordinates : Position →ₗ[ℝ] ℝ × ℝ)
    {anchor a b p : Position} {s t u : ℝ} (total : s + t + u = 1)
    (combination : s • anchor + t • a + u • b = p) :
    planarTurn (coordinates anchor) (coordinates a) (coordinates p) =
        u * planarTurn (coordinates anchor) (coordinates a) (coordinates b) ∧
    planarTurn (coordinates anchor) (coordinates p) (coordinates b) =
        t * planarTurn (coordinates anchor) (coordinates a) (coordinates b) := by
  rw [← combination, show s = 1 - t - u by linarith only [total]]
  constructor <;>
    simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      planarTurn] <;> ring

theorem triangle_ray_bounds (coordinates : Position →ₗ[ℝ] ℝ × ℝ) {anchor a b p : Position}
    (positive : 0 ≤ planarTurn (coordinates anchor) (coordinates a) (coordinates b))
    (inside : p ∈ convexHull ℝ {anchor, a, b}) :
    0 ≤ planarTurn (coordinates anchor) (coordinates a) (coordinates p) ∧
    0 ≤ planarTurn (coordinates anchor) (coordinates p) (coordinates b) := by
  obtain ⟨_, _, _, _, nonnegativeT, nonnegativeU, total, combination⟩ := triangle_weights inside
  obtain ⟨fromA, toB⟩ := triangle_turn_weights coordinates total combination
  exact ⟨fromA.symm ▸ mul_nonneg nonnegativeU positive, toB.symm ▸ mul_nonneg nonnegativeT positive⟩

theorem triangle_on_upper_ray (coordinates : Position →ₗ[ℝ] ℝ × ℝ) {anchor a b p : Position}
    (positive : 0 < planarTurn (coordinates anchor) (coordinates a) (coordinates b))
    (inside : p ∈ convexHull ℝ {anchor, a, b})
    (onRay : planarTurn (coordinates anchor) (coordinates p) (coordinates b) = 0) :
    p ∈ segment ℝ anchor b := by
  obtain ⟨s, t, u, nonnegativeS, _, nonnegativeU, total, combination⟩ := triangle_weights inside
  have toB := (triangle_turn_weights coordinates total combination).2
  have zero : t = 0 := (mul_eq_zero.mp (toB.symm.trans onRay)).resolve_right positive.ne'
  exact ⟨s, u, nonnegativeS, nonnegativeU, by simpa only [zero, add_zero] using total,
    by simpa only [zero, zero_smul, add_zero] using combination⟩

end

#print axioms mem_triangle_of_turns
#print axioms triangle_ray_bounds
#print axioms triangle_on_upper_ray

end SciCert.FEM.SpacetimeOverlayPlanarTriangle
