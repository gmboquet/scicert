import SciCert.FEM.SpacetimeOverlayChainSupport
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-! Interpret the exact projected turns as real affine half-plane tests on
the facet. The projection is one-to-one on the original supporting plane. -/
namespace SciCert.FEM.SpacetimeOverlayFacetCoordinates

open Set
open SciCert.FEM.SpacetimeOverlay (Point Plane project projectedTurn turn point_eq_coordinates)
open SciCert.FEM.SpacetimeOverlayGeometry (Position position realDot)
open SciCert.FEM.SpacetimeOverlayVertices (onPlane)
open SciCert.FEM.SpacetimeOverlayChains (shear shear_turn)

noncomputable section

private def firstAxis (normal : Point) : Fin 3 :=
  if normal.x ≠ 0 then 1 else 0

private def secondAxis (normal : Point) : Fin 3 :=
  if normal.x ≠ 0 then 2 else if normal.y ≠ 0 then 2 else 1

def facetCoordinates (normal : Point) (amount : ℚ) : Position →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.proj (firstAxis normal) + (amount : ℝ) • LinearMap.proj (secondAxis normal)).prod
    (LinearMap.proj (secondAxis normal))

private theorem facetCoordinates_apply (normal : Point) (amount : ℚ) (p : Position) :
    facetCoordinates normal amount p =
      (p (firstAxis normal) + (amount : ℝ) * p (secondAxis normal), p (secondAxis normal)) := rfl

theorem facetCoordinates_position (normal : Point) (amount : ℚ) (p : Point) :
    facetCoordinates normal amount (position p) =
      (((shear amount (project normal p)).1 : ℝ), ((shear amount (project normal p)).2 : ℝ)) := by
  by_cases x : normal.x ≠ 0 <;> by_cases y : normal.y ≠ 0 <;>
    simp [facetCoordinates_apply, firstAxis, secondAxis, position, Matrix.cons_val_two,
      project, shear, x, y, Rat.cast_add, Rat.cast_mul]

private theorem position_eq_components {p q : Position} (x : p 0 = q 0) (y : p 1 = q 1) (time : p 2 = q 2) :
    p = q := by
  funext i
  fin_cases i <;> assumption

theorem facetCoordinates_injOn_plane {plane : Plane} (amount : ℚ) (nonzero : plane.normal ≠ ⟨0, 0, 0⟩) :
    Set.InjOn (facetCoordinates plane.normal amount) {p | onPlane plane p} := by
  intro p pOn q qOn equal
  simp only [facetCoordinates_apply, Prod.mk.injEq] at equal
  obtain ⟨sum, second⟩ := equal
  rw [second] at sum
  have first := add_right_cancel sum
  change realDot (position plane.normal) p = (plane.offset : ℝ) at pOn
  change realDot (position plane.normal) q = (plane.offset : ℝ) at qOn
  have sameDot := pOn.trans qOn.symm
  change (plane.normal.x : ℝ) * p 0 + (plane.normal.y : ℝ) * p 1 + (plane.normal.t : ℝ) * p 2 =
    (plane.normal.x : ℝ) * q 0 + (plane.normal.y : ℝ) * q 1 + (plane.normal.t : ℝ) * q 2 at sameDot
  by_cases x : plane.normal.x ≠ 0
  · have sameY : p 1 = q 1 := by simpa only [firstAxis, if_pos x] using first
    have sameT : p 2 = q 2 := by simpa only [secondAxis, if_pos x] using second
    have xReal : (plane.normal.x : ℝ) ≠ 0 := by exact_mod_cast x
    refine position_eq_components (mul_left_cancel₀ xReal ?_) sameY sameT
    rw [sameY, sameT] at sameDot
    linarith only [sameDot]
  · have zeroX : plane.normal.x = 0 := not_not.mp x
    have sameX : p 0 = q 0 := by simpa only [firstAxis, if_neg x] using first
    by_cases y : plane.normal.y ≠ 0
    · have sameT : p 2 = q 2 := by simpa only [secondAxis, if_neg x, if_pos y] using second
      have yReal : (plane.normal.y : ℝ) ≠ 0 := by exact_mod_cast y
      refine position_eq_components sameX (mul_left_cancel₀ yReal ?_) sameT
      rw [sameX, sameT] at sameDot
      linarith only [sameDot]
    · have zeroY : plane.normal.y = 0 := not_not.mp y
      have sameY : p 1 = q 1 := by simpa only [secondAxis, if_neg x, if_neg y] using second
      have t : plane.normal.t ≠ 0 := fun zeroT => nonzero (point_eq_coordinates zeroX zeroY zeroT)
      have tReal : (plane.normal.t : ℝ) ≠ 0 := by exact_mod_cast t
      refine position_eq_components sameX sameY (mul_left_cancel₀ tReal ?_)
      rw [sameX, sameY] at sameDot
      linarith only [sameDot]

def planarTurn (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

theorem planarTurn_position (normal : Point) (amount : ℚ) (a b p : Point) :
    planarTurn (facetCoordinates normal amount (position a)) (facetCoordinates normal amount (position b))
      (facetCoordinates normal amount (position p)) = (turn (project normal) a b p : ℝ) := by
  calc
    _ = (projectedTurn (shear amount (project normal a)) (shear amount (project normal b))
        (shear amount (project normal p)) : ℝ) := by
      simp only [facetCoordinates_position, planarTurn, projectedTurn, Rat.cast_sub, Rat.cast_mul]
    _ = _ := congrArg (fun value : ℚ => (value : ℝ))
      (shear_turn amount (project normal a) (project normal b) (project normal p))

theorem planarTurn_swap (a b p : ℝ × ℝ) : planarTurn b a p = -planarTurn a b p := by
  simp only [planarTurn]
  ring

theorem planarTurn_cycle (a b p : ℝ × ℝ) : planarTurn b p a = planarTurn a b p := by
  simp only [planarTurn]
  ring

theorem planarTurn_swap_last (a b p : ℝ × ℝ) : planarTurn a p b = -planarTurn a b p := by
  simp only [planarTurn]
  ring

theorem planarTurn_combination (coordinates : Position →ₗ[ℝ] ℝ × ℝ) (a b : ℝ × ℝ) (p q : Position)
    {u v : ℝ} (total : u + v = 1) :
    planarTurn a b (coordinates (u • p + v • q)) =
      u * planarTurn a b (coordinates p) + v * planarTurn a b (coordinates q) := by
  rw [show v = 1 - u by linarith only [total]]
  simp only [map_add, map_smul, planarTurn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem planarTurn_on_segment (coordinates : Position →ₗ[ℝ] ℝ × ℝ) {a b p : Position}
    (onEdge : p ∈ segment ℝ a b) : planarTurn (coordinates a) (coordinates b) (coordinates p) = 0 := by
  obtain ⟨u, v, _, _, total, rfl⟩ := onEdge
  rw [planarTurn_combination coordinates _ _ _ _ total]
  simp only [planarTurn]
  ring

theorem segment_has_level (level : Position →ₗ[ℝ] ℝ) {a b : Position} {value : ℝ}
    (lower : level a ≤ value) (upper : value ≤ level b) :
    ∃ p ∈ segment ℝ a b, level p = value := by
  by_cases equal : level a = level b
  · exact ⟨a, left_mem_segment ℝ a b, le_antisymm lower (by simpa only [← equal] using upper)⟩
  · have width := sub_pos.mpr (lt_of_le_of_ne (lower.trans upper) equal)
    let fraction := (value - level a) / (level b - level a)
    have nonnegative : 0 ≤ fraction := div_nonneg (sub_nonneg.mpr lower) width.le
    have bounded : fraction ≤ 1 := (div_le_iff₀ width).mpr (by simpa using sub_le_sub_right upper (level a))
    refine ⟨(1 - fraction) • a + fraction • b, ⟨1 - fraction, fraction, sub_nonneg.mpr bounded,
      nonnegative, by ring, rfl⟩, ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have product : fraction * (level b - level a) = value - level a :=
      div_mul_cancel₀ _ width.ne'
    linear_combination product

/-- On a vertical line, a forward edge measures the ordinate difference
from its intersection with that line. -/
theorem planarTurn_vertical {a b p q : ℝ × ℝ} (same : p.1 = q.1) (onEdge : planarTurn a b q = 0) :
    planarTurn a b p = (b.1 - a.1) * (p.2 - q.2) := by
  simp only [planarTurn] at onEdge ⊢
  rw [same]
  linear_combination onEdge

theorem mem_vertical_segment {coordinates : Position →ₗ[ℝ] ℝ × ℝ} {region : Set Position}
    (injective : Set.InjOn coordinates region) (convex : Convex ℝ region)
    {lower upper p : Position} (lowerIn : lower ∈ region) (upperIn : upper ∈ region) (pIn : p ∈ region)
    (lowerLevel : (coordinates lower).1 = (coordinates p).1)
    (upperLevel : (coordinates upper).1 = (coordinates p).1)
    (lowerHeight : (coordinates lower).2 ≤ (coordinates p).2)
    (upperHeight : (coordinates p).2 ≤ (coordinates upper).2) :
    p ∈ segment ℝ lower upper := by
  let height := (LinearMap.snd ℝ ℝ ℝ).comp coordinates
  obtain ⟨q, onSegment, heightEq⟩ := segment_has_level height lowerHeight upperHeight
  have levelEq : (coordinates q).1 = (coordinates p).1 := by
    obtain ⟨u, v, _, _, total, rfl⟩ := onSegment
    simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, lowerLevel, upperLevel]
    linear_combination (coordinates p).1 * total
  have equal := injective (convex.segment_subset lowerIn upperIn onSegment) pIn (Prod.ext levelEq heightEq)
  rwa [equal] at onSegment

end

#print axioms facetCoordinates_position
#print axioms facetCoordinates_injOn_plane
#print axioms planarTurn_position
#print axioms segment_has_level
#print axioms planarTurn_vertical
#print axioms mem_vertical_segment

end SciCert.FEM.SpacetimeOverlayFacetCoordinates
