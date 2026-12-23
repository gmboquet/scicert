import SciCert.FEM.SpacetimeOverlayGeometry
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum

/-! Lebesgue volume of the simplices used by the overlay. The six coordinate
orders cover the unit cube, with pairwise intersections supported on null
coordinate-equality planes. A cumulative-sum map has unit determinant and
maps the standard simplex onto the increasing order region. -/
namespace SciCert.FEM.SpacetimeOverlayVolume

noncomputable section

open Set MeasureTheory
open MeasureTheory.Measure (addHaar_image_linearMap addHaar_submodule)
open scoped BigOperators ENNReal Matrix
open SciCert.FEM.SpacetimeOverlay (Point Tetrahedron dot sub cross simplexVolume tetrahedron?)
open SciCert.FEM.SpacetimeOverlayGeometry
  (Position position combination simplexRegion tetrahedronRegion tetrahedron_region_of_accept)

def standardSimplex : Set Position :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 ≤ 1}

private def unitCube : Set Position :=
  Icc (fun _ => 0) (fun _ => 1)

private theorem standardSimplex_compact : IsCompact standardSimplex := by
  have coordNonneg (i : Fin 3) : IsClosed {p : Position | 0 ≤ p i} :=
    isClosed_le continuous_const (continuous_apply i)
  have total :
      IsClosed {p : Position | p 0 + p 1 + p 2 ≤ 1} :=
    isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)) continuous_const
  have closed : IsClosed standardSimplex :=
    (coordNonneg 0).inter ((coordNonneg 1).inter ((coordNonneg 2).inter total))
  apply (show IsCompact unitCube from isCompact_Icc).of_isClosed_subset closed
  intro p inside
  obtain ⟨first, second, third, sum⟩ := inside
  constructor
  · intro i
    fin_cases i
    · exact first
    · exact second
    · exact third
  · have bound₀ : p 0 ≤ 1 := by linarith
    have bound₁ : p 1 ≤ 1 := by linarith
    have bound₂ : p 2 ≤ 1 := by linarith
    intro i
    fin_cases i
    · exact bound₀
    · exact bound₁
    · exact bound₂

private def increasingRegion : Set Position :=
  {p | p ∈ unitCube ∧ Monotone p}

private theorem increasingRegion_measurable : MeasurableSet increasingRegion := by
  have closed :
      IsClosed {p : Position | Monotone p} := by
    have asInter : {p : Position | Monotone p} =
        ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ (_ : i ≤ j), {p : Position | p i ≤ p j} := by
      ext p
      simp [Monotone]
    rw [asInter]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  exact (isClosed_Icc.inter closed).measurableSet

private def permute (σ : Equiv.Perm (Fin 3)) (p : Position) : Position := p ∘ σ

private def orderRegion (σ : Equiv.Perm (Fin 3)) : Set Position :=
  permute σ ⁻¹' increasingRegion

private theorem permute_preserving (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (permute σ) volume volume := by
  have coordinates :
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm) = permute σ := by
    funext p i
    simpa only [Equiv.symm_apply_apply, permute, Function.comp_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ : Fin 3 => ℝ) p (σ i)
  rw [← coordinates]
  exact volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ.symm

private theorem coordinate_tie_null {i j : Fin 3} (different : i ≠ j) :
    volume {p : Position | p i = p j} = 0 := by
  let difference : Position →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : Position →ₗ[ℝ] ℝ) - (LinearMap.proj j : Position →ₗ[ℝ] ℝ)
  have proper : LinearMap.ker difference ≠ ⊤ := by
    intro all
    have witness : Pi.single i (1 : ℝ) ∈ LinearMap.ker difference := by
      rw [all]
      exact Submodule.mem_top
    simp [LinearMap.mem_ker, difference, Pi.single_eq_of_ne different.symm] at witness
  have region : {p : Position | p i = p j} =
      (↑(LinearMap.ker difference) : Set Position) := by
    ext p
    simp [LinearMap.mem_ker, difference, sub_eq_zero]
  rw [region]
  exact addHaar_submodule volume _ proper

private theorem orderRegions_disjoint :
    Pairwise fun σ τ : Equiv.Perm (Fin 3) => AEDisjoint volume (orderRegion σ) (orderRegion τ) := by
  intro σ τ distinct
  have differingIndex : ∃ i, σ i ≠ τ i := by
    by_contra! same
    exact distinct (Equiv.ext same)
  obtain ⟨i, different⟩ := differingIndex
  apply measure_mono_null _ (coordinate_tie_null different)
  intro p hp
  have first : Monotone (p ∘ σ) := hp.1.2
  have second : Monotone (p ∘ τ) := hp.2.2
  exact congrFun (Tuple.unique_monotone first second) i

private theorem orderRegions_cover : (⋃ σ : Equiv.Perm (Fin 3), orderRegion σ) = unitCube := by
  ext p
  constructor
  · intro covered
    obtain ⟨σ, selected⟩ := mem_iUnion.mp covered
    have bounds : permute σ p ∈ unitCube := selected.1
    exact ⟨fun i => by simpa [permute] using bounds.1 (σ.symm i),
      fun i => by simpa [permute] using bounds.2 (σ.symm i)⟩
  · intro bounds
    refine mem_iUnion.mpr ⟨Tuple.sort p, ⟨?_, Tuple.monotone_sort p⟩⟩
    exact ⟨fun i => bounds.1 (Tuple.sort p i), fun i => bounds.2 (Tuple.sort p i)⟩

private theorem increasingRegion_volume : volume increasingRegion = ENNReal.ofReal (1 / 6 : ℝ) := by
  classical
  have cubeVolume : volume unitCube = 1 := by
    simp [unitCube, Real.volume_Icc_pi]
  have same (σ : Equiv.Perm (Fin 3)) : volume (orderRegion σ) = volume increasingRegion :=
    (permute_preserving σ).measure_preimage increasingRegion_measurable.nullMeasurableSet
  have sum : 1 = (6 : ℝ≥0∞) * volume increasingRegion := calc
    1 = volume (⋃ σ : Equiv.Perm (Fin 3), orderRegion σ) := by rw [orderRegions_cover, cubeVolume]
    _ = ∑' σ : Equiv.Perm (Fin 3), volume (orderRegion σ) :=
      measure_iUnion₀ orderRegions_disjoint fun σ =>
        (increasingRegion_measurable.preimage (permute_preserving σ).measurable).nullMeasurableSet
    _ = (6 : ℝ≥0∞) * volume increasingRegion := by
      rw [tsum_fintype]
      norm_num [same, Finset.sum_const, nsmul_eq_mul, Fintype.card_perm, Nat.factorial_succ]
  have finite : volume increasingRegion ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    rw [← cubeVolume]
    exact measure_mono fun _ h => h.1
  have realSum := congrArg ENNReal.toReal sum
  norm_num [ENNReal.toReal_mul] at realSum
  have realVolume : (volume increasingRegion).toReal = (1 / 6 : ℝ) := by linarith
  calc
    volume increasingRegion = ENNReal.ofReal (volume increasingRegion).toReal :=
      (ENNReal.ofReal_toReal finite).symm
    _ = ENNReal.ofReal (1 / 6 : ℝ) := congrArg ENNReal.ofReal realVolume

private def cumulative : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1, 1, 0; 1, 1, 1]

private theorem cumulative_apply (p : Position) :
    cumulative *ᵥ p = ![p 0, p 0 + p 1, p 0 + p 1 + p 2] := by
  funext i
  fin_cases i <;>
    simp [cumulative, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem monotone_three (p : Position) (first : p 0 ≤ p 1) (second : p 1 ≤ p 2) :
    Monotone p := by
  rw [Fin.monotone_iff_le_succ]
  intro i
  fin_cases i
  · exact first
  · exact second

private theorem cumulative_image : cumulative.toLin' '' standardSimplex = increasingRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, y, z, total⟩ := hq
    have increasing : Monotone (cumulative.toLin' q) := by
      apply monotone_three <;> simp [Matrix.toLin'_apply, cumulative_apply, Matrix.cons_val_two] <;> linarith
    have low : 0 ≤ cumulative.toLin' q 0 := by simpa [Matrix.toLin'_apply, cumulative_apply] using x
    have high : cumulative.toLin' q 2 ≤ 1 := by simpa [Matrix.toLin'_apply, cumulative_apply, Matrix.cons_val_two] using total
    have bounds : cumulative.toLin' q ∈ unitCube :=
      ⟨fun i => low.trans (increasing (Fin.zero_le i)),
        fun i => (increasing (Fin.le_last i)).trans high⟩
    exact ⟨bounds, increasing⟩
  · rintro ⟨bounds, increasing⟩
    have h01 := increasing (show (0 : Fin 3) ≤ 1 by decide)
    have h12 := increasing (show (1 : Fin 3) ≤ 2 by decide)
    let q : Position := ![p 0, p 1 - p 0, p 2 - p 1]
    have hq : q ∈ standardSimplex := by
      refine ⟨bounds.1 0, sub_nonneg.mpr h01, sub_nonneg.mpr h12, ?_⟩
      have upper : p 2 ≤ 1 := bounds.2 2
      simpa [q, Matrix.cons_val_two] using
        (show p 0 + (p 1 - p 0) + (p 2 - p 1) ≤ 1 by linarith)
    refine ⟨q, hq, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.toLin'_apply, cumulative_apply, q, Matrix.cons_val_two] <;> ring

theorem standardSimplex_volume : volume standardSimplex = ENNReal.ofReal (1 / 6 : ℝ) := by
  have determinant : LinearMap.det cumulative.toLin' = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    norm_num [cumulative, Matrix.cons_val_two]
  calc
    volume standardSimplex = volume (cumulative.toLin' '' standardSimplex) := by
      rw [addHaar_image_linearMap, determinant, abs_one, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (1 / 6 : ℝ) := by rw [cumulative_image, increasingRegion_volume]

private def edgeMatrix (a b c d : Position) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun row => ![a row - d row, b row - d row, c row - d row]

private theorem edgeMap_apply (a b c d q : Position) (i : Fin 3) :
    ((edgeMatrix a b c d) *ᵥ q) i =
      (a i - d i) * q 0 + (b i - d i) * q 1 + (c i - d i) * q 2 := by
  simp [edgeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem simplex_image (a b c d : Point) :
    simplexRegion a b c d =
      (fun p : Position => p + position d) ''
        ((edgeMatrix (position a) (position b) (position c) (position d)).toLin' '' standardSimplex) := by
  ext p
  constructor
  · rintro ⟨u, v, w, z, total, hu, hv, hw, hz, rfl⟩
    let q : Position := ![u, v, w]
    have qmem : q ∈ standardSimplex := by
      refine ⟨hu, hv, hw, ?_⟩
      change u + v + w ≤ 1
      linarith
    refine ⟨_, ⟨q, qmem, rfl⟩, ?_⟩
    funext i
    simp [Matrix.toLin'_apply, edgeMap_apply, combination, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two]
    linear_combination -(position d i) * total
  · rintro ⟨_, ⟨q, ⟨hu, hv, hw, total⟩, rfl⟩, rfl⟩
    refine ⟨q 0, q 1, q 2, 1 - q 0 - q 1 - q 2, by ring, hu, hv, hw, by linarith, ?_⟩
    funext i
    simp [Matrix.toLin'_apply, edgeMap_apply, combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem edge_determinant (a b c d : Point) :
    LinearMap.det (edgeMatrix (position a) (position b) (position c) (position d)).toLin' =
      (dot (sub a d) (cross (sub b d) (sub c d)) : ℝ) := by
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp [edgeMatrix, position, dot, sub, cross, Matrix.cons_val_two] <;> ring

theorem simplexRegion_compact (a b c d : Point) : IsCompact (simplexRegion a b c d) := by
  rw [simplex_image]
  have linear : Continuous
      ((edgeMatrix (position a) (position b) (position c) (position d)).toLin' : Position → Position) :=
    LinearMap.continuous_of_finiteDimensional _
  exact (standardSimplex_compact.image linear).image (continuous_id.add continuous_const)

theorem simplexRegion_measurable (a b c d : Point) : MeasurableSet (simplexRegion a b c d) :=
  (simplexRegion_compact a b c d).isClosed.measurableSet

theorem tetrahedronRegion_compact {a b c d : Point} {element : Tetrahedron}
    (accepted : tetrahedron? a b c d = some element) : IsCompact (tetrahedronRegion element) := by
  rw [tetrahedron_region_of_accept accepted]
  exact simplexRegion_compact a b c d

/-- Exact Lebesgue volume in squared spatial units times physical time,
including singular configurations of a fan tetrahedron. -/
theorem simplex_volume (a b c d : Point) :
    volume (simplexRegion a b c d) = ENNReal.ofReal (simplexVolume a b c d : ℝ) := by
  rw [simplex_image]
  simp only [image_add_right, measure_preimage_add_right, addHaar_image_linearMap,
    edge_determinant, standardSimplex_volume]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [simplexVolume, div_eq_mul_inv]

theorem tetrahedron_volume_of_accept {a b c d : Point} {element : Tetrahedron}
    (accepted : tetrahedron? a b c d = some element) :
    volume (tetrahedronRegion element) = ENNReal.ofReal (element.volume : ℝ) := by
  have recorded : element.volume = simplexVolume a b c d := by
    by_cases positive : 0 < simplexVolume a b c d
    · simp [tetrahedron?, guard, positive] at accepted
      subst element
      rfl
    · simp [tetrahedron?, guard, positive] at accepted
  rw [tetrahedron_region_of_accept accepted, simplex_volume, recorded]

end

#print axioms standardSimplex_volume
#print axioms simplex_volume
#print axioms tetrahedron_volume_of_accept

end SciCert.FEM.SpacetimeOverlayVolume
