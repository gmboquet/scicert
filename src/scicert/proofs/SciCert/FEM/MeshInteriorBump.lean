import SciCert.FEM.HDiv
import SciCert.Foundation.SmoothTransition

/-! Nonzero compact smooth tests inside every actual nondegenerate cell.
The shifted barycentric factors keep the closed support strictly inside the
cell. This proves that mesh-interior distributional tests are not vacuous. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set
open scoped ContDiff
noncomputable section

theorem barycentric_smooth {n : Nat} (k : Fin (n+1)) :
    ContDiff ℝ ∞ (fun x : Coordinates n => barycentric x k) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · change ContDiff ℝ ∞ (fun x : Coordinates n => height x)
    unfold height
    fun_prop
  · change ContDiff ℝ ∞ (fun x : Coordinates n => x i)
    fun_prop

theorem barycentric_strict_interior {n : Nat} {x : Coordinates n}
    (positive : ∀ k,0<barycentric x k) : x ∈ interior (reference n) := by
  let strict : Set (Coordinates n) := ⋂ k : Fin (n+1),{y | (0 : ℝ)<barycentric y k}
  have openStrict : IsOpen strict := isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (barycentric_smooth k).continuous
  have subset : strict ⊆ reference n := by
    intro y hy
    rw [barycentric_nonnegative]
    intro k
    exact (mem_iInter.mp hy k).le
  exact mem_interior.mpr ⟨strict,subset,openStrict,mem_iInter.mpr positive⟩

theorem Cell.strict_map_interior {n : Nat} (cell : Cell n) {x : Coordinates n}
    (positive : ∀ k,0<barycentric x k) : cell.map x ∈ interior cell.domain := by
  change cell.homeomorph x ∈ interior (cell.homeomorph '' reference n)
  rw [← cell.homeomorph.image_interior]
  exact ⟨x,barycentric_strict_interior positive,rfl⟩

theorem Cell.inverse_smooth {n : Nat} (cell : Cell n) : ContDiff ℝ ∞ cell.inverse := by
  change ContDiff ℝ ∞ (fun y => cell.linear.symm (-cell.origin+y))
  exact cell.linear.symm.contDiff.comp (contDiff_const.add contDiff_id)

def bumpMargin (n : Nat) : ℝ := ((n : ℝ)+1)⁻¹/2

theorem bumpMargin_positive (n : Nat) : 0<bumpMargin n := by unfold bumpMargin;positivity

def Cell.interiorBump {n : Nat} (cell : Cell n) (y : Coordinates n) : ℝ :=
  ∏ k : Fin (n+1),SciCert.Foundation.expNegInvGlue (barycentric (cell.inverse y) k-bumpMargin n)

theorem Cell.interiorBump_smooth {n : Nat} (cell : Cell n) : ContDiff ℝ ∞ cell.interiorBump := by
  unfold Cell.interiorBump
  apply contDiff_prod
  intro k _
  exact SciCert.Foundation.expNegInvGlue.contDiff.comp
    (((barycentric_smooth k).comp cell.inverse_smooth).sub contDiff_const)

theorem Cell.interiorBump_support_margin {n : Nat} (cell : Cell n) :
    Function.support cell.interiorBump ⊆ {y | ∀ k,bumpMargin n ≤ barycentric (cell.inverse y) k} := by
  intro y hy k
  change (∏ j : Fin (n+1),SciCert.Foundation.expNegInvGlue (barycentric (cell.inverse y) j-bumpMargin n)) ≠ 0 at hy
  have factor := Finset.prod_ne_zero_iff.mp hy k (Finset.mem_univ k)
  by_contra outside
  have nonpositive : barycentric (cell.inverse y) k-bumpMargin n ≤ 0 := by linarith
  exact factor (SciCert.Foundation.expNegInvGlue.zero_of_nonpos nonpositive)

theorem Cell.interiorBump_inside {n : Nat} (cell : Cell n) : tsupport cell.interiorBump ⊆ interior cell.domain := by
  have closed : IsClosed {y | ∀ k,bumpMargin n ≤ barycentric (cell.inverse y) k} := by
    have h : IsClosed (⋂ k : Fin (n+1),{y | bumpMargin n ≤ barycentric (cell.inverse y) k}) :=
      isClosed_iInter fun k => isClosed_le continuous_const
        ((barycentric_smooth k).continuous.comp cell.homeomorph.symm.continuous)
    simpa only [setOf_forall] using h
  have supportMargin := closure_minimal cell.interiorBump_support_margin closed
  intro y hy
  rw [← cell.map_inverse y]
  exact cell.strict_map_interior (fun k => (bumpMargin_positive n).trans_le (supportMargin hy k))

theorem Cell.interiorBump_compact {n : Nat} (cell : Cell n) : HasCompactSupport cell.interiorBump :=
  HasCompactSupport.of_support_subset_isCompact cell.domain_compact
    (fun _ member => interior_subset (cell.interiorBump_inside (subset_tsupport _ member)))

theorem Cell.interiorBump_center_positive {n : Nat} (cell : Cell n) :
    0<cell.interiorBump (cell.map (barycenter n)) := by
  unfold Cell.interiorBump
  simp_rw [cell.inverse_map,barycentric_barycenter]
  apply Finset.prod_pos
  intro k _
  apply SciCert.Foundation.expNegInvGlue.pos_of_pos
  have positive : 0<((n : ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  unfold bumpMargin
  linarith

theorem SeparatedMesh.interiorBump_inside {n count : Nat} (mesh : SeparatedMesh n count) (i : Fin count) :
    tsupport (mesh.cell i).interiorBump ⊆ interior mesh.domain :=
  (mesh.cell i).interiorBump_inside.trans
    (interior_mono (subset_iUnion (fun j : Fin count => (mesh.cell j).domain) i))

theorem SeparatedMesh.nonzero_compact_smooth_test {n count : Nat} (mesh : SeparatedMesh n count) (i : Fin count) :
    ∃ f : Coordinates n → ℝ,ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ interior mesh.domain ∧ ∃ y,0<f y :=
  ⟨(mesh.cell i).interiorBump,(mesh.cell i).interiorBump_smooth,(mesh.cell i).interiorBump_compact,
    mesh.interiorBump_inside i,⟨(mesh.cell i).map (barycenter n),(mesh.cell i).interiorBump_center_positive⟩⟩

#print axioms barycentric_smooth
#print axioms barycentric_strict_interior
#print axioms Cell.strict_map_interior
#print axioms Cell.inverse_smooth
#print axioms bumpMargin_positive
#print axioms Cell.interiorBump_smooth
#print axioms Cell.interiorBump_support_margin
#print axioms Cell.interiorBump_inside
#print axioms Cell.interiorBump_compact
#print axioms Cell.interiorBump_center_positive
#print axioms SeparatedMesh.interiorBump_inside
#print axioms SeparatedMesh.nonzero_compact_smooth_test
end
end SciCert.FEM.SimplexIntegration
