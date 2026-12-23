import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import SciCert.UQ.CalibratedPosteriorMeasure
import SciCert.UQ.CoupledPosteriorDomain

/-! Transport of the polygon integration measure to the original shared
nuisance assignments. In dimension one the extra coordinate has unit length
and integrates out of every function of the physical coordinate. -/
namespace SciCert.UQ.CoupledPosteriorPrior

open MeasureTheory Set SciCert.Statistics
open AffineFeasibility (Fits)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPosteriorMeasure (uniformPrior)
open CalibratedPosteriorStudy (physicalDomain)
open CoupledHistoryOriginals (World)
open CoupledPosteriorDomain (clocks_continuous domain_fits_iff)
open CoupledPosteriorOriginals (clocks)
open scoped BigOperators

noncomputable section

def originalSupport {n : Nat} (w : World n) : Set (Fin n → ℝ) := {z | Fits n w.prior z}

def originalPrior {n : Nat} (w : World n) : Measure (Fin n → ℝ) :=
  (volume (originalSupport w))⁻¹ • volume.restrict (originalSupport w)

theorem originalSupport_closed {n : Nat} (w : World n) : IsClosed (originalSupport w) := by
  have rows : originalSupport w = ⋂ i : Fin w.prior.length, {z : Fin n → ℝ |
      (∑ j : Fin n, (AffineFeasibility.coeff (w.prior.get i) j : ℝ) * z j) ≤
        ((w.prior.get i).bound : ℝ)} := by
    ext z
    simp [originalSupport,Fits]
  rw [rows]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)

private theorem one_coordinate_volume (w : World 1) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) (s : Set (Fin 1 → ℝ)) :
    volume (clocks ⁻¹' s ∩ domain base.rows) = volume (s ∩ originalSupport w) := by
  let one := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  let sectionSet := one.symm ⁻¹' (s ∩ originalSupport w)
  have coordinate (x : Fin 2 → ℝ) : one.symm (x 0) = clocks x := by
    apply one.injective
    calc
      one (one.symm (x 0)) = x 0 := one.apply_symm_apply _
      _ = one (clocks x) := by
        change x 0 = clocks (n := 1) x default
        simp [clocks, Subsingleton.elim (default : Fin 1) (0 : Fin 1)]
  have cylinder : clocks ⁻¹' s ∩ domain base.rows =
      MeasurableEquiv.finTwoArrow ⁻¹' (sectionSet ×ˢ Icc (0 : ℝ) 1) := by
    ext x
    change (clocks x ∈ s ∧ x ∈ domain base.rows) ↔
      one.symm (x 0) ∈ s ∩ originalSupport w ∧ x 1 ∈ Icc (0 : ℝ) 1
    rw [domain_fits_iff w (Or.inl rfl) built x, coordinate]
    simp [originalSupport, and_assoc]
  calc
    _ = volume (sectionSet ×ˢ Icc (0 : ℝ) 1) := by
      rw [cylinder]
      exact (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv _
    _ = volume sectionSet := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      norm_num
    _ = volume (s ∩ originalSupport w) :=
      (MeasurePreserving.symm one (volume_preserving_piUnique (fun _ : Fin 1 => ℝ))).measure_preimage_equiv _

theorem physical_support_volume {n : Nat} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) (s : Set (Fin n → ℝ)) :
    volume (clocks ⁻¹' s ∩ domain base.rows) = volume (s ∩ originalSupport w) := by
  rcases hn with rfl | rfl
  · exact one_coordinate_volume w built s
  · have identity (x : Fin 2 → ℝ) : clocks (n := 2) x = x := by
      funext j
      fin_cases j <;> rfl
    have support : domain base.rows = originalSupport w := by
      ext x
      simpa [identity,originalSupport] using (domain_fits_iff w (Or.inr rfl) built x)
    simp only [support, show clocks (n := 2) = id from funext identity, preimage_id]

theorem mapped_restricted_volume {n : Nat} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) :
    Measure.map (clocks (n := n)) (volume.restrict (domain base.rows)) = volume.restrict (originalSupport w) := by
  ext s hs
  have hm := (clocks_continuous n).measurable
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  exact physical_support_volume w hn built s

theorem mapped_uniform_prior {n : Nat} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) :
    Measure.map (clocks (n := n)) (uniformPrior base) = originalPrior w := by
  have area : volume (domain base.rows) = volume (originalSupport w) := by
    simpa only [preimage_univ, univ_inter] using physical_support_volume w hn built univ
  simp only [uniformPrior, originalPrior, Measure.map_smul, mapped_restricted_volume w hn built, area]

/-- Every measurable physical integrand has the same integral under the
source prior as its planar pullback has on the checked integration domain. -/
theorem original_prior_integral {n : Nat} (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x in domain base.rows, f (clocks x) ∂(uniformPrior base)) = ∫ z, f z ∂(originalPrior w) := by
  have supported : (uniformPrior base).restrict (domain base.rows) = uniformPrior base := by
    unfold uniformPrior
    rw [Measure.restrict_smul, Measure.restrict_restrict_of_subset Subset.rfl]
  rw [supported, ← mapped_uniform_prior w hn built]
  exact (integral_map (clocks_continuous n).measurable.aemeasurable hf.aestronglyMeasurable).symm

#print axioms mapped_restricted_volume
#print axioms mapped_uniform_prior
#print axioms original_prior_integral
end
end SciCert.UQ.CoupledPosteriorPrior
