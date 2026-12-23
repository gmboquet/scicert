import SciCert.FEM.SpacetimeSubcellSoundness
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Interpret the exact remap coefficients on a measurable realization of
the checked overlap table. Shared faces are allowed to have measure zero. -/
namespace SciCert.FEM.SpacetimeFieldIntegral

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators
open SciCert.FEM.SpacetimeOverlaySource (Projection Weight)
open SciCert.FEM.SpacetimeRemapUncertainty
  (Coefficients DonorValue donorOverlapRows receiverCoefficients)
open SciCert.FEM.SpacetimeSubcellSoundness
  (AdmissibleSubcells OverlapDeviation subcellShift subcellShift_eq_overlap_sum)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {geometry : Projection}

/-- The original donor and receiver regions have the published positive
intersection measures, and the retained intersections cover each donor
almost everywhere without double counting. -/
structure OverlapRealization (μ : Measure α) (geometry : Projection) where
  donor : String → Set α
  receiver : String → Set α
  donor_measurable : ∀ name, MeasurableSet (donor name)
  receiver_measurable : ∀ name, MeasurableSet (receiver name)
  row_positive : ∀ row ∈ geometry.weights, 0 < row.volume
  row_measure : ∀ row ∈ geometry.weights,
    μ (donor row.source ∩ receiver row.destination) = ENNReal.ofReal (row.volume : ℝ)
  rows_nodup : ∀ name, (donorOverlapRows geometry name).Nodup
  rows_disjoint : ∀ name, Set.Pairwise (↑(donorOverlapRows geometry name).toFinset : Set Weight)
    (fun left right => AEDisjoint μ (donor name ∩ receiver left.destination)
      (donor name ∩ receiver right.destination))
  donor_covered : ∀ name,
    donor name =ᵐ[μ] (⋃ row ∈ (donorOverlapRows geometry name).toFinset,
      donor name ∩ receiver row.destination)

def OverlapRealization.overlap (realization : OverlapRealization μ geometry)
    (source destination : String) : Set α :=
  realization.donor source ∩ realization.receiver destination

/-- The residual is integrable on each original donor, has unchanged donor
mean, and obeys the registered pointwise density limit almost everywhere. -/
def AdmissibleResidualField (realization : OverlapRealization μ geometry)
    (values : List DonorValue) (residual : String → α → ℝ) : Prop :=
  ∀ value ∈ values,
    IntegrableOn (residual value.name) (realization.donor value.name) μ ∧
    (∫ x in realization.donor value.name, residual value.name x ∂μ) = 0 ∧
    ∀ᵐ x ∂μ.restrict (realization.donor value.name), |residual value.name x| ≤ (value.deviation : ℝ)

def overlapAverage (realization : OverlapRealization μ geometry)
    (residual : String → α → ℝ) : OverlapDeviation :=
  fun source destination =>
    (∫ x in realization.overlap source destination, residual source x ∂μ) /
      μ.real (realization.overlap source destination)

private theorem selected_row_measure (realization : OverlapRealization μ geometry)
    {name : String} {row : Weight} (used : row ∈ donorOverlapRows geometry name) :
    0 < (row.volume : ℝ) ∧
    μ (realization.overlap name row.destination) = ENNReal.ofReal (row.volume : ℝ) := by
  have selected := List.mem_filter.mp used
  have source : row.source = name := by simpa only [beq_iff_eq] using selected.2
  have positive : 0 < (row.volume : ℝ) := by
    exact_mod_cast realization.row_positive row selected.1
  exact ⟨positive, by simpa only [OverlapRealization.overlap, source] using
    realization.row_measure row selected.1⟩

private theorem overlap_integral_eq (realization : OverlapRealization μ geometry)
    (residual : String → α → ℝ) {name : String} {row : Weight}
    (used : row ∈ donorOverlapRows geometry name) :
    (row.volume : ℝ) * overlapAverage realization residual name row.destination =
      ∫ x in realization.overlap name row.destination, residual name x ∂μ := by
  obtain ⟨positive, measured⟩ := selected_row_measure realization used
  rw [overlapAverage, measureReal_def, measured, ENNReal.toReal_ofReal positive.le]
  exact mul_div_cancel₀ _ (ne_of_gt positive)

private theorem integral_biUnion_finset_ae {ι : Type*} (rows : Finset ι) {piece : ι → Set α}
    {field : α → ℝ} (measurable : ∀ row ∈ rows, MeasurableSet (piece row))
    (disjoint : Set.Pairwise (↑rows : Set ι) (fun left right => AEDisjoint μ (piece left) (piece right)))
    (integrable : ∀ row ∈ rows, IntegrableOn field (piece row) μ) :
    (∫ x in ⋃ row ∈ rows, piece row, field x ∂μ) = ∑ row ∈ rows, ∫ x in piece row, field x ∂μ := by
  classical
  induction rows using Finset.induction_on with
  | empty => simp
  | insert row rest fresh ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert] at measurable disjoint integrable ⊢
    have separate : AEDisjoint μ (piece row) (⋃ other ∈ rest, piece other) := by
      change AEDisjoint μ (piece row) (⋃ other ∈ (↑rest : Set ι), piece other)
      rw [← Set.iUnion_coe_set (↑rest : Set ι) (fun other => piece other.1), AEDisjoint.iUnion_right_iff]
      intro other
      exact (disjoint.2 other.1 other.2 (ne_of_mem_of_not_mem other.2 fresh).symm).1
    rw [integral_union_ae separate
      (Finset.measurableSet_biUnion rest measurable.2).nullMeasurableSet integrable.1
      (integrableOn_finset_iUnion.2 integrable.2)]
    rw [Finset.sum_insert fresh, ih measurable.2 disjoint.1 integrable.2]

theorem overlapAverage_admissible (realization : OverlapRealization μ geometry)
    (values : List DonorValue) (residual : String → α → ℝ)
    (admissible : AdmissibleResidualField realization values residual) :
    AdmissibleSubcells geometry values (overlapAverage realization residual) := by
  intro value used
  obtain ⟨integrable, zeroMean, density⟩ := admissible value used
  let piece := realization.overlap value.name
  let rows := (donorOverlapRows geometry value.name).toFinset
  have contained (destination : String) : piece destination ⊆ realization.donor value.name :=
    Set.inter_subset_left
  constructor
  · intro row selected
    obtain ⟨positive, measured⟩ := selected_row_measure realization selected
    have finite : μ (realization.overlap value.name row.destination) < ∞ := by
      rw [measured]
      exact ENNReal.ofReal_lt_top
    have densityOnPiece := ae_restrict_of_ae_restrict_of_subset (contained row.destination) density
    have integralBound := norm_setIntegral_le_of_norm_le_const_ae
      (f := residual value.name) (C := (value.deviation : ℝ)) finite
      (by simpa only [Real.norm_eq_abs] using densityOnPiece)
    rw [overlapAverage, measureReal_def, measured, ENNReal.toReal_ofReal positive.le,
      abs_div, abs_of_pos positive, div_le_iff₀ positive]
    simpa only [Real.norm_eq_abs, measureReal_def, measured, ENNReal.toReal_ofReal positive.le]
      using integralBound
  · have integrated :
        (∫ x in ⋃ row ∈ rows, piece row.destination, residual value.name x ∂μ) =
          ∑ row ∈ rows, ∫ x in piece row.destination, residual value.name x ∂μ :=
      integral_biUnion_finset_ae rows (fun row _ =>
        (realization.donor_measurable value.name).inter (realization.receiver_measurable row.destination))
        (realization.rows_disjoint value.name)
        (fun row _ => integrable.mono_set (contained row.destination))
    have coverIntegral := setIntegral_congr_set (f := residual value.name) (realization.donor_covered value.name)
    have sumZero : (∑ row ∈ rows, ∫ x in piece row.destination, residual value.name x ∂μ) = 0 :=
      integrated.symm.trans (coverIntegral.symm.trans zeroMean)
    have listZero : ((donorOverlapRows geometry value.name).map fun row =>
        ∫ x in piece row.destination, residual value.name x ∂μ).sum = 0 := by
      simpa only [rows, List.sum_toFinset (fun row =>
        ∫ x in piece row.destination, residual value.name x ∂μ) (realization.rows_nodup value.name)] using sumZero
    exact (congrArg List.sum (List.map_congr_left fun _ selected =>
      overlap_integral_eq realization residual selected)).trans listZero

/-- Integrate the same residual over the original overlaps using the exact
coefficients for the selected receiver functional. -/
def physicalSubcellShift (realization : OverlapRealization μ geometry)
    (intensive : Bool) (weights : Coefficients) (values : List DonorValue)
    (residual : String → α → ℝ) : ℝ :=
  let normalized := receiverCoefficients geometry intensive weights
  (values.map fun value => ((donorOverlapRows geometry value.name).map fun row =>
    (↑((normalized.lookup row.destination).getD 0) : ℝ) *
      (∫ x in realization.overlap value.name row.destination, residual value.name x ∂μ)).sum).sum

theorem subcellShift_eq_physical (realization : OverlapRealization μ geometry)
    (intensive : Bool) (weights : Coefficients) (values : List DonorValue)
    (residual : String → α → ℝ) :
    subcellShift geometry intensive weights values (overlapAverage realization residual) =
      physicalSubcellShift realization intensive weights values residual := by
  rw [subcellShift_eq_overlap_sum, physicalSubcellShift]
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  apply congrArg List.sum
  apply List.map_congr_left
  intro row selected
  rw [mul_assoc, overlap_integral_eq realization residual selected]

end

#print axioms overlapAverage_admissible
#print axioms subcellShift_eq_physical

end SciCert.FEM.SpacetimeFieldIntegral
