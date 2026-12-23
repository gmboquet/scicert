import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace SciCert.Statistics.UniformUnit
open scoped unitInterval ENNReal
open MeasureTheory

noncomputable def law : Measure I := (volume : Measure ℝ).comap Subtype.val

instance : IsProbabilityMeasure law where
  measure_univ := by
    rw [law, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ]
    have image : Subtype.val '' (Set.univ : Set I) = Set.Icc (0 : ℝ) 1 := by ext x; simp
    rw [image, Real.volume_Icc]
    norm_num

instance : NoAtoms law where
  measure_singleton x := by
    rw [law, Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => measurableSet_Icc.subtype_image hs) _ (measurableSet_singleton x)]
    simp

theorem threshold_mass (q : ℝ) (nonnegative : 0 ≤ q) (small : q ≤ 1) :
    law.real {u : I | (u : ℝ) ≤ q} = q := by
  have image : Subtype.val '' {u : I | (u : ℝ) ≤ q} = Set.Icc (0 : ℝ) q := by
    ext x
    simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_Icc]
    constructor
    · rintro ⟨u,h,rfl⟩; exact ⟨u.property.1,h⟩
    · intro h
      exact ⟨⟨x,h.1,h.2.trans small⟩,h.2,rfl⟩
  change (law {u : I | (u : ℝ) ≤ q}).toReal = _
  rw [law,Measure.comap_apply _ Subtype.val_injective
    (fun _ hs => measurableSet_Icc.subtype_image hs) _ (measurableSet_le measurable_subtype_coe measurable_const),
    image,Real.volume_Icc]
  simp [ENNReal.toReal_ofReal nonnegative]

#print axioms threshold_mass
end SciCert.Statistics.UniformUnit
