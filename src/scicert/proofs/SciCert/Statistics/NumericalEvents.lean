import SciCert.Scientific.Measures
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic

namespace SciCert.Statistics.NumericalEvents
open MeasureTheory SciCert.Scientific.Measures

abbrev Error (ty : Ty) := Value (.difference ty.dimension) ℝ

noncomputable def flag {ty : Ty} (threshold value : Value ty ℝ) : ℝ :=
  if threshold.value ≤ value.value then 1 else 0
noncomputable def certain {ty : Ty} (threshold prediction : Value ty ℝ) (radius : Error ty) : ℝ :=
  if threshold.value ≤ prediction.value-radius.value then 1 else 0
noncomputable def possible {ty : Ty} (threshold prediction : Value ty ℝ) (radius : Error ty) : ℝ :=
  if threshold.value ≤ prediction.value+radius.value then 1 else 0

theorem flag_range {ty : Ty} (threshold value : Value ty ℝ) : flag threshold value ∈ Set.Icc (0 : ℝ) 1 := by
  unfold flag; split_ifs <;> norm_num

theorem enclosure {ty : Ty} (threshold actual prediction : Value ty ℝ) (radius : Error ty)
    (error : |actual.value-prediction.value| ≤ radius.value) :
    certain threshold prediction radius ≤ flag threshold actual ∧
      flag threshold actual ≤ possible threshold prediction radius := by
  have close := abs_le.mp error
  constructor
  · by_cases yes : threshold.value ≤ prediction.value-radius.value
    · have inside : threshold.value ≤ actual.value := by linarith [close.1]
      simp [certain,flag,yes,inside]
    · simp only [certain,if_neg yes]
      exact (flag_range threshold actual).1
  · by_cases yes : threshold.value ≤ actual.value
    · have inside : threshold.value ≤ prediction.value+radius.value := by linarith [close.2]
      simp [flag,possible,yes,inside]
    · simp only [flag,if_neg yes]
      unfold possible; split_ifs <;> norm_num

theorem absent {ty : Ty} (threshold actual prediction : Value ty ℝ) (radius : Error ty)
    (error : |actual.value-prediction.value| ≤ radius.value)
    (below : prediction.value+radius.value < threshold.value) : flag threshold actual = 0 := by
  have close := (abs_le.mp error).2
  have outside : ¬ threshold.value ≤ actual.value := by linarith
  simp [flag,outside]

theorem flag_measurable {Ω : Type*} [MeasurableSpace Ω] {ty : Ty}
    (threshold : Value ty ℝ) (actual : Ω → Value ty ℝ)
    (measurable : Measurable (fun x => (actual x).value)) :
    Measurable (fun x => flag threshold (actual x)) := by
  exact measurable_const.ite (measurableSet_le measurable_const measurable) measurable_const

#print axioms flag_range
#print axioms enclosure
#print axioms absent
#print axioms flag_measurable
end SciCert.Statistics.NumericalEvents
