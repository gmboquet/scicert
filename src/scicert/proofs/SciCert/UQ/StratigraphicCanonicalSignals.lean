import SciCert.UQ.StratigraphicPosteriorOriginals

/-! Common construction of named calibrated signals on a replayed support.
Replaying the positive-area cells already checks the registered curve ranges. -/
namespace SciCert.UQ.StratigraphicCanonicalSignals

open MeasureTheory
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor PreparedCurve integrate_records integrate_prepared_curve)
open StratigraphicPosteriorOriginals (ArchiveIntegrals WorldIntegrals)

noncomputable section

abbrev Point := Fin 2 → ℝ

def reading {α X : Type*} (channels : List α) (nameOf : α → String) (actual : α → X → ℝ)
    (name : String) : X → ℝ :=
  match channels.find? (fun c => nameOf c == name) with
  | none => fun _ => 0
  | some c => actual c

theorem reading_measurable {α X : Type*} [MeasurableSpace X] (channels : List α) (nameOf : α → String)
    (actual : α → X → ℝ) (measured : ∀ c, Measurable (actual c)) (name : String) :
    Measurable (reading channels nameOf actual name) := by
  unfold reading
  split
  · exact measurable_const
  · exact measured _

theorem reading_at {α X : Type*} (channels : List α) (nameOf : α → String) (actual : α → X → ℝ)
    (unique : (channels.map nameOf).Nodup) (c : α) (used : c ∈ channels) :
    reading channels nameOf actual (nameOf c) = actual c := by
  have find : channels.find? (fun d => nameOf d == nameOf c) = some c := by
    induction channels with
    | nil => simp at used
    | cons d rest ih =>
      have distinct := List.nodup_cons.mp unique
      rcases List.mem_cons.mp used with rfl | later
      · simp
      · have ne : nameOf d ≠ nameOf c := fun same =>
          distinct.1 (List.mem_map.mpr ⟨c,later,same.symm⟩)
        simpa [ne] using ih distinct.2 later
  simp only [reading,find]

theorem fitted_curve {a : ArchiveIntegrals} (source : a.SourceSound) {w : WorldIntegrals} (used : w ∈ a.worlds)
    {d : Region} (cell : d ∈ a.inputs.fitted) (positive : 0 < d.integral [])
    {s : Sensor} (registered : s ∈ w.registered) :
    Nonempty {p : PreparedCurve d s // p.branches ≠ []} :=
  integrate_prepared_curve (source.replayed w used false a.inputs.fitted w.fit rfl rfl)
    cell positive registered

/-- Null dated cells have zero restricted volume. Their geometry and
identities still belong to the original support. -/
theorem ae_on_fitted_cell {a : ArchiveIntegrals} (source : a.SourceSound) (geometry : a.geometry = true)
    {w : WorldIntegrals} (used : w ∈ a.worlds) {d : Region} (cell : d ∈ a.inputs.fitted)
    {p : Point → Prop} (physical : 0 < d.integral [] → ∀ x ∈ domain d.rows, p x) :
    ∀ᵐ x ∂(volume.restrict (domain d.rows)), p x := by
  by_cases positive : 0 < d.integral []
  · exact (ae_restrict_mem (domain_closed d.rows).measurableSet).mono (physical positive)
  · unfold ArchiveIntegrals.geometry at geometry
    have world := List.all_eq_true.mp (Bool.and_eq_true_iff.mp geometry).2 w used
    have trace : w.fit.regions.all Region.verified = true := (Bool.and_eq_true_iff.mp world).1
    have record := integrate_records (source.replayed w used false a.inputs.fitted w.fit rfl rfl) cell
    have checked := List.all_eq_true.mp trace d record
    have null := Measure.restrict_eq_zero.mpr (Region.null_of_nonpositive_area checked (le_of_not_gt positive))
    simp [null,ae_zero]

end
end SciCert.UQ.StratigraphicCanonicalSignals
