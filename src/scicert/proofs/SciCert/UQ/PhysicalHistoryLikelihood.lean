import SciCert.Statistics.ContinuousForwardOriginals
import SciCert.UQ.TriangularHistoryEnvelope

/-! Triangular instrument laws for dated channels of a reconstructed physical
study. The same nuisance point determines the sampled physical state, age
and calibration. Structural discrepancies can be arbitrary measurable
functions subject to the registered bounds. -/

open MeasureTheory
open SciCert.Statistics.ContinuousForwardOriginals
open SciCert.UQ.TriangularHistoryEnvelope

namespace SciCert.UQ.PhysicalHistoryLikelihood
noncomputable section

variable {n : Nat} {box : Fin n → ℚ × ℚ}

private def mid (p : Profile) (box : Fin n → ℚ × ℚ) : ℝ :=
  let ends := p.age.range n box
  ((ends.1 : ℝ) + ends.2) / 2 - p.start

private def span (p : Profile) (box : Fin n → ℚ × ℚ) : ℝ :=
  let ends := p.age.range n box
  ((ends.2 : ℝ) - ends.1) / 2

private def centeredLine (p : Profile) (box : Fin n → ℚ × ℚ) (x : Fin n → ℝ) : ℝ :=
  let d := p.age.value x - p.start
  let m := mid p box
  let s := span p box
  p.initial.value x + p.calibration.value x + (p.curvature : ℝ) * (s^2 / 2 - m^2) +
    ((p.rate : ℝ) + 2 * p.curvature * m) * d

private def centeredRadius (p : Profile) (box : Fin n → ℚ × ℚ) : ℝ :=
  |(p.curvature : ℝ)| * (span p box)^2 / 2 + p.structural

theorem centered_response_enclosed (p : Profile) (x : Fin n → ℝ) (d : ℝ)
    (hx : InBox box x) (hd : |d| ≤ (p.structural : ℝ)) :
    |p.reference x d - centeredLine p box x| ≤ centeredRadius p box := by
  let elapsed := p.age.value x - (p.start : ℝ)
  have age := affine_age_bounds p.age box x hx
  have within : |elapsed - mid p box| ≤ span p box := by
    rw [abs_le]
    dsimp [elapsed, mid, span]
    constructor <;> linarith [age.1, age.2]
  have error := centered_quadratic_error (curvature := (p.curvature : ℝ)) within
  have difference : p.reference x d - centeredLine p box x =
      (p.curvature : ℝ) * (elapsed^2 -
        (2 * mid p box * elapsed - (mid p box)^2 + (span p box)^2 / 2)) + d := by
    dsimp [Profile.reference, centeredLine, elapsed]
    ring
  rw [difference]
  exact (abs_add_le _ _).trans (add_le_add error hd)

/-- Original chart-converted reading and bandwidth with either registered
trajectory reduction. A fitted reading must have strictly positive width. -/
def instrument (centered : Bool) (c : CheckedChannel box) (d : (Fin n → ℝ) → ℝ) :
    Instrument (Fin n → ℝ) where
  observed := ((c.lower : ℝ) + c.upper) / 2
  width := ((c.upper : ℝ) - c.lower) / 2
  actual := fun x => c.probe.profile.reference x (d x)
  nominal := if centered then centeredLine c.probe.profile box else
    Form.value (n := n) ⟨c.response.base, c.response.coefficients⟩
  radius := fun _ => if centered then centeredRadius c.probe.profile box else (c.response.radius : ℝ)

theorem instrument_error (centered : Bool) (c : CheckedChannel box)
    (d : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (hx : InBox box x)
    (hd : |d x| ≤ (c.probe.profile.structural : ℝ)) :
    |(instrument centered c d).actual x - (instrument centered c d).nominal x| ≤
      (instrument centered c d).radius x := by
  cases centered
  · exact profile_reference_enclosed c.probe.profile box
      (some (c.age.1, c.age.2, c.lower, c.upper)) x (d x) hx c.probe.clockStart hd
  · exact centered_response_enclosed c.probe.profile x (d x) hx hd

/-- The original registered fitted channels jointly enclose the normalizer
of the adopted likelihood under any common prior supported on the box. -/
theorem original_evidence_enclosed {ι : Type*} [Fintype ι] (centered : Bool)
    (prior : Measure (Fin n → ℝ)) (channels : ι → CheckedChannel box)
    (discrepancy : ι → (Fin n → ℝ) → ℝ)
    (width : ∀ i, (channels i).lower < (channels i).upper)
    (model : ∀ᵐ x ∂prior, InBox box x ∧ ∀ i, |discrepancy i x| ≤ ((channels i).probe.profile.structural : ℝ))
    (hl : Integrable (joint Instrument.lower (fun i => instrument centered (channels i) (discrepancy i))) prior)
    (hd : Integrable (joint Instrument.density (fun i => instrument centered (channels i) (discrepancy i))) prior)
    (hu : Integrable (joint Instrument.upper (fun i => instrument centered (channels i) (discrepancy i))) prior) :
    let roster := fun i => instrument centered (channels i) (discrepancy i)
    (∫ x, joint Instrument.lower roster x ∂prior) ≤ (∫ x, joint Instrument.density roster x ∂prior) ∧
      (∫ x, joint Instrument.density roster x ∂prior) ≤ (∫ x, joint Instrument.upper roster x ∂prior) := by
  refine evidence_enclosed prior _ ?_ ?_ hl hd hu
  · intro i
    have h : ((channels i).lower : ℝ) < ((channels i).upper : ℝ) := by exact_mod_cast width i
    exact div_pos (sub_pos.mpr h) (by norm_num)
  · filter_upwards [model] with x hx
    intro i
    exact instrument_error centered (channels i) (discrepancy i) x hx.1 (hx.2 i)

end
end SciCert.UQ.PhysicalHistoryLikelihood
