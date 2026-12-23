import SciCert.UQ.CoupledHistorySolutions
import SciCert.UQ.CoupledHistoryExistence

/-! Dated physical signals before application of the instrument transfer curve. -/
namespace SciCert.UQ.CoupledHistoryOriginals

open SciCert.Statistics MeasureTheory
open ContinuousForwardOriginals (InBox)
open CoupledHistoryFlow (Law Box Probe form_value_continuous)

variable {n m : Nat} {law : Law n m} {box : Box n} {start h : ℚ} {steps : Nat}

theorem canonical_signal_continuous (p : Probe law box start h steps) :
    Continuous (fun z => signal p z (law.trajectory z) 0) := by
  have elapsed : Continuous (fun z : Fin n → ℝ => p.age.value z - (start : ℝ)) :=
    (form_value_continuous n p.age).sub continuous_const
  let atElapsed : (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun z => (z, p.age.value z - (start : ℝ))
  have elapsedContinuous : Continuous atElapsed := continuous_id.prodMk elapsed
  have trajectoryContinuous : Continuous ((fun x : (Fin n → ℝ) × ℝ => law.trajectory x.1 x.2) ∘ atElapsed) :=
    law.trajectory_continuous.comp elapsedContinuous
  have project : Continuous (fun x : Fin m → ℝ => x p.state) := continuous_apply p.state
  have state := project.comp trajectoryContinuous
  simpa only [signal, atElapsed, Function.comp_apply, add_zero] using
    state.add (form_value_continuous n p.calibration)

/-- A measurable structural offset is sufficient for measurability. Its
distribution plays no part in the statement. -/
theorem canonical_signal_measurable (p : Probe law box start h steps)
    (b : (Fin n → ℝ) → ℝ) (hb : Measurable b) :
    Measurable (fun z => signal p z (law.trajectory z) (b z)) := by
  simpa only [signal, add_zero] using (canonical_signal_continuous p).measurable.add hb

theorem canonical_event_measurable (p : Probe law box start h steps)
    (b : (Fin n → ℝ) → ℝ) (hb : Measurable b) (event : ℚ × ℚ) :
    MeasurableSet {z | (event.1 : ℝ) ≤ signal p z (law.trajectory z) (b z) ∧
      signal p z (law.trajectory z) (b z) ≤ (event.2 : ℝ)} := by
  change MeasurableSet (Set.preimage (fun z => signal p z (law.trajectory z) (b z))
    (Set.Icc (event.1 : ℝ) (event.2 : ℝ)))
  exact (canonical_signal_measurable p b hb) measurableSet_Icc

private theorem canonical_physical (p : Probe law box start h steps) (z : Fin n → ℝ) :
    law.Physical h steps z (law.trajectory z) :=
  (law.physical_iff_equation h steps z _ p.step_pos).mpr (law.trajectory_equation ((steps : ℝ) * h) z)

theorem canonical_signal_enclosed (p : Probe law box start h steps) (z : Fin n → ℝ)
    (hz : InBox box z) (d : ℝ) (hd : |d| ≤ (p.structural : ℝ)) :
    |signal p z (law.trajectory z) d - AffineProjection.value n p.response.base p.response.coefficients z| ≤
      (p.response.radius : ℝ) :=
  probe_enclosed p z (law.trajectory z) hz (canonical_physical p z) d hd

/-- Every solution agrees at the registered sampling time inside the original
physical horizon. The same assignment supplies both its age and calibration. -/
theorem signal_eq_canonical (p : Probe law box start h steps) (z : Fin n → ℝ) (hz : InBox box z)
    (Y : ℝ → Fin m → ℝ) (physical : law.Physical h steps z Y) (d : ℝ) :
    signal p z Y d = signal p z (law.trajectory z) d := by
  have age := ContinuousForwardOriginals.affine_age_bounds p.age box z hz
  have lo : (start : ℝ) ≤ p.age.value z :=
    (by exact_mod_cast p.low : (start : ℝ) ≤ (p.age.range n box).1).trans age.1
  have hi : p.age.value z ≤ (start : ℝ) + (steps : ℝ) * h := age.2.trans (by exact_mod_cast p.high)
  have elapsed : p.age.value z - (start : ℝ) ∈ Set.Icc 0 ((steps : ℝ) * h) :=
    ⟨sub_nonneg.mpr lo, by linarith only [hi]⟩
  have same := law.physical_unique h steps z Y (law.trajectory z) p.step_pos p.stable
    physical (canonical_physical p z) elapsed
  unfold signal
  rw [same]

abbrev World.PriorAssignment {n : Nat} (w : World n) := {z : Fin n → ℝ // AffineFeasibility.Fits n w.prior z}

/-- Even when a family selects trajectories separately at each prior assignment,
uniqueness identifies its dated signal with a measurable function on that domain. -/
theorem World.prior_signal_measurable {n : Nat} (w : World n) (p : Probe w.law w.box w.start w.h w.steps)
    (Y : w.PriorAssignment → ℝ → Fin w.states.length → ℝ)
    (physical : ∀ z, w.law.Physical w.h w.steps z.val (Y z))
    (b : w.PriorAssignment → ℝ) (hb : Measurable b) :
    Measurable (fun z : w.PriorAssignment => signal p z.val (Y z) (b z)) := by
  have same : (fun z : w.PriorAssignment => signal p z.val (Y z) (b z)) =
      fun z => signal p z.val (w.law.trajectory z.val) 0 + b z := by
    funext z
    rw [signal_eq_canonical p z.val (w.in_box z.val z.property) (Y z) (physical z) (b z)]
    simp only [signal, add_zero]
  rw [same]
  exact ((canonical_signal_continuous p).measurable.comp measurable_subtype_coe).add hb

#print axioms canonical_signal_continuous
#print axioms canonical_signal_measurable
#print axioms canonical_event_measurable
#print axioms canonical_signal_enclosed
#print axioms signal_eq_canonical
#print axioms World.prior_signal_measurable
end SciCert.UQ.CoupledHistoryOriginals
