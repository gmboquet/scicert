import SciCert.UQ.CalibratedHistoryOriginals
import SciCert.UQ.CalibratedPosteriorMeasure

/-! Construct calibrated likelihood sensors from original physical responses and transport
their path and calibration errors on the same nuisance coordinates. -/
namespace SciCert.UQ.CalibratedPosteriorSensors

open SciCert.Statistics
open AffineFeasibility (entry)
open AffinePolygonMoments
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior
open CalibratedPosteriorMeasure (FittedReadings)
open MeasureTheory

private noncomputable abbrev Lebesgue := (volume : Measure (Fin 2 → ℝ))

def form (r : ContinuousForwardOriginals.Response) : Form :=
  ⟨r.base, entry r.coefficients 0, entry r.coefficients 1⟩

def response (r : ContinuousForwardOriginals.Response) : Response :=
  ⟨form r, r.reduction, r.structural⟩

def sensorOf {n : Nat} {box : Fin n → Band} {centered : Bool}
    (c : CalibratedHistoryOriginals.Channel box centered) (fitted : Bool) : Sensor :=
  Sensor.ofCalibration c.name (response c.response) c.calibration fitted

theorem real_form (r : ContinuousForwardOriginals.Response) (x : Fin 2 → ℝ) :
    (form r).realValue x = CalibratedHistoryOriginals.signal r x := by
  have zero : ((0 : Fin 2) : Nat) = 0 := rfl
  have one : ((1 : Fin 2) : Nat) = 1 := rfl
  simp only [form, Form.realValue, CalibratedHistoryOriginals.signal, AffineProjection.value, Fin.sum_univ_two,
    zero, one]
  ring

/-- An original physical channel supplies a realized reading for the
prepared sensor, before transport into a particular nominal segment. -/
theorem original_reading_realizes {box : Fin 2 → Band} {centered fitted : Bool}
    (c : CalibratedHistoryOriginals.Channel box centered) (x : Fin 2 → ℝ)
    (insideBox : ContinuousForwardOriginals.InBox box x)
    (t : ProxyCalibration.Segment) (actualBranch : t ∈ c.calibration.segments)
    (d calibrated : ℝ) (structural : |d| ≤ (c.probe.profile.structural : ℝ))
    (actualPosition : ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference x d))
    (calibration : |calibrated - t.value (c.probe.profile.reference x d)| ≤ (c.calibration.discrepancy : ℝ)) :
    (sensorOf c fitted).Realizes x calibrated := by
  refine ⟨t, actualBranch, c.probe.profile.reference x d, actualPosition, ?_, calibration⟩
  change |c.probe.profile.reference x d - (form c.response).realValue x| ≤ (c.response.radius : ℝ)
  rw [real_form]
  exact CalibratedHistoryOriginals.response_encloses centered c.probe x d insideBox structural

/-- Original physical and curve witnesses induce the fitted reading law
for the exact roster constructed from the original channels. -/
theorem original_fitted_readings {box : Fin 2 → Band} {centered : Bool}
    (base : Region) (channels : List (CalibratedHistoryOriginals.Channel box centered))
    (fitted : String → Bool) (reading : String → (Fin 2 → ℝ) → ℝ)
    (support : ∀ x ∈ AffineRegionBounds.domain base.rows, ContinuousForwardOriginals.InBox box x)
    (physical : ∀ᵐ x ∂(Lebesgue.restrict (AffineRegionBounds.domain base.rows)),
      ∀ c ∈ channels, fitted c.name = true →
        ∃ d : ℝ, |d| ≤ (c.probe.profile.structural : ℝ) ∧
          ∃ t ∈ c.calibration.segments,
            ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference x d) ∧
            |reading c.name x - t.value (c.probe.profile.reference x d)| ≤ (c.calibration.discrepancy : ℝ)) :
    FittedReadings base (channels.map fun c => sensorOf c (fitted c.name)) reading := by
  unfold FittedReadings
  filter_upwards [physical, ae_restrict_mem (AffineRegionBounds.domain_closed base.rows).measurableSet]
    with x admissible point
  intro s used fit
  obtain ⟨c, registered, rfl⟩ := List.mem_map.mp used
  obtain ⟨d, structural, t, chosen, position, discrepancy⟩ := admissible c registered fit
  exact original_reading_realizes c x (support x point) t chosen d (reading c.name x) structural position discrepancy

/-- The replay's original sensor radii bound physical response reduction
and structural error after applying the registered curve. The actual
response, branch and measured quantity use the same nuisance point. -/
theorem original_sensor_error {region : Region} {box : Fin 2 → Band} {centered fitted : Bool}
    (c : CalibratedHistoryOriginals.Channel box centered) (p : PreparedCurve region (sensorOf c fitted))
    (x : Fin 2 → ℝ) (insideRegion : x ∈ AffineRegionBounds.domain region.rows)
    (insideBox : ContinuousForwardOriginals.InBox box x)
    (s t : ProxyCalibration.Segment) (nominalBranch : s ∈ p.branches) (actualBranch : t ∈ c.calibration.segments)
    (nominalPosition : ProxyCalibration.inside (s.x0,s.x1) ((form c.response).realValue x))
    (d calibrated : ℝ) (structural : |d| ≤ (c.probe.profile.structural : ℝ))
    (actualPosition : ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference x d))
    (calibration : |calibrated - t.value (c.probe.profile.reference x d)| ≤ (c.calibration.discrepancy : ℝ)) :
    |calibrated - (branchOutput (form c.response) s).realValue x| ≤ (p.radius : ℝ) :=
  p.realized_error x insideRegion s nominalBranch nominalPosition calibrated
    (original_reading_realizes c x insideBox t actualBranch d calibrated structural actualPosition calibration)

#print axioms original_reading_realizes
#print axioms original_fitted_readings
#print axioms original_sensor_error
end SciCert.UQ.CalibratedPosteriorSensors
