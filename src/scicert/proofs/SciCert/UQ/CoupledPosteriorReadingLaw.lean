import SciCert.UQ.CoupledPosteriorPhysicalMoments
import SciCert.UQ.TriangularReadingPrediction

/-! The fresh reading uses an independent triangular noise coordinate.
The latent measure weights the original constrained nuisance prior by the
likelihood of the fitted coupled instruments. -/
namespace SciCert.UQ.CoupledPosteriorReadingLaw

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineTriangleFan (Region)
open CalibratedPosteriorStudy (physicalDomain)
open CalibratedPosteriorMeasure (uniformPrior uniformPrior_univ registeredLikelihood_nonnegative
  registeredLikelihood_integrable_of_finite)
open CoupledHistoryOriginals (World)
open CoupledPosteriorPrior (originalPrior mapped_uniform_prior)
open CoupledPosteriorDomain (clocks_continuous)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood likelihood_measurable registeredSensors)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open TriangularReadingPrediction (noise probability)

noncomputable section

variable {n : Nat} {w : World n} {withheld : List String}

/-- Mass of the event that the original calibrated center plus a fresh error
lands in the adopted interval. The latent measure has total fitted evidence. -/
def eventMass (m : ForecastModel w withheld) (name : String) (width : ℚ) (band : Band) : ENNReal :=
  (((originalPrior w).withDensity (fun z => ENNReal.ofReal (physicalLikelihood m.toWorldModel z))).prod (noise width))
    {p | (band.1 : ℝ) ≤ m.calibrated name p.1 + p.2 ∧ m.calibrated name p.1 + p.2 ≤ (band.2 : ℝ)}

theorem original_prior_probability (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) (verified : base.verified = true)
    (positive : 0 < base.integral []) : IsProbabilityMeasure (originalPrior w) :=
  CoupledPosteriorMeasure.prior_is_probability w hn built verified positive

theorem physical_likelihood_integrable (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : physicalDomain w.box w.restrictions = some base) (verified : base.verified = true)
    (positive : 0 < base.integral []) : Integrable (physicalLikelihood m) (originalPrior w) :=
  CoupledPosteriorMeasure.physical_likelihood_integrable m hn built verified positive

/-- Integrating out the independent fresh sensor noise gives the true
likelihood-weighted probability integral, even when fitted evidence is zero. -/
theorem original_reading_event (m : ForecastModel w withheld) (name : String) (width : ℚ) (band : Band)
    (hn : n = 1 ∨ n = 2) {base : Region} (built : physicalDomain w.box w.restrictions = some base)
    (verified : base.verified = true) (positive : 0 < base.integral []) (held : name ∈ withheld)
    (hw : 0 < width) (ordered : band.1 ≤ band.2) :
    eventMass m name width band = ENNReal.ofReal
      (∫ z, probability width band.1 band.2 (m.calibrated name z) * physicalLikelihood m.toWorldModel z ∂(originalPrior w)) := by
  have nonnegative : 0 ≤ᵐ[originalPrior w] physicalLikelihood m.toWorldModel :=
    Filter.Eventually.of_forall fun z => registeredLikelihood_nonnegative (registeredSensors w withheld) m.calibrated z
  exact TriangularReadingPrediction.weighted_independent_reading_event (originalPrior w) (physicalLikelihood m.toWorldModel)
    (m.calibrated name) (physical_likelihood_integrable m.toWorldModel hn built verified positive)
    nonnegative (m.withheldMeasurable name held) (by exact_mod_cast hw) (by exact_mod_cast ordered)

#print axioms original_prior_probability
#print axioms physical_likelihood_integrable
#print axioms original_reading_event

end
end SciCert.UQ.CoupledPosteriorReadingLaw
