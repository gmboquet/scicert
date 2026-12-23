import SciCert.UQ.ForwardSource

/-! Failure risks for statistical and numerical events on a common
probability space. The original certificate supplies the risk ceilings. -/
namespace SciCert.UQ.ConfidenceComposition

open MeasureTheory
open ForwardSource (Confidence OriginalCertificate)

def JointFailureBound (confidence : Confidence) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (law : Measure Ω) [IsProbabilityMeasure law]
    (statisticalFailure numericalFailure : Set Ω),
    law statisticalFailure ≤ ENNReal.ofReal (confidence.statistical : ℝ) →
    law numericalFailure ≤ ENNReal.ofReal (confidence.numerical : ℝ) →
    law (statisticalFailure ∪ numericalFailure) ≤ ENNReal.ofReal (confidence.total : ℝ)

theorem OriginalCertificate.joint_failure_bound
    {source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest}
    (certificate : OriginalCertificate source request lawBytes pushBytes limits bits sourceDigest lawDigest pushDigest) :
    JointFailureBound certificate.packet.confidence := by
  let confidence := certificate.packet.confidence
  obtain ⟨statisticalNonneg,_,numericalNonneg,_,total,_⟩ := certificate.numeric_valid.2.1
  have statisticalReal : (0 : ℝ) ≤ confidence.statistical := by exact_mod_cast statisticalNonneg
  have numericalReal : (0 : ℝ) ≤ confidence.numerical := by exact_mod_cast numericalNonneg
  have riskSum : (confidence.statistical : ℝ) + (confidence.numerical : ℝ) =
      (confidence.total : ℝ) := by exact_mod_cast total
  intro Ω _ law _ statisticalFailure numericalFailure stat num
  calc
    law (statisticalFailure ∪ numericalFailure) ≤ law statisticalFailure + law numericalFailure :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (confidence.statistical : ℝ) + ENNReal.ofReal (confidence.numerical : ℝ) :=
      add_le_add stat num
    _ = ENNReal.ofReal (confidence.total : ℝ) := by
      rw [← ENNReal.ofReal_add statisticalReal numericalReal, riskSum]

#print axioms OriginalCertificate.joint_failure_bound
end SciCert.UQ.ConfidenceComposition
