import SciCert.Statistics.ConformalFamily
import SciCert.Statistics.ConformalCutoff

namespace SciCert.Statistics.ConformalReport
structure Claim where
  prediction : ConformalFamily.Claim
  cutoff : ConformalCutoff.Claim
  deriving DecidableEq
def Compatible (c : Claim) : Prop := c.cutoff.procedure = c.prediction.procedure
instance (c : Claim) : Decidable (Compatible c) := by unfold Compatible; infer_instance
/-- Coverage concerns the random calibration procedure. The realized cutoff
certificate proves its exact numerical rule; it grants no conditional coverage
given that record and no realized membership or acquisition assertion. -/
def Claim.denotation (c : Claim) : Prop := Compatible c ∧ c.prediction.denotation ∧ c.cutoff.denotation
theorem compose (c : Claim) (same : Compatible c) (prediction : c.prediction.denotation)
    (cutoff : c.cutoff.denotation) : c.denotation := ⟨same,prediction,cutoff⟩
#print axioms compose
end SciCert.Statistics.ConformalReport
