import SciCert.General.ScientificTypes
import SciCert.Analysis

namespace SciCert.General

inductive PredicateClass where
  | logical | numerical | statistical | report | physical
  deriving DecidableEq

inductive Effect where
  | invariant | weakened
  deriving DecidableEq

/-- Authority effects are explicit for every admitted predicate class. -/
structure AuthorityEffects where
  effect : PredicateClass → Effect

structure ScientificTransport where
  sourceAuthority : Authority
  destinationAuthority : Authority
  sourceLaw : String
  destinationLaw : String
  sourceWorld : String
  destinationWorld : String
  sourceConditioning : String
  destinationConditioning : String
  sourceFailure : ℝ
  destinationFailure : ℝ
  law_preserved : sourceLaw = destinationLaw
  world_preserved : sourceWorld = destinationWorld
  conditioning_preserved : sourceConditioning = destinationConditioning
  failure_preserved : sourceFailure ≤ destinationFailure
  effects : AuthorityEffects

/-- Empirical evidence is not a mathematical authority source. -/
def noEmpiricalPromotion (source destination : Authority) : Prop :=
  source = .empirical → destination ≠ .mathematical

structure ConservativeTransport (transport : ScientificTransport) where
  no_promotion : noEmpiricalPromotion transport.sourceAuthority transport.destinationAuthority

theorem empirical_cut_cannot_create_mathematical_authority
    (transport : ScientificTransport) (conservative : ConservativeTransport transport)
    (empirical : transport.sourceAuthority = .empirical) :
    transport.destinationAuthority ≠ .mathematical :=
  conservative.no_promotion empirical

structure IdentifiedSet (Value : Type*) where
  values : Value → Prop
  nonempty : ∃ value, values value

inductive Identification (Value : Type*) where
  | unresolved
  | partiallyIdentified (set : IdentifiedSet Value)
  | point (value : Value) (theoremWarrant : String)

structure ObservationalCausalPoint (Value : Type*) where
  identification : Identification Value
  interventionWarrant : String
  designWarrant : String
  point : ∃ value theoremWarrant, identification = .point value theoremWarrant

/-- A causal point conclusion carries an actual point-identification witness,
not merely a successful observational fit. -/
theorem causal_point_is_identified {Value : Type*} (causal : ObservationalCausalPoint Value) :
    ∃ value theoremWarrant, causal.identification = .point value theoremWarrant :=
  causal.point

#print axioms empirical_cut_cannot_create_mathematical_authority
#print axioms causal_point_is_identified

end SciCert.General
