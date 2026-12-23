import SciCert.Wire.Fields
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! Exact arithmetic for the bounded canonical historical-UQ replay profiles.
Both profiles retain two competing histories and recompute finite chronology and
affine enclosures. The continuous profile adds four separated piecewise-affine
age components. All coverage is unnormalized-mass/normalizer coverage of the
submitted model; no empirical or frequentist interpretation is introduced. -/
namespace SciCert.UQ.HistoricalUQ

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

structure Affine where
  slope : ℚ
  intercept : ℚ
  deriving DecidableEq

structure History where
  historyId : String
  uplift : ℚ
  forcingGain : ℚ
  preservation : ℚ
  stateCoefficient : ℚ
  forwardError : ℚ
  structuralError : ℚ
  deriving DecidableEq

structure Observation where
  observedValue : ℚ
  observationError : ℚ
  forcing : ℚ
  sourceDigest : String
  deriving DecidableEq

structure ChronologyClaim where
  normalizer : ℚ
  ageA : ℚ
  ageB : ℚ
  ageAEnclosure : Interval
  ageBEnclosure : Interval
  stateMean : ℚ
  stateEnclosure : Interval
  retainedModes : List String
  orderProbability : ℚ
  predictionMean : ℚ
  predictionEnclosure : Interval
  deriving DecidableEq

structure Chronology where
  priorA : ℚ
  priorB : ℚ
  likelihoodA : ℚ
  likelihoodB : ℚ
  ageAA : ℚ
  ageAB : ℚ
  ageBA : ℚ
  ageBB : ℚ
  stateA : ℚ
  stateB : ℚ
  alternativeA : ℚ
  alternativeB : ℚ
  materialThreshold : ℚ
  ageError : ℚ
  stateError : ℚ
  predictionError : ℚ
  withheldObservation : ℚ
  ageCoefficient : ℚ
  stateCoefficient : ℚ
  intercept : ℚ
  claim : ChronologyClaim
  deriving DecidableEq

structure HistoryClaim where
  inverse : Interval
  prediction : Interval
  deriving DecidableEq

structure BaseClaim where
  retainedHistories : List String
  gradual : HistoryClaim
  rapid : HistoryClaim
  globalInverse : Interval
  globalPrediction : Interval
  deriving DecidableEq

/-- The base profile contains only the finite chronology and two discrete
histories. It deliberately has no continuous-reference or component claims. -/
structure BasePacket where
  chronology : Chronology
  gradual : History
  rapid : History
  inverse : Observation
  heldOut : Observation
  baseClaim : BaseClaim
  deriving DecidableEq

structure Component where
  componentId : String
  historyId : String
  ageModeId : String
  ageInterval : Interval
  prior : Affine
  likelihood : Affine
  state : Affine
  deriving DecidableEq

structure IntegrationErrors where
  age : ℚ
  inverse : ℚ
  prediction : ℚ
  deriving DecidableEq

structure ComponentClaim where
  weight : ℚ
  ageMean : ℚ
  ageEnclosure : Interval
  stateMean : ℚ
  inverse : Interval
  prediction : Interval
  deriving DecidableEq

structure ComponentClaims where
  gradualEarly : ComponentClaim
  gradualLate : ComponentClaim
  rapidEarly : ComponentClaim
  rapidLate : ComponentClaim
  deriving DecidableEq

structure ContinuousClaim where
  referenceNormalizer : ℚ
  referenceRetained : List String
  retainedComponents : List String
  claims : ComponentClaims
  coverage : ℚ
  deriving DecidableEq

structure Packet where
  chronology : Chronology
  gradual : History
  rapid : History
  inverse : Observation
  heldOut : Observation
  baseClaim : BaseClaim
  integrationErrors : IntegrationErrors
  gradualEarly : Component
  gradualLate : Component
  rapidEarly : Component
  rapidLate : Component
  continuousClaim : ContinuousClaim
  deriving DecidableEq

structure ComponentResult where
  componentId : String
  historyId : String
  ageModeId : String
  unnormalizedMass : ℚ
  posteriorWeight : ℚ
  ageMean : ℚ
  ageEnclosure : Interval
  stateMean : ℚ
  stateEnclosure : Interval
  inverse : Interval
  prediction : Interval
  nominalUpliftEnclosed : Bool
  heldOutCompatible : Bool
  deriving DecidableEq

structure HistoryResult where
  historyId : String
  inverse : Interval
  prediction : Interval
  nominalUpliftEnclosed : Bool
  heldOutCompatible : Bool
  deriving DecidableEq

structure BaseReplayResult where
  analysisState : Interval
  globalInverse : Interval
  globalPrediction : Interval
  retainedHistories : List String
  histories : List HistoryResult
  heldOutObservation : Interval
  heldOutCompatibleWithAnyHistory : Bool
  confirmationSourcesSeparated : Bool
  deriving DecidableEq

structure ReplayResult where
  analysisState : Interval
  globalInverse : Interval
  globalPrediction : Interval
  retainedHistories : List String
  retainedComponents : List String
  normalizer : ℚ
  coverage : ℚ
  components : List ComponentResult
  heldOutObservation : Interval
  heldOutCompatibleWithAnyComponent : Bool
  confirmationSourcesSeparated : Bool
  pointwiseCoverage : ℚ
  deriving DecidableEq

def enclosure (center error : ℚ) : Interval := ⟨center - error, center + error⟩

def affineEnclosure (slope intercept : ℚ) (state : Interval) (error : ℚ) : Interval :=
  let first := slope * state.lower + intercept
  let second := slope * state.upper + intercept
  ⟨min first second - error, max first second + error⟩

def overlaps (first second : Interval) : Prop :=
  first.lower ≤ second.upper ∧ second.lower ≤ first.upper

def nominalEnclosed (history : History) (inverse : Interval) : Prop :=
  inverse.lower ≤ history.uplift ∧ history.uplift ≤ inverse.upper

instance (history : History) (inverse : Interval) : Decidable (nominalEnclosed history inverse) := by
  unfold nominalEnclosed
  infer_instance

instance (first second : Interval) : Decidable (overlaps first second) := by
  unfold overlaps
  infer_instance

def inverseEnclosure (history : History) (observation : Observation)
    (state : Interval) (integrationError : ℚ) : Interval :=
  affineEnclosure (-history.stateCoefficient)
    (observation.observedValue - history.forcingGain * observation.forcing - history.preservation)
    state (observation.observationError + history.forwardError + history.structuralError + integrationError)

def predictionEnclosure (history : History) (observation : Observation)
    (state : Interval) (integrationError : ℚ) : Interval :=
  affineEnclosure history.stateCoefficient
    (history.uplift + history.forcingGain * observation.forcing + history.preservation)
    state (history.forwardError + history.structuralError + integrationError)

def observationInterval (observation : Observation) : Interval :=
  enclosure observation.observedValue observation.observationError

/-- Exact antiderivative evaluation for c₂a²+c₁a+c₀. -/
def integrateQuadratic (c2 c1 c0 lower upper : ℚ) : ℚ :=
  c2 * (upper ^ 3 - lower ^ 3) / 3 + c1 * (upper ^ 2 - lower ^ 2) / 2 + c0 * (upper - lower)

/-- Exact antiderivative evaluation for c₃a³+c₂a²+c₁a+c₀. -/
def integrateCubic (c3 c2 c1 c0 lower upper : ℚ) : ℚ :=
  c3 * (upper ^ 4 - lower ^ 4) / 4 + c2 * (upper ^ 3 - lower ^ 3) / 3 +
    c1 * (upper ^ 2 - lower ^ 2) / 2 + c0 * (upper - lower)

def densityQuadratic (component : Component) : ℚ × ℚ × ℚ :=
  (component.prior.slope * component.likelihood.slope,
    component.prior.slope * component.likelihood.intercept +
      component.prior.intercept * component.likelihood.slope,
    component.prior.intercept * component.likelihood.intercept)

def unnormalizedMass (component : Component) : ℚ :=
  let density := densityQuadratic component
  integrateQuadratic density.1 density.2.1 density.2.2
    component.ageInterval.lower component.ageInterval.upper

/-- The age integrand is a times a quadratic. Evaluating its three nonzero
antiderivative terms directly avoids a redundant zero-coefficient cubic term. -/
def ageNumerator (component : Component) : ℚ :=
  let density := densityQuadratic component
  density.1 * (component.ageInterval.upper ^ 4 - component.ageInterval.lower ^ 4) / 4 +
    density.2.1 * (component.ageInterval.upper ^ 3 - component.ageInterval.lower ^ 3) / 3 +
    density.2.2 * (component.ageInterval.upper ^ 2 - component.ageInterval.lower ^ 2) / 2

def stateNumerator (component : Component) : ℚ :=
  let density := densityQuadratic component
  integrateCubic
    (component.state.slope * density.1)
    (component.state.slope * density.2.1 + component.state.intercept * density.1)
    (component.state.slope * density.2.2 + component.state.intercept * density.2.1)
    (component.state.intercept * density.2.2)
    component.ageInterval.lower component.ageInterval.upper

def stateEnclosure (component : Component) : Interval :=
  affineEnclosure component.state.slope component.state.intercept component.ageInterval 0

def normalizer (gradualEarly gradualLate rapidEarly rapidLate : Component) : ℚ :=
  unnormalizedMass gradualEarly + unnormalizedMass gradualLate +
    unnormalizedMass rapidEarly + unnormalizedMass rapidLate

def componentResult (history : History) (inverse heldOut : Observation)
    (errors : IntegrationErrors) (totalMass : ℚ) (component : Component) : ComponentResult :=
  let mass := unnormalizedMass component
  let ageMean := ageNumerator component / mass
  let state := stateEnclosure component
  let inverseResult := inverseEnclosure history inverse state errors.inverse
  let predictionResult := predictionEnclosure history heldOut state errors.prediction
  ⟨component.componentId, component.historyId, component.ageModeId, mass, mass / totalMass,
    ageMean, enclosure ageMean errors.age, stateNumerator component / mass, state,
    inverseResult, predictionResult, decide (nominalEnclosed history inverseResult),
    decide (overlaps predictionResult (observationInterval heldOut))⟩

def componentResults (packet : Packet) : List ComponentResult :=
  let totalMass := normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate
  [componentResult packet.gradual packet.inverse packet.heldOut packet.integrationErrors totalMass packet.gradualEarly,
    componentResult packet.gradual packet.inverse packet.heldOut packet.integrationErrors totalMass packet.gradualLate,
    componentResult packet.rapid packet.inverse packet.heldOut packet.integrationErrors totalMass packet.rapidEarly,
    componentResult packet.rapid packet.inverse packet.heldOut packet.integrationErrors totalMass packet.rapidLate]

def coverageMass (gradual rapid : History) (inverse : Observation)
    (errors : IntegrationErrors) (gradualEarly gradualLate rapidEarly rapidLate : Component) : ℚ :=
  let covered := fun history component =>
    if nominalEnclosed history (inverseEnclosure history inverse (stateEnclosure component) errors.inverse) then
      unnormalizedMass component else 0
  covered gradual gradualEarly + covered gradual gradualLate +
    covered rapid rapidEarly + covered rapid rapidLate

def modelConditionalCoverage (packet : Packet) : ℚ :=
  coverageMass packet.gradual packet.rapid packet.inverse packet.integrationErrors
    packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate /
  normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate

/-- Keep the affine preimage intersected with the original closed support. -/
def intersectAgeInterval (domain : Interval) (left right : ℚ) : Option Interval :=
  let lower := max domain.lower left
  let upper := min domain.upper right
  if lower ≤ upper then some ⟨lower, upper⟩ else none

def affineCompatibleAges (domain : Interval) (slope intercept nominal radius : ℚ) : Option Interval :=
  if slope = 0 then
    if nominal - radius ≤ intercept ∧ intercept ≤ nominal + radius then some domain else none
  else
    let left := (nominal - radius - intercept) / slope
    let right := (nominal + radius - intercept) / slope
    if 0 < slope then intersectAgeInterval domain left right
    else intersectAgeInterval domain right left

private theorem intersectAgeInterval_ordered {domain : Interval} {left right : ℚ}
    {ages : Interval} (found : intersectAgeInterval domain left right = some ages) :
    ages.lower ≤ ages.upper := by
  unfold intersectAgeInterval at found
  dsimp only at found
  split at found
  · rename_i ordered
    cases found
    exact ordered
  · cases found

theorem affineCompatibleAges_ordered {domain ages : Interval} {slope intercept nominal radius : ℚ}
    (domainOrdered : domain.lower ≤ domain.upper)
    (found : affineCompatibleAges domain slope intercept nominal radius = some ages) :
    ages.lower ≤ ages.upper := by
  by_cases zero : slope = 0
  · rw [affineCompatibleAges, if_pos zero] at found
    split at found
    · cases found
      exact domainOrdered
    · cases found
  · by_cases positive : 0 < slope
    · rw [affineCompatibleAges, if_neg zero, if_pos positive] at found
      exact intersectAgeInterval_ordered found
    · rw [affineCompatibleAges, if_neg zero, if_neg positive] at found
      exact intersectAgeInterval_ordered found

def ageIn (age : ℚ) : Option Interval → Prop
  | none => False
  | some interval => interval.lower ≤ age ∧ age ≤ interval.upper

private theorem intersectAgeInterval_iff (domain : Interval) (left right age : ℚ) :
    ageIn age (intersectAgeInterval domain left right) ↔
      ageIn age (some domain) ∧ left ≤ age ∧ age ≤ right := by
  unfold intersectAgeInterval
  dsimp only
  by_cases ordered : max domain.lower left ≤ min domain.upper right
  · rw [if_pos ordered]
    simp only [ageIn, max_le_iff, le_min_iff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
      fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
  · rw [if_neg ordered]
    change False ↔ (domain.lower ≤ age ∧ age ≤ domain.upper) ∧ left ≤ age ∧ age ≤ right
    exact ⟨False.elim, fun h => ordered ((max_le h.1.1 h.2.1).trans (le_min h.1.2 h.2.2))⟩

theorem affineCompatibleAges_iff (domain : Interval) (slope intercept nominal radius age : ℚ) :
    ageIn age (affineCompatibleAges domain slope intercept nominal radius) ↔
      ageIn age (some domain) ∧
        nominal - radius ≤ slope * age + intercept ∧ slope * age + intercept ≤ nominal + radius := by
  by_cases zero : slope = 0
  · subst slope
    simp only [affineCompatibleAges, zero_mul, zero_add]
    by_cases fits : nominal - radius ≤ intercept ∧ intercept ≤ nominal + radius
    · rw [if_pos fits]
      exact ⟨fun inDomain => ⟨inDomain, fits⟩, And.left⟩
    · rw [if_neg fits]
      exact ⟨False.elim, fun compatible => fits compatible.2⟩
  · by_cases positive : 0 < slope
    · rw [affineCompatibleAges, if_neg zero, if_pos positive, intersectAgeInterval_iff]
      rw [div_le_iff₀ positive, le_div_iff₀ positive]
      simp only [mul_comm age slope]
      exact ⟨fun h => ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2]⟩,
        fun h => ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2]⟩⟩
    · have negative : slope < 0 := lt_of_le_of_ne (le_of_not_gt positive) zero
      rw [affineCompatibleAges, if_neg zero, if_neg positive, intersectAgeInterval_iff]
      rw [div_le_iff_of_neg' negative, le_div_iff_of_neg negative]
      simp only [mul_comm age slope]
      exact ⟨fun h => ⟨h.1, by linarith only [h.2.2], by linarith only [h.2.1]⟩,
        fun h => ⟨h.1, by linarith only [h.2.2], by linarith only [h.2.1]⟩⟩

def inverseAgeLaw (history : History) (inverse : Observation) (component : Component) : Affine :=
  let coefficient := -history.stateCoefficient
  let intercept := inverse.observedValue - history.forcingGain * inverse.forcing - history.preservation
  ⟨coefficient * component.state.slope, intercept + coefficient * component.state.intercept⟩

def inverseCompatibilityRadius (history : History) (inverse : Observation) (errors : IntegrationErrors) : ℚ :=
  inverse.observationError + history.forwardError + history.structuralError + errors.inverse

def inverseCompatibleAges (history : History) (inverse : Observation)
    (errors : IntegrationErrors) (component : Component) : Option Interval :=
  let law := inverseAgeLaw history inverse component
  affineCompatibleAges component.ageInterval law.slope law.intercept history.uplift
    (inverseCompatibilityRadius history inverse errors)

def inverseCompatibleMass (history : History) (inverse : Observation)
    (errors : IntegrationErrors) (component : Component) : ℚ :=
  match inverseCompatibleAges history inverse errors component with
  | none => 0
  | some ages => unnormalizedMass { component with ageInterval := ages }

def pointwiseModelConditionalCoverage (packet : Packet) : ℚ :=
  let mass := fun history => inverseCompatibleMass history packet.inverse packet.integrationErrors
  (mass packet.gradual packet.gradualEarly + mass packet.gradual packet.gradualLate +
    mass packet.rapid packet.rapidEarly + mass packet.rapid packet.rapidLate) /
  normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate

namespace Chronology

def baselineNormalizer (c : Chronology) : ℚ := c.priorA * c.likelihoodA + c.priorB * c.likelihoodB
def baselineWeightA (c : Chronology) : ℚ := c.priorA * c.likelihoodA / baselineNormalizer c
def baselineWeightB (c : Chronology) : ℚ := c.priorB * c.likelihoodB / baselineNormalizer c
def alternativeNormalizer (c : Chronology) : ℚ := c.alternativeA * c.likelihoodA + c.alternativeB * c.likelihoodB
def alternativeWeightA (c : Chronology) : ℚ := c.alternativeA * c.likelihoodA / alternativeNormalizer c
def alternativeWeightB (c : Chronology) : ℚ := c.alternativeB * c.likelihoodB / alternativeNormalizer c

def baselineAgeA (c : Chronology) : ℚ := baselineWeightA c * c.ageAA + baselineWeightB c * c.ageBA
def baselineAgeB (c : Chronology) : ℚ := baselineWeightA c * c.ageAB + baselineWeightB c * c.ageBB
def baselineState (c : Chronology) : ℚ := baselineWeightA c * c.stateA + baselineWeightB c * c.stateB
def alternativeAgeA (c : Chronology) : ℚ := alternativeWeightA c * c.ageAA + alternativeWeightB c * c.ageBA
def alternativeAgeB (c : Chronology) : ℚ := alternativeWeightA c * c.ageAB + alternativeWeightB c * c.ageBB
def alternativeState (c : Chronology) : ℚ := alternativeWeightA c * c.stateA + alternativeWeightB c * c.stateB

def predictionA (c : Chronology) : ℚ := c.ageCoefficient * c.ageAA + c.stateCoefficient * c.stateA + c.intercept
def predictionB (c : Chronology) : ℚ := c.ageCoefficient * c.ageBA + c.stateCoefficient * c.stateB + c.intercept
def predictionMean (c : Chronology) : ℚ := baselineWeightA c * predictionA c + baselineWeightB c * predictionB c

def baselineOrder (c : Chronology) : ℚ :=
  (if c.ageAA < c.ageAB then baselineWeightA c else 0) +
    (if c.ageBA < c.ageBB then baselineWeightB c else 0)

def analysisState (c : Chronology) : Interval :=
  ⟨min (baselineState c - c.stateError) (min (baselineState c) (alternativeState c) - c.stateError),
    max (baselineState c + c.stateError) (max (baselineState c) (alternativeState c) + c.stateError)⟩

/-- Every finite-mixture chronology claim is reconstructed, including the prior
alternative and the separate age/state/prediction integration-error channels. -/
def Valid (c : Chronology) : Prop :=
  0 < c.priorA ∧ 0 < c.priorB ∧ 0 < c.likelihoodA ∧ 0 < c.likelihoodB ∧
    0 ≤ c.alternativeA ∧ 0 ≤ c.alternativeB ∧ 0 < alternativeNormalizer c ∧
    0 < c.materialThreshold ∧ c.materialThreshold ≤ 1 / 2 ∧
    0 ≤ c.ageError ∧ 0 ≤ c.stateError ∧ 0 ≤ c.predictionError ∧
    c.claim.normalizer = baselineNormalizer c ∧
    c.claim.ageA = baselineAgeA c ∧ c.claim.ageB = baselineAgeB c ∧
    c.claim.ageAEnclosure = enclosure (baselineAgeA c) c.ageError ∧
    c.claim.ageBEnclosure = enclosure (baselineAgeB c) c.ageError ∧
    c.claim.stateMean = baselineState c ∧
    c.claim.stateEnclosure = enclosure (baselineState c) c.stateError ∧
    c.claim.retainedModes = ["a-before-b", "b-before-a"] ∧
    c.materialThreshold ≤ baselineWeightA c ∧ c.materialThreshold ≤ baselineWeightB c ∧
    c.claim.orderProbability = baselineOrder c ∧
    c.claim.predictionMean = predictionMean c ∧
    c.claim.predictionEnclosure =
      ⟨min (predictionA c) (predictionB c) - c.predictionError,
        max (predictionA c) (predictionB c) + c.predictionError⟩

end Chronology

def componentClaimCorrect (errors : IntegrationErrors) (totalMass : ℚ)
    (component : Component) (claim : ComponentClaim) : Prop :=
  let mass := unnormalizedMass component
  let ageMean := ageNumerator component / mass
  claim.weight = mass / totalMass ∧ claim.ageMean = ageMean ∧
    claim.ageEnclosure = enclosure ageMean errors.age ∧
    claim.stateMean = stateNumerator component / mass

def componentWellFormed (component : Component) : Prop :=
  component.ageInterval.lower < component.ageInterval.upper ∧
    0 ≤ component.prior.slope * component.ageInterval.lower + component.prior.intercept ∧
    0 ≤ component.prior.slope * component.ageInterval.upper + component.prior.intercept ∧
    0 ≤ component.likelihood.slope * component.ageInterval.lower + component.likelihood.intercept ∧
    0 ≤ component.likelihood.slope * component.ageInterval.upper + component.likelihood.intercept ∧
    0 < unnormalizedMass component

def componentIdentity (component : Component) (componentId historyId ageModeId : String)
    (lower upper : ℚ) : Prop :=
  component.componentId = componentId ∧ component.historyId = historyId ∧
    component.ageModeId = ageModeId ∧ component.ageInterval = ⟨lower, upper⟩

def historyClaimCorrect (history : History) (inverse heldOut : Observation)
    (state : Interval) (claim : HistoryClaim) : Prop :=
  claim.inverse = inverseEnclosure history inverse state 0 ∧
    claim.prediction = predictionEnclosure history heldOut state 0

def Packet.base (packet : Packet) : BasePacket :=
  ⟨packet.chronology, packet.gradual, packet.rapid, packet.inverse, packet.heldOut,
    packet.baseClaim⟩

def BasePacket.BaseValid (packet : BasePacket) : Prop :=
  packet.gradual.historyId = "gradual-uplift" ∧ packet.rapid.historyId = "rapid-uplift" ∧
    0 ≤ packet.gradual.forwardError ∧ 0 ≤ packet.gradual.structuralError ∧
    0 ≤ packet.rapid.forwardError ∧ 0 ≤ packet.rapid.structuralError ∧
    0 ≤ packet.inverse.observationError ∧ 0 ≤ packet.heldOut.observationError ∧
    packet.inverse.sourceDigest ≠ packet.heldOut.sourceDigest ∧
    packet.baseClaim.retainedHistories = ["gradual-uplift", "rapid-uplift"] ∧
    historyClaimCorrect packet.gradual packet.inverse packet.heldOut
      packet.chronology.analysisState packet.baseClaim.gradual ∧
    historyClaimCorrect packet.rapid packet.inverse packet.heldOut
      packet.chronology.analysisState packet.baseClaim.rapid ∧
    packet.baseClaim.globalInverse =
      ⟨min (inverseEnclosure packet.gradual packet.inverse packet.chronology.analysisState 0).lower
          (inverseEnclosure packet.rapid packet.inverse packet.chronology.analysisState 0).lower,
        max (inverseEnclosure packet.gradual packet.inverse packet.chronology.analysisState 0).upper
          (inverseEnclosure packet.rapid packet.inverse packet.chronology.analysisState 0).upper⟩ ∧
    packet.baseClaim.globalPrediction =
      ⟨min (predictionEnclosure packet.gradual packet.heldOut packet.chronology.analysisState 0).lower
          (predictionEnclosure packet.rapid packet.heldOut packet.chronology.analysisState 0).lower,
        max (predictionEnclosure packet.gradual packet.heldOut packet.chronology.analysisState 0).upper
          (predictionEnclosure packet.rapid packet.heldOut packet.chronology.analysisState 0).upper⟩

def Packet.BaseValid (packet : Packet) : Prop := packet.base.BaseValid

/-- Base replay returns newly computed enclosures, not the declared claim maps. -/
def baseHistoryResult (history : History) (inverse heldOut : Observation)
    (state : Interval) : HistoryResult :=
  let inverseResult := inverseEnclosure history inverse state 0
  let predictionResult := predictionEnclosure history heldOut state 0
  ⟨history.historyId, inverseResult, predictionResult,
    decide (nominalEnclosed history inverseResult),
    decide (overlaps predictionResult (observationInterval heldOut))⟩

def baseReplayResult (packet : BasePacket) : BaseReplayResult :=
  let gradual := baseHistoryResult packet.gradual packet.inverse packet.heldOut
    packet.chronology.analysisState
  let rapid := baseHistoryResult packet.rapid packet.inverse packet.heldOut
    packet.chronology.analysisState
  ⟨packet.chronology.analysisState,
    ⟨min gradual.inverse.lower rapid.inverse.lower, max gradual.inverse.upper rapid.inverse.upper⟩,
    ⟨min gradual.prediction.lower rapid.prediction.lower,
      max gradual.prediction.upper rapid.prediction.upper⟩,
    [packet.gradual.historyId, packet.rapid.historyId], [gradual, rapid],
    observationInterval packet.heldOut, gradual.heldOutCompatible || rapid.heldOutCompatible,
    decide (packet.inverse.sourceDigest ≠ packet.heldOut.sourceDigest)⟩

def Packet.ComponentsValid (packet : Packet) : Prop :=
  0 ≤ packet.integrationErrors.age ∧ 0 ≤ packet.integrationErrors.inverse ∧
    0 ≤ packet.integrationErrors.prediction ∧
    componentIdentity packet.gradualEarly "gradual-early" "gradual-uplift" "early" 0 1 ∧
    componentIdentity packet.gradualLate "gradual-late" "gradual-uplift" "late" 2 3 ∧
    componentIdentity packet.rapidEarly "rapid-early" "rapid-uplift" "early" 0 1 ∧
    componentIdentity packet.rapidLate "rapid-late" "rapid-uplift" "late" 2 3 ∧
    componentWellFormed packet.gradualEarly ∧ componentWellFormed packet.gradualLate ∧
    componentWellFormed packet.rapidEarly ∧ componentWellFormed packet.rapidLate ∧
    0 < normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate

def Packet.ContinuousClaimValid (packet : Packet) : Prop :=
  packet.continuousClaim.referenceNormalizer =
      normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate ∧
    packet.continuousClaim.referenceRetained =
      ["gradual-early", "gradual-late", "rapid-early", "rapid-late"] ∧
    packet.continuousClaim.retainedComponents =
      ["gradual-early", "gradual-late", "rapid-early", "rapid-late"] ∧
    componentClaimCorrect packet.integrationErrors
      (normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate)
      packet.gradualEarly packet.continuousClaim.claims.gradualEarly ∧
    componentClaimCorrect packet.integrationErrors
      (normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate)
      packet.gradualLate packet.continuousClaim.claims.gradualLate ∧
    componentClaimCorrect packet.integrationErrors
      (normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate)
      packet.rapidEarly packet.continuousClaim.claims.rapidEarly ∧
    componentClaimCorrect packet.integrationErrors
      (normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate)
      packet.rapidLate packet.continuousClaim.claims.rapidLate ∧
    packet.continuousClaim.claims.gradualEarly.inverse =
      inverseEnclosure packet.gradual packet.inverse (stateEnclosure packet.gradualEarly)
        packet.integrationErrors.inverse ∧
    packet.continuousClaim.claims.gradualEarly.prediction =
      predictionEnclosure packet.gradual packet.heldOut (stateEnclosure packet.gradualEarly)
        packet.integrationErrors.prediction ∧
    packet.continuousClaim.claims.gradualLate.inverse =
      inverseEnclosure packet.gradual packet.inverse (stateEnclosure packet.gradualLate)
        packet.integrationErrors.inverse ∧
    packet.continuousClaim.claims.gradualLate.prediction =
      predictionEnclosure packet.gradual packet.heldOut (stateEnclosure packet.gradualLate)
        packet.integrationErrors.prediction ∧
    packet.continuousClaim.claims.rapidEarly.inverse =
      inverseEnclosure packet.rapid packet.inverse (stateEnclosure packet.rapidEarly)
        packet.integrationErrors.inverse ∧
    packet.continuousClaim.claims.rapidEarly.prediction =
      predictionEnclosure packet.rapid packet.heldOut (stateEnclosure packet.rapidEarly)
        packet.integrationErrors.prediction ∧
    packet.continuousClaim.claims.rapidLate.inverse =
      inverseEnclosure packet.rapid packet.inverse (stateEnclosure packet.rapidLate)
        packet.integrationErrors.inverse ∧
    packet.continuousClaim.claims.rapidLate.prediction =
      predictionEnclosure packet.rapid packet.heldOut (stateEnclosure packet.rapidLate)
        packet.integrationErrors.prediction ∧
    packet.continuousClaim.coverage = modelConditionalCoverage packet

instance (c : Chronology) : Decidable c.Valid := by
  unfold Chronology.Valid
  infer_instance

instance (history : History) (inverse heldOut : Observation) (state : Interval)
    (claim : HistoryClaim) : Decidable (historyClaimCorrect history inverse heldOut state claim) := by
  unfold historyClaimCorrect
  infer_instance

instance (component : Component) : Decidable (componentWellFormed component) := by
  unfold componentWellFormed
  infer_instance

instance (component : Component) (componentId historyId ageModeId : String) (lower upper : ℚ) :
    Decidable (componentIdentity component componentId historyId ageModeId lower upper) := by
  unfold componentIdentity
  infer_instance

instance (errors : IntegrationErrors) (totalMass : ℚ) (component : Component)
    (claim : ComponentClaim) : Decidable (componentClaimCorrect errors totalMass component claim) := by
  unfold componentClaimCorrect
  infer_instance

instance (packet : BasePacket) : Decidable packet.BaseValid := by
  unfold BasePacket.BaseValid
  infer_instance

instance (packet : Packet) : Decidable packet.BaseValid := by
  unfold Packet.BaseValid
  infer_instance

instance (packet : Packet) : Decidable packet.ComponentsValid := by
  unfold Packet.ComponentsValid
  infer_instance

instance (packet : Packet) : Decidable packet.ContinuousClaimValid := by
  unfold Packet.ContinuousClaimValid
  infer_instance

def Packet.continuousClaimValidBool (packet : Packet) : Bool :=
  let totalMass := normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate
  [
    decide (packet.continuousClaim.referenceNormalizer = totalMass),
    decide (packet.continuousClaim.referenceRetained =
      ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]),
    decide (packet.continuousClaim.retainedComponents =
      ["gradual-early", "gradual-late", "rapid-early", "rapid-late"]),
    decide (componentClaimCorrect packet.integrationErrors totalMass
      packet.gradualEarly packet.continuousClaim.claims.gradualEarly),
    decide (componentClaimCorrect packet.integrationErrors totalMass
      packet.gradualLate packet.continuousClaim.claims.gradualLate),
    decide (componentClaimCorrect packet.integrationErrors totalMass
      packet.rapidEarly packet.continuousClaim.claims.rapidEarly),
    decide (componentClaimCorrect packet.integrationErrors totalMass
      packet.rapidLate packet.continuousClaim.claims.rapidLate),
    decide (packet.continuousClaim.claims.gradualEarly.inverse =
      inverseEnclosure packet.gradual packet.inverse (stateEnclosure packet.gradualEarly)
        packet.integrationErrors.inverse),
    decide (packet.continuousClaim.claims.gradualEarly.prediction =
      predictionEnclosure packet.gradual packet.heldOut (stateEnclosure packet.gradualEarly)
        packet.integrationErrors.prediction),
    decide (packet.continuousClaim.claims.gradualLate.inverse =
      inverseEnclosure packet.gradual packet.inverse (stateEnclosure packet.gradualLate)
        packet.integrationErrors.inverse),
    decide (packet.continuousClaim.claims.gradualLate.prediction =
      predictionEnclosure packet.gradual packet.heldOut (stateEnclosure packet.gradualLate)
        packet.integrationErrors.prediction),
    decide (packet.continuousClaim.claims.rapidEarly.inverse =
      inverseEnclosure packet.rapid packet.inverse (stateEnclosure packet.rapidEarly)
        packet.integrationErrors.inverse),
    decide (packet.continuousClaim.claims.rapidEarly.prediction =
      predictionEnclosure packet.rapid packet.heldOut (stateEnclosure packet.rapidEarly)
        packet.integrationErrors.prediction),
    decide (packet.continuousClaim.claims.rapidLate.inverse =
      inverseEnclosure packet.rapid packet.inverse (stateEnclosure packet.rapidLate)
        packet.integrationErrors.inverse),
    decide (packet.continuousClaim.claims.rapidLate.prediction =
      predictionEnclosure packet.rapid packet.heldOut (stateEnclosure packet.rapidLate)
        packet.integrationErrors.prediction),
    decide (packet.continuousClaim.coverage = modelConditionalCoverage packet)
  ].all (fun check => check)

def BasePacket.validBool (packet : BasePacket) : Bool :=
  decide packet.chronology.Valid && decide packet.BaseValid

def BasePacket.Valid (packet : BasePacket) : Prop := packet.validBool = true

instance (packet : BasePacket) : Decidable packet.Valid := by
  unfold BasePacket.Valid
  infer_instance

/-- Semantic admission is Boolean composition of independently decidable native
chronology, discrete-history, component-integrity and continuous-claim checks. -/
def Packet.validBool (packet : Packet) : Bool :=
  decide packet.chronology.Valid && decide packet.BaseValid &&
    decide packet.ComponentsValid && packet.continuousClaimValidBool

def Packet.Valid (packet : Packet) : Prop := packet.validBool = true

instance (packet : Packet) : Decidable packet.Valid := by
  unfold Packet.Valid
  infer_instance

def replayResult (packet : Packet) : ReplayResult :=
  let components := componentResults packet
  ⟨packet.chronology.analysisState, packet.baseClaim.globalInverse, packet.baseClaim.globalPrediction,
    packet.baseClaim.retainedHistories, packet.continuousClaim.retainedComponents,
    normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate,
    modelConditionalCoverage packet, components, observationInterval packet.heldOut,
    components.any (fun component => component.heldOutCompatible),
    decide (packet.inverse.sourceDigest ≠ packet.heldOut.sourceDigest),
    pointwiseModelConditionalCoverage packet⟩

#print axioms affineCompatibleAges_iff

end SciCert.UQ.HistoricalUQ
