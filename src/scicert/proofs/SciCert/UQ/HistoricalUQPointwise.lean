import SciCert.UQ.HistoricalUQSource
import SciCert.Statistics.ScientificChainContinuousAge

/-! Real-age meaning of the pointwise compatibility field of a historical certificate. -/
namespace SciCert.UQ.HistoricalUQPointwise

open MeasureTheory SciCert.Wire
open HistoricalUQ

def realAges : Option Interval → Set ℝ
  | none => ∅
  | some ages => Set.Icc (ages.lower : ℝ) (ages.upper : ℝ)

private theorem real_intersection_iff
    (domain : Interval) (left right : ℚ) (age : ℝ) :
    age ∈ realAges (intersectAgeInterval domain left right) ↔
      age ∈ realAges (some domain) ∧ (left : ℝ) ≤ age ∧ age ≤ (right : ℝ) := by
  unfold intersectAgeInterval
  dsimp only
  by_cases ordered : max domain.lower left ≤ min domain.upper right
  · rw [if_pos ordered]
    simp only [realAges, Set.mem_Icc, Rat.cast_max, Rat.cast_min, max_le_iff, le_min_iff]
    tauto
  · rw [if_neg ordered]
    simp only [realAges, Set.mem_empty_iff_false, Set.mem_Icc]
    refine ⟨False.elim, fun h => ordered ?_⟩
    have endpoints :
        ((max domain.lower left : ℚ) : ℝ) ≤ ((min domain.upper right : ℚ) : ℝ) := by
      simpa only [Rat.cast_max, Rat.cast_min] using
        (max_le h.1.1 h.2.1).trans (le_min h.1.2 h.2.2)
    exact_mod_cast endpoints

theorem real_affineCompatibleAges_iff
    (domain : Interval) (slope intercept nominal radius : ℚ) (age : ℝ) :
    age ∈ realAges (affineCompatibleAges domain slope intercept nominal radius) ↔
      age ∈ realAges (some domain) ∧
        (nominal : ℝ) - radius ≤ (slope : ℝ) * age + intercept ∧
        (slope : ℝ) * age + intercept ≤ (nominal : ℝ) + radius := by
  by_cases zero : slope = 0
  · subst slope
    have fitsCast :
        ((nominal : ℝ) - radius ≤ (intercept : ℝ) ∧ (intercept : ℝ) ≤ (nominal : ℝ) + radius) ↔
        (nominal - radius ≤ intercept ∧ intercept ≤ nominal + radius) := by
      constructor <;> intro h <;> exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    simp only [affineCompatibleAges, Rat.cast_zero, zero_mul, zero_add, fitsCast]
    by_cases fits : nominal - radius ≤ intercept ∧ intercept ≤ nominal + radius
    · rw [if_pos fits]
      exact ⟨fun inDomain => ⟨inDomain, fits⟩, And.left⟩
    · rw [if_neg fits]
      simp only [realAges]
      exact ⟨False.elim, fun compatible => fits compatible.2⟩
  · by_cases positive : 0 < slope
    · have positiveReal : 0 < (slope : ℝ) := by exact_mod_cast positive
      rw [affineCompatibleAges, if_neg zero, if_pos positive, real_intersection_iff]
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add]
      rw [div_le_iff₀ positiveReal, le_div_iff₀ positiveReal]
      simp only [mul_comm age (slope : ℝ)]
      exact ⟨fun h => ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2]⟩,
        fun h => ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2]⟩⟩
    · have negative : slope < 0 := lt_of_le_of_ne (le_of_not_gt positive) zero
      have negativeReal : (slope : ℝ) < 0 := by exact_mod_cast negative
      rw [affineCompatibleAges, if_neg zero, if_neg positive, real_intersection_iff]
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add]
      rw [div_le_iff_of_neg' negativeReal, le_div_iff_of_neg negativeReal]
      simp only [mul_comm age (slope : ℝ)]
      exact ⟨fun h => ⟨h.1, by linarith only [h.2.2], by linarith only [h.2.1]⟩,
        fun h => ⟨h.1, by linarith only [h.2.2], by linarith only [h.2.1]⟩⟩

def compatibilityEvent (history : History) (inverse : Observation)
    (errors : IntegrationErrors) (component : Component) : Set ℝ :=
  let law := inverseAgeLaw history inverse component
  let radius : ℝ := inverseCompatibilityRadius history inverse errors
  {age | age ∈ realAges (some component.ageInterval) ∧
    (history.uplift : ℝ) - radius ≤ (law.slope : ℝ) * age + law.intercept ∧
    (law.slope : ℝ) * age + law.intercept ≤ (history.uplift : ℝ) + radius}

theorem real_compatibilityEvent (history : History) (inverse : Observation)
    (errors : IntegrationErrors) (component : Component) :
    realAges (inverseCompatibleAges history inverse errors component) =
      compatibilityEvent history inverse errors component := by
  ext age
  exact real_affineCompatibleAges_iff component.ageInterval
    (inverseAgeLaw history inverse component).slope (inverseAgeLaw history inverse component).intercept
    history.uplift (inverseCompatibilityRadius history inverse errors) age

noncomputable def fittedDensity (component : Component) (age : ℝ) : ℝ :=
  ((component.prior.slope : ℝ) * age + component.prior.intercept) *
    ((component.likelihood.slope : ℝ) * age + component.likelihood.intercept)

private theorem mass_integral (component : Component)
    (ordered : component.ageInterval.lower ≤ component.ageInterval.upper) :
    (unnormalizedMass component : ℝ) =
      ∫ age in realAges (some component.ageInterval), fittedDensity component age := by
  have realOrdered : (component.ageInterval.lower : ℝ) ≤ (component.ageInterval.upper : ℝ) := by
    exact_mod_cast ordered
  have mass := SciCert.Statistics.ScientificChainContinuousAge.affine_density_mass_integral component
  simpa only [realAges, fittedDensity, intervalIntegral.integral_of_le realOrdered,
    integral_Icc_eq_integral_Ioc] using mass

theorem inverseCompatibleMass_integral (history : History) (inverse : Observation)
    (errors : IntegrationErrors) (component : Component)
    (ordered : component.ageInterval.lower ≤ component.ageInterval.upper) :
    (inverseCompatibleMass history inverse errors component : ℝ) =
      ∫ age in compatibilityEvent history inverse errors component, fittedDensity component age := by
  rw [← real_compatibilityEvent]
  cases found : inverseCompatibleAges history inverse errors component with
  | none => simp [inverseCompatibleMass, found, realAges]
  | some ages =>
    have clipped : ages.lower ≤ ages.upper :=
      affineCompatibleAges_ordered ordered (by simpa only [inverseCompatibleAges] using found)
    simpa only [inverseCompatibleMass, found, fittedDensity] using
      mass_integral { component with ageInterval := ages } clipped

noncomputable def evidenceIntegral (packet : Packet) : ℝ :=
  let mass := fun (component : Component) =>
    ∫ age in realAges (some component.ageInterval), fittedDensity component age
  mass packet.gradualEarly + mass packet.gradualLate + mass packet.rapidEarly + mass packet.rapidLate

noncomputable def posteriorEventProbability (packet : Packet) : ℝ :=
  let mass := fun (history : History) (component : Component) =>
    ∫ age in compatibilityEvent history packet.inverse packet.integrationErrors component,
      fittedDensity component age
  (mass packet.gradual packet.gradualEarly + mass packet.gradual packet.gradualLate +
    mass packet.rapid packet.rapidEarly + mass packet.rapid packet.rapidLate) / evidenceIntegral packet

theorem pointwise_model_conditional_coverage (packet : Packet) (valid : packet.Valid) :
    0 < evidenceIntegral packet ∧
    (pointwiseModelConditionalCoverage packet : ℝ) = posteriorEventProbability packet := by
  have components : packet.ComponentsValid := by
    simp only [Packet.Valid, Packet.validBool, Bool.and_eq_true, decide_eq_true_eq] at valid
    tauto
  rcases components with ⟨_, _, _, _, _, _, _, gradualEarly, gradualLate, rapidEarly, rapidLate, positive⟩
  have denominator :
      (normalizer packet.gradualEarly packet.gradualLate packet.rapidEarly packet.rapidLate : ℝ) =
        evidenceIntegral packet := by
    simp only [normalizer, Rat.cast_add, evidenceIntegral,
      mass_integral packet.gradualEarly gradualEarly.1.le, mass_integral packet.gradualLate gradualLate.1.le,
      mass_integral packet.rapidEarly rapidEarly.1.le, mass_integral packet.rapidLate rapidLate.1.le]
  refine ⟨by rw [← denominator]; exact_mod_cast positive, ?_⟩
  simp only [pointwiseModelConditionalCoverage, posteriorEventProbability, Rat.cast_div, Rat.cast_add, denominator,
    inverseCompatibleMass_integral packet.gradual packet.inverse packet.integrationErrors _ gradualEarly.1.le,
    inverseCompatibleMass_integral packet.gradual packet.inverse packet.integrationErrors _ gradualLate.1.le,
    inverseCompatibleMass_integral packet.rapid packet.inverse packet.integrationErrors _ rapidEarly.1.le,
    inverseCompatibleMass_integral packet.rapid packet.inverse packet.integrationErrors _ rapidLate.1.le]

def OriginalEventMeaning (bytes : List UInt8) (limits : Limits) (coverage : ℚ) : Prop :=
  ∃ source decoded, Grammar.ByteDocument bytes source ∧ Grammar.Admissible limits bytes source ∧
    HistoricalUQSource.decodePacket source = some decoded ∧ decoded.Valid ∧
    0 < evidenceIntegral decoded ∧ (coverage : ℝ) = posteriorEventProbability decoded

theorem original_event_meaning {bytes limits requested}
    (meaning : HistoricalUQSource.Meaning bytes limits requested) :
    OriginalEventMeaning bytes limits requested.pointwiseCoverage := by
  obtain ⟨source, decoded, grammar, resources, read, valid, coverage⟩ := meaning.pointwise_coverage
  obtain ⟨positive, probability⟩ := pointwise_model_conditional_coverage decoded valid
  exact ⟨source, decoded, grammar, resources, read, valid, positive, by rw [← coverage]; exact probability⟩

def historicalField : Value → Option Value
  | .object fields => Fields.field? fields "historical_uq"
  | _ => none

def decodeNestedCoverage (value : Value) : Option ℚ := do
  let historical ← historicalField value
  let packet ← HistoricalUQSource.decodeValidPacket historical
  return pointwiseModelConditionalCoverage packet

def NestedEventMeaning (bytes : List UInt8) (limits : Limits) (coverage : ℚ) : Prop :=
  ∃ source historical decoded, Grammar.ByteDocument bytes source ∧ Grammar.Admissible limits bytes source ∧
    historicalField source = some historical ∧ HistoricalUQSource.decodePacket historical = some decoded ∧
    decoded.Valid ∧ 0 < evidenceIntegral decoded ∧ (coverage : ℝ) = posteriorEventProbability decoded

/-- Bind the fitted event to the historical certificate inside the original identification document. -/
theorem original_nested_event_meaning {bytes limits coverage}
    (accepted : Fields.decodeBytes decodeNestedCoverage bytes limits = some coverage) :
    NestedEventMeaning bytes limits coverage := by
  obtain ⟨source, grammar, resources, result⟩ := Fields.decodeBytes_sound accepted
  unfold decodeNestedCoverage at result
  obtain ⟨historical, field, nested⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨decoded, valid, same⟩ := Option.bind_eq_some_iff.mp nested
  have exactCoverage : pointwiseModelConditionalCoverage decoded = coverage := Option.some.inj same
  obtain ⟨read, admitted⟩ := HistoricalUQSource.decodeValidPacket_spec valid
  obtain ⟨positive, probability⟩ := pointwise_model_conditional_coverage decoded admitted
  exact ⟨source, historical, decoded, grammar, resources, field, read, admitted, positive,
    by rw [← exactCoverage]; exact probability⟩

#print axioms real_affineCompatibleAges_iff
#print axioms inverseCompatibleMass_integral
#print axioms original_event_meaning
#print axioms original_nested_event_meaning

end SciCert.UQ.HistoricalUQPointwise
