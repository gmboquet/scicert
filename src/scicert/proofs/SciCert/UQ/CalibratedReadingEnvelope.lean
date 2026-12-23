import SciCert.UQ.AffineReadingEnvelopeIntegral
import SciCert.UQ.CalibratedPredictiveMeasure

/-! Integrated lower and upper masses of a fresh instrument event. A likelihood
piece and the future calibrated reading are functions of one physical point.
Each complementary bound subtracts from the same fitted likelihood integral. -/
namespace SciCert.UQ.CalibratedReadingEnvelope

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open AffineLikelihoodIntegral (Component Observation jointEnvelope jointEnvelope_nonnegative triangular weightedComponents)
open AffineReadingEnvelopeIntegral (envelope)
open CalibratedPolygonPosterior (LocalSensor likelihoodObservation)
open CalibratedPredictiveMeasure (Cell Masses CellRule CellRuleSound CellRuleSoundAE X)
open TriangularReadingPrediction (probability)
open ProxyCalibration (inside)

private structure Side where
  mass : ℚ
  lower : ℚ
  upper : ℚ

private def Side.edge (b : Side) (upper : Bool) := if upper then b.upper else b.lower

private def piece (sensor : LocalSensor) (width : ℚ) (band : Band) (high : Bool) (c : Component) :=
  AffineReadingEnvelopeIntegral.integral c.1 c.2 sensor.nominal sensor.radius width band high

private def side (r : Region) (obs : List Observation) (sensor : LocalSensor) (width : ℚ) (band : Band)
    (upper : Bool) : Option Side := do
  let plan := triangular r obs upper
  guard (plan.regions.all Region.verified)
  let lo ← weightedComponents (piece sensor width band false) plan.components
  let hi ← (if sensor.radius = 0 then some lo else weightedComponents (piece sensor width band true) plan.components)
  return ⟨plan.mass,lo,hi⟩

private def exactFit (obs : List Observation) := obs.all fun o => o.radius == 0

def cellMasses : CellRule := fun name width band c => do
  let sensor ← c.2.find? (fun s => !s.fitted && s.name == name)
  guard (0 ≤ sensor.radius)
  let obs := (c.2.filter LocalSensor.fitted).map likelihoodObservation
  let lo ← side c.1 obs sensor width band false
  let hi ← (if exactFit obs then some lo else side c.1 obs sensor width band true)
  return ⟨(lo.mass,hi.mass),(lo.lower,hi.upper),(lo.mass-lo.upper,hi.mass-hi.lower)⟩

noncomputable section

private def Integral (r : Region) (f : X → ℝ) (q : ℚ) : Prop :=
  IntegrableOn f (domain r.rows) ∧ (q : ℝ) = ∫ x in domain r.rows, f x

private def weight (s : LocalSensor) (width : ℚ) (band : Band) (upper : Bool) (x : X) : ℝ :=
  envelope s.radius width band upper (s.nominal.realValue x)

private theorem guard_passed {p : Prop} [Decidable p] {u : Unit} (accepted : (guard p : Option Unit) = some u) : p := by
  by_contra missing
  simp [guard,missing] at accepted

private theorem side_sound (r : Region) (obs : List Observation) (sensor : LocalSensor) (width : ℚ)
    (band : Band) (upper : Bool) {s : Side} (accepted : side r obs sensor width band upper = some s)
    (valid : ∀ o ∈ obs, 0 < o.width ∧ 0 ≤ o.radius) (hr : 0 ≤ sensor.radius) (hw : 0 < width)
    (ordered : band.1 ≤ band.2) :
    Integral r (jointEnvelope obs upper) s.mass ∧
    ∀ high, Integral r (fun x => weight sensor width band high x * jointEnvelope obs upper x) (s.edge high) := by
  unfold side at accepted
  obtain ⟨_,checked,next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨lo,lower,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨hi,higher,finish⟩ := Option.bind_eq_some_iff.mp next
  let plan := triangular r obs upper
  have geometry : plan.regions.all Region.verified = true := guard_passed checked
  have shape : (⟨plan.mass,lo,hi⟩ : Side) = s := Option.some.inj finish
  subst s
  refine ⟨AffineLikelihoodIntegral.triangular_integral r obs upper valid (List.all_eq_true.mp geometry),?_⟩
  have integrates (high : Bool) (q : ℚ) (run : weightedComponents (piece sensor width band high) plan.components = some q) :
      Integral r (fun x => weight sensor width band high x * jointEnvelope obs upper x) q := by
    refine AffineLikelihoodIntegral.weighted_triangular_integral r obs upper (weight sensor width band high)
      (piece sensor width band high) valid (List.all_eq_true.mp geometry) ?_ run
    intro c member value computed
    have region := List.all_eq_true.mp geometry c.1 (AffineLikelihoodIntegral.expand_records _ r member)
    exact ⟨AffineReadingEnvelopeIntegral.integrable_on c.1 c.2 sensor.nominal sensor.radius width band high
      hw ordered (Region.integrable region c.2),
      AffineReadingEnvelopeIntegral.integral_sound c.1 c.2 sensor.nominal sensor.radius width band high
        computed hr hw ordered⟩
  intro high
  cases high with
  | false => exact integrates false lo lower
  | true =>
    by_cases exactCenter : sensor.radius = 0
    · have same : lo = hi := by simpa [exactCenter] using higher
      simpa only [Side.edge,if_true,← same,weight,exactCenter,AffineReadingEnvelopeIntegral.envelope_zero]
        using integrates false lo lower
    · exact integrates true hi (by simpa only [if_neg exactCenter] using higher)

private theorem exact_fit_envelopes (obs : List Observation) (checked : exactFit obs = true) :
    jointEnvelope obs true = jointEnvelope obs false := by
  funext x
  unfold jointEnvelope
  apply congrArg List.prod
  apply List.map_congr_left
  intro o member
  have zero : o.radius = 0 := beq_iff_eq.mp (List.all_eq_true.mp checked o member)
  simp [Observation.envelope,zero,abs_nonneg]

private theorem complement_integral {r : Region} {f g : X → ℝ} {z a : ℚ}
    (total : Integral r f z) (part : Integral r (fun x => g x * f x) a) :
    Integral r (fun x => (1-g x)*f x) (z-a) := by
  have eq : (fun x => (1-g x)*f x) = fun x => f x - g x*f x := by funext x; ring
  rw [eq]
  exact ⟨total.1.sub part.1,by rw [Rat.cast_sub,total.2,part.2,integral_sub total.1 part.1]⟩

private theorem enclose {r : Region} {f lower upper : X → ℝ} {lo hi : ℚ}
    (l : Integral r lower lo) (h : Integral r upper hi) (fi : IntegrableOn f (domain r.rows))
    (points : ∀ᵐ x ∂(volume.restrict (domain r.rows)), lower x ≤ f x ∧ f x ≤ upper x) :
    inside (lo,hi) (∫ x in domain r.rows, f x) := by
  change (lo : ℝ) ≤ _ ∧ _ ≤ (hi : ℝ)
  rw [l.2,h.2]
  exact ⟨integral_mono_ae l.1 fi (points.mono fun _ p => p.1),
    integral_mono_ae fi h.1 (points.mono fun _ p => p.2)⟩

theorem cell_sound_ae : CellRuleSoundAE cellMasses := by
  intro base ps c member name width band hw ordered f observable target realizes law nonnegative fi ai bi raw accepted
  unfold cellMasses at accepted
  obtain ⟨sensor,found,next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,radius,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨lo,lower,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨hi,higher,finish⟩ := Option.bind_eq_some_iff.mp next
  have hr : 0 ≤ sensor.radius := guard_passed radius
  have shape : (⟨(lo.mass,hi.mass),(lo.lower,hi.upper),(lo.mass-lo.upper,hi.mass-hi.lower)⟩ : Masses) = raw :=
    Option.some.inj finish
  subst raw
  obtain ⟨readings,roster,valid,errors,agree⟩ := law
  let obs := readings.map AffineLikelihoodIntegral.Realization.observation
  have fitted (o : Observation) (mem : o ∈ obs) : 0 < o.width ∧ 0 ≤ o.radius := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    exact valid s hs
  rw [← roster] at lower higher
  have l := side_sound c.1 obs sensor width band false lower fitted hr hw ordered
  have h : Integral c.1 (jointEnvelope obs true) hi.mass ∧ ∀ high, Integral c.1
      (fun x => weight sensor width band high x * jointEnvelope obs true x) (hi.edge high) := by
    by_cases fixed : exactFit obs = true
    · have same : lo = hi := by
        change (if exactFit obs then some lo else side c.1 obs sensor width band true) = some hi at higher
        simpa [fixed] using higher
      rw [← same,exact_fit_envelopes obs fixed]
      exact l
    · refine side_sound c.1 obs sensor width band true ?_ fitted hr hw ordered
      change (if exactFit obs then some lo else side c.1 obs sensor width band true) = some hi at higher
      simpa only [if_neg fixed] using higher
  have selected : CalibratedMomentMeasure.localForm target (some name) c.2 = some (sensor.nominal,sensor.radius) := by
    simp [CalibratedMomentMeasure.localForm,found]
  have error := CalibratedMomentMeasure.form_error_ae base ps target (some name) observable realizes c member selected
  have likelihood : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), jointEnvelope obs false x ≤ f x ∧
      f x ≤ jointEnvelope obs true x := by
    filter_upwards [errors,agree] with x hx same
    rw [← same]
    exact AffineLikelihoodIntegral.realizedLikelihood_enclosed readings x (fun s hs => (valid s hs).1) hx
  let p := fun x => probability width band.1 band.2 (observable x)
  have centers : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), weight sensor width band false x ≤ p x ∧
      p x ≤ weight sensor width band true x := by
    filter_upwards [error] with x hx
    exact AffineReadingEnvelopeIntegral.encloses sensor.radius width band hr hw ordered _ _ hx
  have unit (high : Bool) (x : X) : 0 ≤ weight sensor width band high x ∧ weight sensor width band high x ≤ 1 :=
    AffineReadingEnvelopeIntegral.envelope_mem_unit sensor.radius width band high hw ordered (sensor.nominal.realValue x)
  refine ⟨enclose l.1 h.1 fi likelihood,enclose (l.2 false) (h.2 true) ai ?_,
    enclose (complement_integral l.1 (l.2 true)) (complement_integral h.1 (h.2 false)) bi ?_⟩
  · filter_upwards [centers,likelihood] with x hp hz
    exact ⟨mul_le_mul hp.1 hz.1 (jointEnvelope_nonnegative obs false x) ((unit false x).1.trans hp.1),
      mul_le_mul hp.2 hz.2 (nonnegative x) (unit true x).1⟩
  · filter_upwards [centers,likelihood] with x hp hz
    exact ⟨mul_le_mul (sub_le_sub_left hp.2 1) hz.1 (jointEnvelope_nonnegative obs false x)
        (sub_nonneg.mpr (hp.2.trans (unit true x).2)),
      mul_le_mul (sub_le_sub_left hp.1 1) hz.2 (nonnegative x) (sub_nonneg.mpr (unit false x).2)⟩

theorem cell_sound : CellRuleSound cellMasses := by
  intro base ps c member name width band hw ordered f observable target realizes law nonnegative fi ai bi raw accepted
  exact cell_sound_ae base ps c member name width band hw ordered f observable target realizes.ae
    law nonnegative fi ai bi accepted

#print axioms cell_sound
#print axioms cell_sound_ae
end
end SciCert.UQ.CalibratedReadingEnvelope
