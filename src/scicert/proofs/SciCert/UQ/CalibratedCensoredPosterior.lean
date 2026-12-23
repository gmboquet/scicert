import SciCert.UQ.CalibratedJointPredictionMeasure

/-! An observed interval rectangle updates the original fitted evidence and
both parts of the target event on a common physical calibration partition. -/
namespace SciCert.UQ.CalibratedCensoredPosterior

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open AffineEventIntegral (BandReplay)
open CalibratedPolygonPosterior (Sensor Response PreparedSensor partitionCalibration replayCalibrationCell)
open CalibratedPredictiveMeasure (Cell CellRule Masses Enclosed weighted weight_bound opposite)
open CalibratedForecastInstruments (Instrument Point bands InstrumentValid)
open CalibratedPosteriorMeasure
open CoupledJointPredictionLaw (Coupling frechet)
open ProxyCalibration (inside)
open CalibratedMomentMeasure (RepresentsAE)

/-- Each fitted target mass is multiplied by the probability band of the
same observed rectangle on this cell. The complement refers to the target. -/
def cellMassesFor (hit : Bool) (target : Response) (event : Band) (qs : List Instrument) : CellRule := fun _ _ _ c => do
  let entries ← bands c qs
  let fit := replayCalibrationCell target event c
  guard ((c.1.verified && (fit.lower.2 ++ fit.upper.2).all Region.verified) = true)
  let joint := if hit then frechet entries else opposite (frechet entries)
  let mass := fun (k : BandReplay → ℚ) => weighted (k fit.lower.1,k fit.upper.1) joint
  return ⟨mass BandReplay.evidence,mass BandReplay.event,mass BandReplay.complement⟩

abbrev cellMasses := cellMassesFor true

def registeredQuery (registered : List Sensor) (qs : List Instrument) : Prop :=
  1 ≤ qs.length ∧ qs.length ≤ 8 ∧ (qs.map Instrument.name).Nodup ∧
    ∀ q ∈ qs, 0 < q.width ∧ q.interval.1 ≤ q.interval.2 ∧
      ((registered.filter (fun s => s.name == q.name)).map fun s => (s.fitted,s.instrumentWidth)) = [(false,q.width)]

instance (registered : List Sensor) (qs : List Instrument) : Decidable (registeredQuery registered qs) := by
  unfold registeredQuery
  infer_instance

def replayFor (hit : Bool) (base : Region) (registered : List Sensor) (target : Response) (event : Band) (qs : List Instrument) :
    Option Masses := do
  guard (registeredQuery registered qs)
  let first ← qs.head?
  CalibratedPredictiveMeasure.replay base registered first.name first.width first.interval (cellMassesFor hit target event qs)

abbrev replay := replayFor true

theorem replay_registered {base registered target event qs out} (run : replay base registered target event qs = some out) :
    registeredQuery registered qs := by
  by_contra bad
  simp [replay,replayFor,guard,bad] at run

noncomputable section

def outcomeChance {Z : Type*} [MeasurableSpace Z] {qs centers}
    (hit : Bool) (joint : Coupling (Z := Z) qs centers) (z : Z) : ℝ :=
  if hit then joint.chance z else 1-joint.chance z

theorem outcomeChance_measurable {Z : Type*} [MeasurableSpace Z] {qs centers}
    (hit : Bool) (joint : Coupling (Z := Z) qs centers) : Measurable (outcomeChance hit joint) := by
  cases hit
  · exact measurable_const.sub joint.measured
  · exact joint.measured

theorem outcomeChance_unit {Z : Type*} [MeasurableSpace Z] {qs centers}
    (hit : Bool) (joint : Coupling (Z := Z) qs centers) (z : Z) :
    0 ≤ outcomeChance hit joint z ∧ outcomeChance hit joint z ≤ 1 := by
  cases hit
  · exact ⟨sub_nonneg.mpr (joint.unit z).2,sub_le_self _ (joint.unit z).1⟩
  · exact joint.unit z

theorem cell_outcome_sound (hit : Bool) (base : Region) (ps : List (PreparedSensor base)) (c : Cell)
    (member : c ∈ (partitionCalibration ps base).components)
    (target : Response) (event : Band) (qs : List Instrument) (centers : String → Point → ℝ)
    (joint : Coupling qs centers) (actual f : Point → ℝ) (model : CellLikelihood c f)
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE base (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    (measurable : MeasurableSet (targetEvent actual event))
    (error : ∀ x ∈ domain c.1.rows, |actual x-target.nominal.realValue x| ≤ (target.radius : ℝ))
    (nonnegative : ∀ x, 0 ≤ f x) (fi : IntegrableOn f (domain c.1.rows))
    (ji : IntegrableOn (fun x => outcomeChance hit joint x * f x) (domain c.1.rows))
    {name width band raw} (run : cellMassesFor hit target event qs name width band c = some raw) :
    let g := fun x => outcomeChance hit joint x * f x
    let t := targetEvent actual event
    Enclosed raw (∫ x in domain c.1.rows, g x) (∫ x in domain c.1.rows, t.indicator g x)
      (∫ x in domain c.1.rows, tᶜ.indicator g x) := by
  obtain ⟨entries,decoded,more⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,pass,finish⟩ := Option.bind_eq_some_iff.mp more
  let fit := replayCalibrationCell target event c
  let b := if hit then frechet entries else opposite (frechet entries)
  let r := fun (k : BandReplay → ℚ) => (k fit.lower.1,k fit.upper.1)
  have verified : (c.1.verified && (fit.lower.2 ++ fit.upper.2).all Region.verified) = true := by
    by_contra bad
    change (guard ((c.1.verified && (fit.lower.2 ++ fit.upper.2).all Region.verified) = true) : Option Unit) = some _ at pass
    simp only [guard,bad,if_false] at pass
    contradiction
  obtain ⟨geometry,traces⟩ := Bool.and_eq_true_iff.mp verified
  have original := replayCalibrationCell_enclosed c target event actual f measurable fi model error (List.all_eq_true.mp traces)
  obtain ⟨originalUnit,originalChance⟩ := CalibratedJointPredictionMeasure.chance_bounds qs ps c member centers joint target
    geometry valid represented decoded
  have hb : CalibratedForecastInstruments.unitBand b := by
    cases hit
    · exact ⟨sub_nonneg.mpr originalUnit.2.2,sub_le_sub_left originalUnit.2.1 1,
        sub_le_self _ originalUnit.1⟩
    · exact originalUnit
  have pointwise : ∀ᵐ x ∂volume.restrict (domain c.1.rows), inside b (outcomeChance hit joint x) := by
    cases hit
    · exact originalChance.mono fun x h => by
        change inside (opposite (frechet entries)) (1-joint.chance x)
        simp only [opposite,inside,Rat.cast_sub,Rat.cast_one]
        exact ⟨sub_le_sub_left h.2 1,sub_le_sub_left h.1 1⟩
    · exact originalChance
  have source : (⟨weighted (r BandReplay.evidence) b,weighted (r BandReplay.event) b,
    weighted (r BandReplay.complement) b⟩ : Masses) = raw := Option.some.inj finish
  subst raw
  let g := fun x => outcomeChance hit joint x * f x
  have part (s : Set Point) (hs : MeasurableSet s) (band : Band)
      (before : inside band (∫ x in domain c.1.rows, s.indicator f x)) :
      inside (weighted band b) (∫ x in domain c.1.rows, s.indicator g x) := by
    have eq : (fun x => outcomeChance hit joint x * s.indicator f x) = s.indicator g := by
      funext x
      by_cases h : x ∈ s <;> simp [h,g]
    have pos (x : Point) : 0 ≤ s.indicator f x := by
      by_cases h : x ∈ s <;> simp [h,nonnegative]
    have integrable : IntegrableOn (fun x => outcomeChance hit joint x * s.indicator f x) (domain c.1.rows) := by
      rw [eq]
      exact ji.indicator hs
    have bound := weight_bound c.1 (outcomeChance hit joint) (s.indicator f) band b hb.1 (hb.1.trans hb.2.1)
      (fi.indicator hs) integrable pos before pointwise
    rwa [eq] at bound
  exact ⟨weight_bound c.1 (outcomeChance hit joint) f (r BandReplay.evidence) b hb.1 (hb.1.trans hb.2.1)
    fi ji nonnegative original.1 pointwise,
    part _ measurable _ original.2.1,part _ measurable.compl _ original.2.2⟩

theorem cell_sound (base : Region) (ps : List (PreparedSensor base)) (c : Cell)
    (member : c ∈ (partitionCalibration ps base).components)
    (target : Response) (event : Band) (qs : List Instrument) (centers : String → Point → ℝ)
    (joint : Coupling qs centers) (actual f : Point → ℝ) (model : CellLikelihood c f)
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE base (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    (measurable : MeasurableSet (targetEvent actual event))
    (error : ∀ x ∈ domain c.1.rows, |actual x-target.nominal.realValue x| ≤ (target.radius : ℝ))
    (nonnegative : ∀ x, 0 ≤ f x) (fi : IntegrableOn f (domain c.1.rows))
    (ji : IntegrableOn (fun x => joint.chance x * f x) (domain c.1.rows))
    {name width band raw} (run : cellMasses target event qs name width band c = some raw) :
    let g := fun x => joint.chance x * f x
    let t := targetEvent actual event
    Enclosed raw (∫ x in domain c.1.rows, g x) (∫ x in domain c.1.rows, t.indicator g x)
      (∫ x in domain c.1.rows, tᶜ.indicator g x) :=
  cell_outcome_sound true base ps c member target event qs centers joint actual f model valid represented
    measurable error nonnegative fi ji run

/-- These are the three joint masses under the original physical prior. Even
a null censoring event has a target/complement partition. -/
theorem replay_outcome_sound (hit : Bool) (base : Region) (registered : List Sensor) (target : Response) (event : Band)
    (qs : List Instrument) {out : Masses} (accepted : replayFor hit base registered target event qs = some out)
    (reading centers : String → Point → ℝ) (joint : Coupling qs centers) (actual : Point → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (targetMeasurable : Measurable actual)
    (targetError : ∀ x ∈ domain base.rows, |actual x-target.nominal.realValue x| ≤ (target.radius : ℝ))
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE base registered target (some q.name) (centers q.name)) :
    let f := registeredLikelihood registered reading
    let g := fun x => outcomeChance hit joint x * f x
    let t := targetEvent actual event
    let e := ∫ x in domain base.rows, g x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, t.indicator g x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, tᶜ.indicator g x ∂(uniformPrior base)
    Enclosed out e a b ∧ e = a+b := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨first,_,run⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨verified,area,_,_⟩ := CalibratedPredictiveMeasure.replay_domain run
  let t := targetEvent actual event
  let f := registeredLikelihood registered reading
  let g := fun x => outcomeChance hit joint x * f x
  have ht : MeasurableSet t := measurableSet_Icc.preimage targetMeasurable
  have fi := registeredLikelihood_integrable base verified registered reading measured
  have gi : IntegrableOn g (domain base.rows) :=
    CalibratedMomentMeasure.bounded_product_integrable base (outcomeChance hit joint) f 1 (outcomeChance_measurable hit joint)
      (Filter.Eventually.of_forall fun x => by rw [abs_of_nonneg (outcomeChance_unit hit joint x).1]; exact (outcomeChance_unit hit joint x).2) fi
  have enclosed := CalibratedPredictiveMeasure.replay_partition_sound (cellMassesFor hit target event qs)
    base registered first.name first.width first.interval run g (t.indicator g) (tᶜ.indicator g) gi
    (gi.indicator ht) (gi.indicator ht.compl) (fun ps c member roster _ checked => by
      have included := (CalibratedPolygonPosterior.partitionCalibration_roster ps base member).1
      have model := partitionCalibration_likelihood base ps reading (by simpa only [roster] using positive)
        (by simpa only [roster] using fitted) c member
      exact cell_outcome_sound hit base ps c member target event qs centers joint actual f
        (by simpa only [roster,f] using model) valid (fun q hq => by simpa only [roster] using represented q hq)
        ht (fun x hi => targetError x (included hi)) (registeredLikelihood_nonnegative registered reading)
        (fi.mono_set included) (gi.mono_set included) checked)
  refine ⟨enclosed,?_⟩
  have finite := uniformPrior_integrableOn base verified area Subset.rfl gi
  change (∫ x in domain base.rows, g x ∂(uniformPrior base)) =
    (∫ x in domain base.rows, t.indicator g x ∂(uniformPrior base)) +
    ∫ x in domain base.rows, tᶜ.indicator g x ∂(uniformPrior base)
  rw [← integral_add (finite.indicator ht) (finite.indicator ht.compl)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ t
    · have hy : x ∉ tᶜ := fun h => h hx
      simp only [Pi.add_apply,Set.indicator_of_mem hx,Set.indicator_of_notMem hy,add_zero]
    · have hy : x ∈ tᶜ := hx
      simp only [Pi.add_apply,Set.indicator_of_notMem hx,Set.indicator_of_mem hy,zero_add]

theorem replay_sound (base : Region) (registered : List Sensor) (target : Response) (event : Band)
    (qs : List Instrument) {out : Masses} (accepted : replay base registered target event qs = some out)
    (reading centers : String → Point → ℝ) (joint : Coupling qs centers) (actual : Point → ℝ)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (targetMeasurable : Measurable actual)
    (targetError : ∀ x ∈ domain base.rows, |actual x-target.nominal.realValue x| ≤ (target.radius : ℝ))
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE base registered target (some q.name) (centers q.name)) :
    let f := registeredLikelihood registered reading
    let g := fun x => joint.chance x * f x
    let t := targetEvent actual event
    let e := ∫ x in domain base.rows, g x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, t.indicator g x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, tᶜ.indicator g x ∂(uniformPrior base)
    Enclosed out e a b ∧ e = a+b :=
  replay_outcome_sound true base registered target event qs accepted reading centers joint actual positive
    fitted measured targetMeasurable targetError valid represented

/-- Censoring cannot increase fitted evidence. In particular zero fitted
evidence forces zero censored evidence under the same physical prior. -/
theorem evidence_dominated (base : Region) (registered : List Sensor) (target : Response) (event : Band)
    (qs : List Instrument) {out : Masses} (accepted : replay base registered target event qs = some out)
    (reading centers : String → Point → ℝ) (joint : Coupling qs centers)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows))) :
    let f := registeredLikelihood registered reading
    let e := ∫ x in domain base.rows, joint.chance x * f x ∂(uniformPrior base)
    let fitted := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    0 ≤ e ∧ e ≤ fitted ∧ (fitted = 0 → e = 0) := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨verified,area,_,_⟩ := CalibratedPredictiveMeasure.replay_domain run
  let f := registeredLikelihood registered reading
  have fi := registeredLikelihood_integrable base verified registered reading measured
  have nonnegative := registeredLikelihood_nonnegative registered reading
  have gi := CalibratedMomentMeasure.bounded_product_integrable base joint.chance f 1 joint.measured
    (Filter.Eventually.of_forall fun x => by rw [abs_of_nonneg (joint.unit x).1]; exact (joint.unit x).2) fi
  have low : 0 ≤ ∫ x in domain base.rows, joint.chance x * f x ∂(uniformPrior base) :=
    integral_nonneg fun x => mul_nonneg (joint.unit x).1 (nonnegative x)
  have high : (∫ x in domain base.rows, joint.chance x * f x ∂(uniformPrior base)) ≤
      ∫ x in domain base.rows, f x ∂(uniformPrior base) :=
    integral_mono (uniformPrior_integrableOn base verified area Subset.rfl gi)
      (uniformPrior_integrableOn base verified area Subset.rfl fi)
      (fun x => by simpa using mul_le_mul_of_nonneg_right (joint.unit x).2 (nonnegative x))
  exact ⟨low,high,fun hz => le_antisymm (high.trans (le_of_eq hz)) low⟩

#print axioms evidence_dominated
#print axioms replay_registered
#print axioms cell_outcome_sound
#print axioms replay_outcome_sound
#print axioms cell_sound
#print axioms replay_sound
end
end SciCert.UQ.CalibratedCensoredPosterior
