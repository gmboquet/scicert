import SciCert.UQ.CoupledJointPredictionLaw

/-! Integrate a joint forecast rectangle over the same calibration cells
and fitted likelihood as the original observation model. -/
namespace SciCert.UQ.CalibratedJointPredictionMeasure

open MeasureTheory
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Sensor Response PreparedSensor partitionCalibration localLikelihood)
open CalibratedPosteriorMeasure
open CalibratedPredictiveMeasure (Cell CellRule Masses weighted opposite Enclosed)
open CalibratedMomentMeasure (RepresentsAE)
open CalibratedForecastInstruments (Instrument Point InstrumentValid bands marginal_bounds)
open CoupledJointPredictionLaw (Coupling frechet)
open ProxyCalibration (inside)

def cellMasses (qs : List Instrument) : CellRule := fun _ _ _ c => do
  let entries ← bands c qs
  let lo := localLikelihood c.1 c.2 false
  let hi := localLikelihood c.1 c.2 true
  guard (((c.1.verified && lo.regions.all Region.verified) && hi.regions.all Region.verified) = true)
  let e := (lo.mass,hi.mass)
  let p := frechet entries
  return ⟨e,weighted e p,weighted e (opposite p)⟩

def replay (base : Region) (registered : List Sensor) (qs : List Instrument) : Option Masses := do
  let first ← qs.head?
  CalibratedPredictiveMeasure.replay base registered first.name first.width first.interval (cellMasses qs)

noncomputable section

theorem chance_bounds (qs : List Instrument) {d : Region} (ps : List (PreparedSensor d)) (c : Cell)
    (member : c ∈ (partitionCalibration ps d).components)
    (centers : String → Point → ℝ) (coupling : Coupling qs centers) (target : Response)
    (verified : c.1.verified = true) (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE d (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    {entries : List (Instrument × Band)} (decoded : bands c qs = some entries) :
    CalibratedForecastInstruments.unitBand (frechet entries) ∧
      ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside (frechet entries) (coupling.chance x) := by
  obtain ⟨roster,unit,all⟩ := marginal_bounds ps c member centers target verified valid represented decoded
  refine ⟨CoupledJointPredictionLaw.frechet_unit entries unit,?_⟩
  filter_upwards [all] with x each
  letI := coupling.normalized x
  have used (p : Instrument × Band) (hp : p ∈ entries) : p.1 ∈ qs := roster ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  have bounded := CoupledJointPredictionLaw.rectangle_bounds (coupling.law x) (fun k => centers k x) entries
    (fun p hp => ⟨valid _ (used p hp),coupling.marginal x _ (used p hp)⟩) each
  simpa only [Coupling.chance,roster] using bounded

theorem cell_sound (qs : List Instrument) (d : Region) (ps : List (PreparedSensor d)) (c : Cell)
    (member : c ∈ (partitionCalibration ps d).components) (name : String) (width : ℚ) (event : Band)
    (f : Point → ℝ) (centers : String → Point → ℝ) (coupling : Coupling qs centers) (target : Response)
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE d (ps.map PreparedSensor.sensor) target (some q.name) (centers q.name))
    (law : CellLikelihood c f) (nonnegative : ∀ x, 0 ≤ f x)
    (fi : IntegrableOn f (domain c.1.rows))
    (ai : IntegrableOn (fun x => coupling.chance x * f x) (domain c.1.rows))
    (bi : IntegrableOn (fun x => (1 - coupling.chance x) * f x) (domain c.1.rows))
    {raw : Masses} (accepted : cellMasses qs name width event c = some raw) :
    Enclosed raw (∫ x in domain c.1.rows, f x)
      (∫ x in domain c.1.rows, coupling.chance x * f x)
      (∫ x in domain c.1.rows, (1 - coupling.chance x) * f x) := by
  unfold cellMasses at accepted
  obtain ⟨entries,decoded,rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,pass,finish⟩ := Option.bind_eq_some_iff.mp rest
  let z := ((localLikelihood c.1 c.2 false).mass,(localLikelihood c.1 c.2 true).mass)
  let b := frechet entries
  have eq : (⟨z,weighted z b,weighted z (opposite b)⟩ : Masses) = raw := Option.some.inj finish
  subst raw
  have verified : ((c.1.verified && (localLikelihood c.1 c.2 false).regions.all Region.verified) &&
      (localLikelihood c.1 c.2 true).regions.all Region.verified) = true := by
    by_contra bad
    simp [guard,bad] at pass
  obtain ⟨pair,hi⟩ := Bool.and_eq_true_iff.mp verified
  obtain ⟨geometry,lo⟩ := Bool.and_eq_true_iff.mp pair
  have ev := CalibratedPredictiveMeasure.cell_evidence c f law fi
    (fun flag => by cases flag <;> first | exact lo | exact hi)
  obtain ⟨hb,joint⟩ := chance_bounds qs ps c member centers coupling target geometry valid represented decoded
  have miss : ∀ᵐ x ∂(volume.restrict (domain c.1.rows)), inside (opposite b) (1-coupling.chance x) :=
    joint.mono fun _ h => by
      simp only [opposite,inside,Rat.cast_sub,Rat.cast_one]
      exact ⟨sub_le_sub_left h.2 1,sub_le_sub_left h.1 1⟩
  exact ⟨ev,CalibratedPredictiveMeasure.weight_bound c.1 _ f z b hb.1 (hb.1.trans hb.2.1)
    fi ai nonnegative ev joint,CalibratedPredictiveMeasure.weight_bound c.1 _ f z (opposite b)
    (sub_nonneg.mpr hb.2.2) (sub_nonneg.mpr (hb.2.1.trans hb.2.2)) fi bi nonnegative ev miss⟩

theorem replay_sound (base : Region) (registered : List Sensor) (qs : List Instrument)
    {output : Masses} (accepted : replay base registered qs = some output)
    (reading centers : String → Point → ℝ) (coupling : Coupling qs centers) (target : Response)
    (positive : ∀ s ∈ registered, s.fitted = true → s.reading.1 < s.reading.2)
    (fitted : FittedReadings base registered reading)
    (measured : ∀ s ∈ registered, s.fitted = true → AEMeasurable (reading s.name) (volume.restrict (domain base.rows)))
    (valid : ∀ q ∈ qs, InstrumentValid q)
    (represented : ∀ q ∈ qs, RepresentsAE base registered target (some q.name) (centers q.name)) :
    let f := registeredLikelihood registered reading
    let e := ∫ x in domain base.rows, f x ∂(uniformPrior base)
    let a := ∫ x in domain base.rows, coupling.chance x * f x ∂(uniformPrior base)
    let b := ∫ x in domain base.rows, (1-coupling.chance x) * f x ∂(uniformPrior base)
    Enclosed output e a b ∧ e = a + b := by
  obtain ⟨first,_,run⟩ := Option.bind_eq_some_iff.mp accepted
  have result := CalibratedPredictiveMeasure.replay_weighted_sound (cellMasses qs) base registered
    first.name first.width first.interval run reading coupling.chance positive fitted measured
    coupling.measured coupling.unit (fun ps c member roster law nf fi ai bi _ checked =>
      cell_sound qs base ps c member first.name first.width first.interval _ centers coupling target valid
        (fun q hq => by simpa only [roster] using represented q hq) law nf fi ai bi checked)
  exact ⟨⟨result.1,result.2.1,result.2.2.1⟩,result.2.2.2⟩

#print axioms cell_sound
#print axioms replay_sound
end
end SciCert.UQ.CalibratedJointPredictionMeasure
