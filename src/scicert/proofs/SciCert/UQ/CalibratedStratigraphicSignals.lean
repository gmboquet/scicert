import SciCert.UQ.StratigraphicJointMeasure
import SciCert.UQ.StratigraphicCanonicalSignals

/-! Polynomial history profiles and their original dated proxy curves
yield one measurable model on the fitted and held-out archive supports. -/
namespace SciCert.UQ.CalibratedStratigraphicSignals

open SciCert.Statistics MeasureTheory
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open CalibratedHistoryOriginals (World response_encloses)
open CalibratedPosteriorMeasure (datedSupport mem_datedSupport)
open CalibratedPosteriorSensors (sensorOf real_form original_reading_realizes)
open StratigraphicPosteriorOriginals (ArchiveIntegrals WorldIntegrals PhysicalWorld Request Reconstruction
  OriginalCalibratedRoster calibratedArchiveRecord calibratedWorld readRequest originalPoint
  originalPoint_continuous physicalDomain_fits)
open StratigraphicMomentMeasure (WorldObservables observables observableFromSignals)
open StratigraphicJointMeasure (SignalFamily)

noncomputable section

private abbrev Point := Fin 2 → ℝ

/-- Discrepancies and calibrated readings may depend on the original
assignment. Every datum evaluates its registered profile on that assignment. -/
structure DatedModel {n : Nat} (w : World n) (two : n = 2) (fitted : List Region) where
  targetOffset : (Fin n → ℝ) → ℝ
  targetMeasurable : Measurable targetOffset
  targetBound : ∀ x ∈ datedSupport fitted,
    |targetOffset (originalPoint two x)| ≤ (w.targetProbe.profile.structural : ℝ)
  calibrated : String → (Fin n → ℝ) → ℝ
  calibratedMeasurable : ∀ name, Measurable (calibrated name)
  calibratedPhysical : ∀ c ∈ w.channels, ∀ d ∈ fitted, ∀ᵐ x ∂(volume.restrict (domain d.rows)),
    let z := originalPoint two x
    ∃ d : ℝ, |d| ≤ (c.probe.profile.structural : ℝ) ∧ ∃ t ∈ c.calibration.segments,
      ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference z d) ∧
        |calibrated c.name z - t.value (c.probe.profile.reference z d)| ≤ (c.calibration.discrepancy : ℝ)

def DatedModel.target {n : Nat} {w : World n} {two : n = 2} {fitted} (m : DatedModel w two fitted)
    (x : Point) : ℝ :=
  let z := originalPoint two x
  w.targetProbe.profile.reference z (m.targetOffset z)

def DatedModel.reading {n : Nat} {w : World n} {two : n = 2} {fitted} (m : DatedModel w two fitted)
    (name : String) (x : Point) : ℝ :=
  m.calibrated name (originalPoint two x)

def DatedModel.observable {n : Nat} {w : World n} {two : n = 2} {fitted} (m : DatedModel w two fitted) :
    Option String → Point → ℝ := observableFromSignals m.target m.reading

private theorem reference_measurable {n : Nat} (p : ContinuousForwardOriginals.Profile)
    (offset : (Fin n → ℝ) → ℝ) (measured : Measurable offset) :
    Measurable (fun x => p.reference x (offset x)) := by
  have affine (f : ContinuousForwardOriginals.Form) : Continuous (fun x : Fin n → ℝ => f.value x) := by
    unfold ContinuousForwardOriginals.Form.value
    fun_prop
  have elapsed : Continuous (fun x : Fin n → ℝ => p.age.value x - (p.start : ℝ)) :=
    (affine p.age).sub continuous_const
  have nominal : Continuous (fun x : Fin n → ℝ =>
      p.initial.value x + (p.rate : ℝ) * (p.age.value x - (p.start : ℝ)) + p.calibration.value x +
        (p.curvature : ℝ) * (p.age.value x - (p.start : ℝ))^2) :=
    (((affine p.initial).add (continuous_const.mul elapsed)).add (affine p.calibration)).add
      (continuous_const.mul (elapsed.pow 2))
  exact nominal.measurable.add measured

def fittedObservables {n : Nat} (w : World n) (two : n = 2) (withheld : List String)
    (a : ArchiveIntegrals) (r : WorldIntegrals) (keys : List (Option String))
    (retained : r.Original (r.name,calibratedWorld w withheld))
    (prior : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some a.inputs.prior)
    (source : a.SourceSound) (model : DatedModel w two a.inputs.fitted) : WorldObservables r a.inputs.fitted keys := by
  have supported (d : Region) (used : d ∈ a.inputs.fitted) (x : Point) (inside : x ∈ domain d.rows) :
      x ∈ datedSupport a.inputs.fitted := (mem_datedSupport a.inputs.fitted x).mpr ⟨d,used,inside⟩
  have inBox (d : Region) (used : d ∈ a.inputs.fitted) (x : Point) (inside : x ∈ domain d.rows) :
      ContinuousForwardOriginals.InBox w.box (originalPoint two x) :=
    w.in_box _ ((physicalDomain_fits two w.box w.restrictions prior x).mp
      (source.contained false _ rfl d used inside))
  refine WorldObservables.ofSignals model.target model.reading
    ((reference_measurable w.targetProbe.profile model.targetOffset model.targetMeasurable).comp
      (originalPoint_continuous two).measurable)
    (fun name => (model.calibratedMeasurable name).comp (originalPoint_continuous two).measurable)
    ?_ ?_
  · subst n
    intro d used x inside
    have target : r.target = CalibratedPosteriorSensors.response w.target := retained.2.1
    rw [target]
    change |model.target x - (CalibratedPosteriorSensors.form w.target).realValue x| ≤ (w.target.radius : ℝ)
    rw [real_form]
    have enclosed := response_encloses w.centered w.targetProbe x (model.targetOffset (originalPoint rfl x))
      (by simpa [originalPoint] using inBox d used x inside) (model.targetBound x (supported d used x inside))
    simpa [DatedModel.target,originalPoint] using enclosed
  · subst n
    intro d used s registered
    rw [retained.2.2.1] at registered
    have original : s ∈ w.channels.map (fun c => sensorOf c (!(withheld.contains c.name))) :=
      (List.mergeSort_perm _ _).mem_iff.mp registered
    obtain ⟨c,usedChannel,rfl⟩ := List.mem_map.mp original
    filter_upwards [model.calibratedPhysical c usedChannel d used,
      ae_restrict_mem (domain_closed d.rows).measurableSet] with x realized inside
    obtain ⟨offset,structural,t,branch,position,calibrated⟩ := realized
    exact original_reading_realizes c x (by simpa [originalPoint] using inBox d used x inside) t branch offset _
      structural (by simpa [originalPoint] using position)
      (by simpa [DatedModel.reading,originalPoint] using calibrated)

/-- The original model supplies the same physical observable functions on
both fitted dates and their held-out restriction. -/
def OriginalSignals (s : Reconstruction) (original : CalibratedStratigraphicOriginals.Reconstruction)
    (q : Request) : Prop :=
  OriginalCalibratedRoster s original q ∧
  ∀ a ∈ s.archives, ∃ archive ∈ original.archives,
    ∃ origin : a.Original (calibratedArchiveRecord archive q.withheld a.inputs.prior)
      q.event q.order (!original.heldout.isEmpty),
    ∀ r ∈ a.worlds, ∃ row ∈ archive.worlds, r.name = row.1 ∧
      ∀ model : DatedModel row.2 origin.twoAxes a.inputs.fitted,
        ∃ fitted : WorldObservables r a.inputs.fitted (observables s),
          fitted.reading = model.reading ∧ fitted.observable = model.observable ∧ fitted.Phases a

theorem original_signals {s original q} (roster : OriginalCalibratedRoster s original q)
    (source : ∀ a ∈ s.archives, a.SourceSound) : OriginalSignals s original q := by
  refine ⟨roster,?_⟩
  intro a enrolled
  obtain ⟨archive,archived,origin,worlds⟩ := roster.2 a enrolled
  refine ⟨archive,archived,origin,?_⟩
  intro w registered
  obtain ⟨row,entered,retained,prior⟩ := worlds w registered
  refine ⟨row,entered,retained.1,?_⟩
  intro model
  have linked : w.Original (w.name,calibratedWorld row.2 q.withheld) := by simpa only [retained.1] using retained
  let fitted := fittedObservables row.2 origin.twoAxes q.withheld a w (observables s) linked prior (source a enrolled) model
  exact ⟨fitted,rfl,rfl,fitted.phases a (source a enrolled) (by simp [observables])⟩

theorem reconstructed_signals {request chronology dating physics pin supports released result original}
    (stored : StratigraphicPosteriorOriginals.reconstructValues request chronology dating physics pin supports released =
      some result)
    (opened : StratigraphicPosteriorOriginals.recoverProfiles request chronology dating physics pin supports released =
      some original) :
    ∃ q, readRequest request false = some q ∧ OriginalSignals result original q := by
  obtain ⟨q,read,roster⟩ := StratigraphicPosteriorOriginals.reconstructed_calibrated_roster stored opened
  exact ⟨q,read,original_signals roster (StratigraphicPosteriorOriginals.reconstructValues_sources stored)⟩

private def channelValue {n : Nat} (w : World n) (c : CalibratedHistoryOriginals.Channel w.box w.centered)
    (z : Fin n → ℝ) : ℝ :=
  ProxyCurveTransport.value c.calibration.knots (c.probe.profile.reference z 0)

def canonicalReading {n : Nat} (w : World n) (name : String) : (Fin n → ℝ) → ℝ :=
  StratigraphicCanonicalSignals.reading w.channels (·.name) (channelValue w) name

private def canonicalModel {n : Nat} (w : World n) (two : n = 2) (withheld : List String)
    (a : ArchiveIntegrals) (r : WorldIntegrals) (member : r ∈ a.worlds)
    (retained : r.Original (r.name,calibratedWorld w withheld))
    (prior : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some a.inputs.prior)
    (source : a.SourceSound) (geometry : a.geometry = true) (names : (w.channels.map (·.name)).Nodup) :
    DatedModel w two a.inputs.fitted := by
  refine ⟨fun _ => 0,measurable_const,?_,canonicalReading w,?_,?_⟩
  · intro x hx
    rw [abs_zero]
    exact_mod_cast w.targetProbe.structuralNonneg
  · intro name
    exact StratigraphicCanonicalSignals.reading_measurable w.channels (·.name) (channelValue w)
      (fun c => (ProxyCurveTransport.value_measurable c.calibration.knots).comp
        (reference_measurable c.probe.profile (fun _ => 0) measurable_const)) name
  · subst n
    intro c hc region hr
    apply StratigraphicCanonicalSignals.ae_on_fitted_cell source geometry member hr
    intro active x hx
    let sensor := sensorOf c (!(withheld.contains c.name))
    have registered : sensor ∈ r.registered := by
      rw [retained.2.2.1]
      apply (List.mergeSort_perm _ _).mem_iff.mpr
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨p⟩ := StratigraphicCanonicalSignals.fitted_curve source member hr active registered
    have inside := source.contained false a.inputs.fitted rfl region hr hx
    have fitted := (physicalDomain_fits rfl w.box w.restrictions prior x).mp inside
    have inBox : ContinuousForwardOriginals.InBox w.box x :=
      w.in_box x (by simpa [originalPoint] using fitted)
    have zero : |(0 : ℝ)| ≤ (c.probe.profile.structural : ℝ) := by
      rw [abs_zero]
      exact_mod_cast c.probe.structuralNonneg
    have error : |c.probe.profile.reference x 0 - sensor.response.nominal.realValue x| ≤
        (sensor.response.radius : ℝ) := by
      change |c.probe.profile.reference x 0 - (CalibratedPosteriorSensors.form c.response).realValue x| ≤ _
      rw [real_form]
      exact response_encloses w.centered c.probe x 0 inBox zero
    obtain ⟨t,chosen,position,output⟩ := p.val.physical_segment p.property x hx error
    have reading := StratigraphicCanonicalSignals.reading_at w.channels (·.name) (channelValue w) names c hc
    change ∃ d : ℝ, |d| ≤ (c.probe.profile.structural : ℝ) ∧ ∃ t ∈ c.calibration.segments,
      ProxyCalibration.inside (t.x0,t.x1) (c.probe.profile.reference x d) ∧
        |canonicalReading w c.name x - t.value (c.probe.profile.reference x d)| ≤ (c.calibration.discrepancy : ℝ)
    refine ⟨0,zero,t,chosen,position,?_⟩
    have same : canonicalReading w c.name x = t.value (c.probe.profile.reference x 0) := by
      change StratigraphicCanonicalSignals.reading w.channels (·.name) (channelValue w) c.name x = _
      rw [reading]
      exact output
    rw [same,sub_self,abs_zero]
    exact_mod_cast c.calibration.nonnegative

def canonicalNames (original : CalibratedStratigraphicOriginals.Reconstruction) : Bool :=
  original.archives.all fun a => a.worlds.all fun row => decide ((row.2.channels.map (·.name)).Nodup)

private def CanonicalWorld (s : Reconstruction) (original : CalibratedStratigraphicOriginals.Reconstruction)
    (q : Request) (a : ArchiveIntegrals) (w : WorldIntegrals)
    (data : WorldObservables w a.inputs.fitted (observables s)) : Prop :=
  ∃ archive ∈ original.archives,
  ∃ origin : a.Original (calibratedArchiveRecord archive q.withheld a.inputs.prior)
    q.event q.order (!original.heldout.isEmpty),
  ∃ row ∈ archive.worlds, w.Original (row.1,calibratedWorld row.2 q.withheld) ∧
  ∃ m : DatedModel row.2 origin.twoAxes a.inputs.fitted,
    (∀ z, m.targetOffset z = 0) ∧ m.calibrated = canonicalReading row.2 ∧
    data.reading = m.reading ∧ data.observable = m.observable

/-- One family of responses comes directly from the original polynomial
profiles and registered curves at the original coordinates. -/
def CanonicalFamily (s : Reconstruction) (original : CalibratedStratigraphicOriginals.Reconstruction)
    (q : Request) (signals : SignalFamily s) : Prop :=
  ∀ a, ∀ ha : a ∈ s.archives, ∀ w, ∀ hw : w ∈ a.worlds,
    CanonicalWorld s original q a w (signals a ha w hw)

theorem reconstructed_canonical_family {request chronology dating physics pin supports released result original}
    (stored : StratigraphicPosteriorOriginals.reconstructValues request chronology dating physics pin supports released =
      some result)
    (opened : StratigraphicPosteriorOriginals.recoverProfiles request chronology dating physics pin supports released =
      some original)
    (geometry : result.geometry = true) (names : canonicalNames original = true) :
    ∃ q, readRequest request false = some q ∧ ∃ signals : SignalFamily result,
      CanonicalFamily result original q signals := by
  obtain ⟨q,read,roster⟩ := StratigraphicPosteriorOriginals.reconstructed_calibrated_roster stored opened
  have source := StratigraphicPosteriorOriginals.reconstructValues_sources stored
  unfold canonicalNames at names
  have each (a) (ha : a ∈ result.archives) (w) (hw : w ∈ a.worlds) :
      ∃ data : WorldObservables w a.inputs.fitted (observables result),
        CanonicalWorld result original q a w data := by
    obtain ⟨archive,entered,origin,worlds⟩ := roster.2 a ha
    obtain ⟨row,registered,retained,prior⟩ := worlds w hw
    have distinct : (row.2.channels.map (·.name)).Nodup :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp names archive entered) row registered)
    have linked : w.Original (w.name,calibratedWorld row.2 q.withheld) := by
      simpa only [retained.1] using retained
    let m := canonicalModel row.2 origin.twoAxes q.withheld a w hw linked prior
      (source a ha) (List.all_eq_true.mp geometry a ha) distinct
    let data := fittedObservables row.2 origin.twoAxes q.withheld a w (observables result) linked prior (source a ha) m
    exact ⟨data,archive,entered,origin,row,registered,retained,m,fun _ => rfl,rfl,rfl,rfl⟩
  exact ⟨q,read,fun a ha w hw => Classical.choose (each a ha w hw),
    fun a ha w hw => Classical.choose_spec (each a ha w hw)⟩

#print axioms reconstructed_signals
#print axioms reconstructed_canonical_family
end
end SciCert.UQ.CalibratedStratigraphicSignals
