import SciCert.UQ.CoupledStratigraphicPosterior
import SciCert.UQ.CoupledPosteriorMeasure
import SciCert.UQ.StratigraphicJointMeasure
import SciCert.UQ.StratigraphicCanonicalSignals

/-! The same solution of an original coupled equation, dated probe locations
and admissible calibrated outputs supply every stratigraphic posterior field. -/
namespace SciCert.UQ.CoupledStratigraphicSignals

open MeasureTheory Set SciCert.Statistics
open AffineRegionBounds (domain domain_closed)
open AffineTriangleFan (Region)
open CoupledHistoryOriginals (World signal canonical_signal_enclosed canonical_signal_measurable)
open CoupledPosteriorOriginals (clocks sensorOf)
open CoupledPosteriorMeasure (ReadingAt registeredSensors reading_realizes sensor_source)
open CalibratedPosteriorMeasure (datedSupport mem_datedSupport)
open StratigraphicPosteriorOriginals (ArchiveIntegrals WorldIntegrals PhysicalWorld Request Reconstruction readRequest
  originalPoint physicalDomain_fits)
open StratigraphicMomentMeasure (WorldObservables observables observableFromSignals)
open StratigraphicJointMeasure (SignalFamily)
open CoupledStratigraphicPosterior (physicalWorld OriginalRoster)

noncomputable section

private abbrev Point := Fin 2 → ℝ

/-- The offsets and calibrated readings need only be physically admissible
on the original fitted support. Every channel evaluates the same trajectory
at its own registered probe time and at the same nuisance assignment. -/
structure DatedModel {n : Nat} (w : World n) (fitted : List Region) where
  targetOffset : (Fin n → ℝ) → ℝ
  targetMeasurable : Measurable targetOffset
  targetBound : ∀ x ∈ datedSupport fitted, |targetOffset (clocks x)| ≤ (w.targetProbe.structural : ℝ)
  calibrated : String → (Fin n → ℝ) → ℝ
  calibratedMeasurable : ∀ name, Measurable (calibrated name)
  calibratedPhysical : ∀ c ∈ w.channels, ∀ d ∈ fitted, ∀ᵐ x ∂(volume.restrict (domain d.rows)),
    ReadingAt w c (clocks x) (calibrated c.name (clocks x))

def DatedModel.reading {n : Nat} {w : World n} {fitted} (m : DatedModel w fitted)
    (name : String) (x : Point) : ℝ :=
  m.calibrated name (clocks x)

def DatedModel.target {n : Nat} {w : World n} {fitted} (m : DatedModel w fitted) (x : Point) : ℝ :=
  signal w.targetProbe (clocks x) (w.law.trajectory (clocks x)) (m.targetOffset (clocks x))

def DatedModel.observable {n : Nat} {w : World n} {fitted} (m : DatedModel w fitted) :
    Option String → Point → ℝ := observableFromSignals m.target m.reading

theorem original_trajectory {n : Nat} (w : World n) (z : Fin n → ℝ) :
    w.law.Physical w.h w.steps z (w.law.trajectory z) :=
  (w.law.physical_iff_equation w.h w.steps z _ w.positiveStep).mpr
    (w.law.trajectory_equation ((w.steps : ℝ) * w.h) z)

private theorem same_assignment {n : Nat} (two : n = 2) (x : Point) :
    originalPoint two x = (clocks x : Fin n → ℝ) := by
  subst n
  funext index
  fin_cases index <;> rfl

private theorem same_sensors {n : Nat} (w : World n) (withheld : List String) :
    (physicalWorld w withheld).registered = registeredSensors w withheld := by
  unfold physicalWorld PhysicalWorld.registered registeredSensors
  rw [List.stableSort_eq_mergeSort]
  symm
  apply List.map_mergeSort
  intro a _ b _
  rfl

def fittedObservables {n : Nat} (w : World n) (two : n = 2)
    (withheld : List String) (a : ArchiveIntegrals) (r : WorldIntegrals) (keys : List (Option String))
    (retained : r.Original (r.name,physicalWorld w withheld))
    (prior : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some a.inputs.prior)
    (source : a.SourceSound) (model : DatedModel w a.inputs.fitted) : WorldObservables r a.inputs.fitted keys := by
  have dim : n = 1 ∨ n = 2 := Or.inr two
  have sensors : r.registered = registeredSensors w withheld := retained.2.2.1.trans (same_sensors w withheld)
  have target : r.target = CalibratedPosteriorSensors.response w.target := retained.2.1
  have supported (d : Region) (used : d ∈ a.inputs.fitted) (x : Point) (inside : x ∈ domain d.rows) :
      x ∈ datedSupport a.inputs.fitted := (mem_datedSupport a.inputs.fitted x).mpr ⟨d,used,inside⟩
  have fits (d : Region) (used : d ∈ a.inputs.fitted) (x : Point) (inside : x ∈ domain d.rows) :
      AffineFeasibility.Fits n w.prior (clocks x) := by
    rw [← same_assignment two x]
    exact (physicalDomain_fits two w.box w.restrictions prior x).mp
      (source.contained false _ rfl d used inside)
  have realized (d : Region) (used : d ∈ a.inputs.fitted) (s) (registered : s ∈ r.registered) :
      ∀ᵐ x ∂(volume.restrict (domain d.rows)), s.Realizes x (model.reading s.name x) := by
    rw [sensors] at registered
    obtain ⟨c,original,rfl⟩ := sensor_source registered
    filter_upwards [model.calibratedPhysical c original d used,
      ae_restrict_mem (domain_closed d.rows).measurableSet] with x reading inside
    exact reading_realizes c _ dim x (fits d used x inside) _ reading
  refine WorldObservables.ofSignals model.target model.reading
    ((canonical_signal_measurable w.targetProbe model.targetOffset model.targetMeasurable).comp
      (CoupledPosteriorDomain.clocks_continuous n).measurable)
    (fun name => (model.calibratedMeasurable name).comp (CoupledPosteriorDomain.clocks_continuous n).measurable)
    ?_ realized
  intro d used x inside
  rw [target]
  change |model.target x - (CalibratedPosteriorSensors.form w.targetProbe.response).realValue x| ≤
    (w.targetProbe.response.radius : ℝ)
  rw [CoupledPosteriorDomain.probe_form_value w.targetProbe dim x]
  exact canonical_signal_enclosed w.targetProbe _ (w.in_box _ (fits d used x inside)) _
    (model.targetBound x (supported d used x inside))

/-- A single admissible assignment of physical signals supplies the target,
fitted likelihood and withheld observables in both date phases. -/
def OriginalSignals (s : Reconstruction) (flow : CoupledStratigraphicOriginals.Reconstruction) (q : Request) : Prop :=
  OriginalRoster s flow q ∧
  ∀ a ∈ s.archives, ∃ archive ∈ flow.archives,
    a.Original (CoupledStratigraphicPosterior.archiveRecord archive q.withheld a.inputs.prior)
      q.event q.order (!flow.heldout.isEmpty) ∧
    ∀ r ∈ a.worlds, ∃ row ∈ archive.worlds, r.name = row.1 ∧
      (∀ z, row.2.law.Physical row.2.h row.2.steps z (row.2.law.trajectory z)) ∧
      ∀ model : DatedModel row.2 a.inputs.fitted,
        ∃ fitted : WorldObservables r a.inputs.fitted (observables s),
          fitted.reading = model.reading ∧ fitted.observable = model.observable ∧ fitted.Phases a

theorem original_signals {s flow q} (roster : OriginalRoster s flow q)
    (source : ∀ a ∈ s.archives, a.SourceSound) : OriginalSignals s flow q := by
  refine ⟨roster,?_⟩
  intro a enrolled
  obtain ⟨archive,archived,origin,worlds⟩ := roster.2 a enrolled
  refine ⟨archive,archived,origin,?_⟩
  intro w registered
  obtain ⟨row,original,retained,prior⟩ := worlds w registered
  refine ⟨row,original,retained.1,original_trajectory row.2,?_⟩
  intro model
  have matchName : w.Original (w.name,physicalWorld row.2 q.withheld) := by
    simpa only [retained.1] using retained
  let fitted := fittedObservables row.2 origin.twoAxes q.withheld a w (observables s)
    matchName prior (source a enrolled) model
  have listed : none ∈ observables s := by simp [observables]
  exact ⟨fitted,rfl,rfl,fitted.phases a (source a enrolled) listed⟩

theorem reconstructed_signals {request chronology dating physics pin supports released result flow}
    (stored : CoupledStratigraphicPosterior.reconstructValues request chronology dating physics pin supports released =
      some result)
    (opened : CoupledStratigraphicPosterior.recoverFlow request chronology dating physics pin supports released =
      some flow) :
    ∃ q, readRequest request true = some q ∧ OriginalSignals result flow q := by
  obtain ⟨q, read, roster⟩ := CoupledStratigraphicPosterior.reconstructed_roster stored opened
  exact ⟨q,read,original_signals roster (CoupledStratigraphicPosterior.reconstructValues_sources stored)⟩

private abbrev Instrument {n : Nat} (w : World n) :=
  CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps

private def channelValue {n : Nat} (w : World n) (c : Instrument w) (z : Fin n → ℝ) : ℝ :=
  ProxyCurveTransport.value c.calibration.knots (signal c.probe z (w.law.trajectory z) 0)

def canonicalReading {n : Nat} (w : World n) (name : String) : (Fin n → ℝ) → ℝ :=
  StratigraphicCanonicalSignals.reading w.channels (·.name) (channelValue w) name

private def canonicalModel {n : Nat} (w : World n) (two : n = 2) (withheld : List String)
    (a : ArchiveIntegrals) (r : WorldIntegrals) (member : r ∈ a.worlds)
    (retained : r.Original (r.name,physicalWorld w withheld))
    (prior : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some a.inputs.prior)
    (source : a.SourceSound) (geometry : a.geometry = true) (names : (w.channels.map (·.name)).Nodup) :
    DatedModel w a.inputs.fitted := by
  refine ⟨fun _ => 0,measurable_const,?_,canonicalReading w,?_,?_⟩
  · intro x hx
    rw [abs_zero]
    exact_mod_cast w.targetStructuralNonnegative
  · intro name
    exact StratigraphicCanonicalSignals.reading_measurable w.channels (·.name) (channelValue w)
      (fun c => (ProxyCurveTransport.value_measurable c.calibration.knots).comp
        (CoupledHistoryOriginals.canonical_signal_continuous c.probe).measurable) name
  · intro c hc region hr
    apply StratigraphicCanonicalSignals.ae_on_fitted_cell source geometry member hr
    intro active x hx
    let sensor := sensorOf c (!(withheld.contains c.name))
    have registered : sensor ∈ r.registered := by
      rw [retained.2.2.1]
      apply (List.mergeSort_perm _ _).mem_iff.mpr
      exact List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨p⟩ := StratigraphicCanonicalSignals.fitted_curve source member hr active registered
    let z : Fin n → ℝ := clocks x
    have fits : AffineFeasibility.Fits n w.prior z := by
      change AffineFeasibility.Fits n w.prior (clocks x)
      rw [← same_assignment two x]
      exact (physicalDomain_fits two w.box w.restrictions prior x).mp
        (source.contained false a.inputs.fitted rfl region hr hx)
    have zero : |(0 : ℝ)| ≤ (c.probe.structural : ℝ) := by
      rw [abs_zero]
      exact_mod_cast c.structuralNonnegative
    have error : |signal c.probe z (w.law.trajectory z) 0 - sensor.response.nominal.realValue x| ≤
        (sensor.response.radius : ℝ) := by
      change |signal c.probe z (w.law.trajectory z) 0 -
        (CalibratedPosteriorSensors.form c.probe.response).realValue x| ≤ (c.probe.response.radius : ℝ)
      rw [CoupledPosteriorDomain.probe_form_value c.probe (Or.inr two) x]
      exact canonical_signal_enclosed c.probe z (w.in_box z fits) 0 zero
    obtain ⟨t,chosen,position,output⟩ := p.val.physical_segment p.property x hx error
    refine ⟨0,zero,t,chosen,position,?_⟩
    have reading := StratigraphicCanonicalSignals.reading_at w.channels (·.name) (channelValue w) names c hc
    have same : canonicalReading w c.name z = t.value (signal c.probe z (w.law.trajectory z) 0) := by
      change StratigraphicCanonicalSignals.reading w.channels (·.name) (channelValue w) c.name z = _
      rw [reading]
      exact output
    change |canonicalReading w c.name z - t.value (signal c.probe z (w.law.trajectory z) 0)| ≤ _
    rw [same,sub_self,abs_zero]
    exact_mod_cast c.calibration.nonnegative

def canonicalNames (flow : CoupledStratigraphicOriginals.Reconstruction) : Bool :=
  flow.archives.all fun a => a.worlds.all fun row => decide ((row.2.channels.map (·.name)).Nodup)

private def CanonicalWorld (s : Reconstruction) (flow : CoupledStratigraphicOriginals.Reconstruction)
    (q : Request) (a : ArchiveIntegrals) (w : WorldIntegrals)
    (data : WorldObservables w a.inputs.fitted (observables s)) : Prop :=
  ∃ archive ∈ flow.archives,
  a.Original (CoupledStratigraphicPosterior.archiveRecord archive q.withheld a.inputs.prior)
    q.event q.order (!flow.heldout.isEmpty) ∧
  ∃ row ∈ archive.worlds, w.Original (row.1,physicalWorld row.2 q.withheld) ∧
    (∀ z, row.2.law.Physical row.2.h row.2.steps z (row.2.law.trajectory z)) ∧
  ∃ m : DatedModel row.2 a.inputs.fitted,
    (∀ z, m.targetOffset z = 0) ∧ m.calibrated = canonicalReading row.2 ∧
    data.reading = m.reading ∧ data.observable = m.observable

/-- The selected world-level signals have their original continuous
trajectory at every shared assignment and their registered calibration. -/
def CanonicalFamily (s : Reconstruction) (flow : CoupledStratigraphicOriginals.Reconstruction)
    (q : Request) (signals : SignalFamily s) : Prop :=
  ∀ a, ∀ ha : a ∈ s.archives, ∀ w, ∀ hw : w ∈ a.worlds,
    CanonicalWorld s flow q a w (signals a ha w hw)

theorem reconstructed_canonical_family {request chronology dating physics pin supports released result flow}
    (stored : CoupledStratigraphicPosterior.reconstructValues request chronology dating physics pin supports released =
      some result)
    (opened : CoupledStratigraphicPosterior.recoverFlow request chronology dating physics pin supports released =
      some flow)
    (geometry : result.geometry = true) (names : canonicalNames flow = true) :
    ∃ q, readRequest request true = some q ∧ ∃ signals : SignalFamily result, CanonicalFamily result flow q signals := by
  obtain ⟨q,read,roster⟩ := CoupledStratigraphicPosterior.reconstructed_roster stored opened
  have source := CoupledStratigraphicPosterior.reconstructValues_sources stored
  unfold canonicalNames at names
  have each (a) (ha : a ∈ result.archives) (w) (hw : w ∈ a.worlds) :
      ∃ data : WorldObservables w a.inputs.fitted (observables result),
        CanonicalWorld result flow q a w data := by
    obtain ⟨archive,entered,origin,worlds⟩ := roster.2 a ha
    obtain ⟨row,registered,retained,prior⟩ := worlds w hw
    have distinct : (row.2.channels.map (·.name)).Nodup :=
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp names archive entered) row registered)
    have linked : w.Original (w.name,physicalWorld row.2 q.withheld) := by
      simpa only [retained.1] using retained
    let m := canonicalModel row.2 origin.twoAxes q.withheld a w hw linked prior
      (source a ha) (List.all_eq_true.mp geometry a ha) distinct
    let data := fittedObservables row.2 origin.twoAxes q.withheld a w (observables result) linked prior (source a ha) m
    exact ⟨data,archive,entered,origin,row,registered,retained,original_trajectory row.2,m,fun _ => rfl,rfl,rfl,rfl⟩
  exact ⟨q,read,fun a ha w hw => Classical.choose (each a ha w hw),
    fun a ha w hw => Classical.choose_spec (each a ha w hw)⟩

#print axioms original_trajectory
#print axioms reconstructed_signals
#print axioms reconstructed_canonical_family
end
end SciCert.UQ.CoupledStratigraphicSignals
