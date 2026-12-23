import SciCert.Wire.StableSort
import SciCert.UQ.CoupledHistorySignals
import SciCert.UQ.CoupledPosteriorPrior

/-! Physical likelihood masses for one original coupled ODE world. The only
randomization here is the registered uniform nuisance prior and the fitted
triangular instrument law. The physical errors may depend on the shared
assignment and have no assigned distribution. -/
namespace SciCert.UQ.CoupledPosteriorMeasure

open SciCert.Statistics MeasureTheory Set
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open AffinePolygonMoments (Band)
open CoupledHistoryOriginals (World signal canonical_signal_enclosed canonical_event_measurable)
open CoupledPosteriorOriginals (WorldIntegrals integrateWorld clocks sensorOf)
open CalibratedPolygonPosterior (Sensor integrate integrate_records integrate_valid)
open CalibratedPosteriorMeasure (EvidenceEnclosed FittedReadings targetEvent registeredLikelihood
  uniformPrior integrate_uniform_enclosed)

noncomputable section

/-- The true sensor output at an original assignment, including both error sources. -/
def ReadingAt {n} (w : World n) (c : CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps)
    (z : Fin n → ℝ) (value : ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ (c.probe.structural : ℝ) ∧ ∃ t ∈ c.calibration.segments,
    ProxyCalibration.inside (t.x0,t.x1) (signal c.probe z (w.law.trajectory z) d) ∧
    |value - t.value (signal c.probe z (w.law.trajectory z) d)| ≤ (c.calibration.discrepancy : ℝ)

/-- At a single original ODE assignment the physical discrepancy is applied before
the instrument stages. The registered output discrepancy is applied once at the end. -/
def OriginalReadingAt {n} (w : World n) (c : CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps)
    (z : Fin n → ℝ) (value : ℝ) : Prop :=
  ∃ d : ℝ, |d| ≤ (c.probe.structural : ℝ) ∧ ∃ y : ℝ,
    c.calibration.originalGraph (signal c.probe z (w.law.trajectory z) d) y ∧
    |value - y| ≤ (c.calibration.discrepancy : ℝ)

theorem readingAt_iff_original {n} (w : World n)
    (c : CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps) (z : Fin n → ℝ) (value : ℝ) :
    ReadingAt w c z value ↔ OriginalReadingAt w c z value := by
  constructor
  · rintro ⟨d, hd, t, ht, position, error⟩
    exact ⟨d, hd, _, (c.calibration.graph_iff_original _ _).mp ⟨t, ht, position, rfl⟩, error⟩
  · rintro ⟨d, hd, y, original, error⟩
    obtain ⟨t, ht, position, eq⟩ := (c.calibration.graph_iff_original _ _).mpr original
    exact ⟨d, hd, t, ht, position, eq.symm ▸ error⟩

/-- A realization on the original physical coordinates. A fitted calibrated
output must use a segment containing its actual dated ODE input, at this
same assignment of all the shared nuisance variables. -/
structure WorldModel {n : Nat} (w : World n) (withheld : List String) where
  targetOffset : (Fin n → ℝ) → ℝ
  targetMeasurable : Measurable targetOffset
  targetBound : ∀ z, AffineFeasibility.Fits n w.prior z →
    |targetOffset z| ≤ (w.targetProbe.structural : ℝ)
  calibrated : String → (Fin n → ℝ) → ℝ
  calibratedMeasurable : ∀ c ∈ w.channels, (!withheld.contains c.name) = true →
    Measurable (calibrated c.name)
  calibratedPhysical : ∀ c ∈ w.channels, (!withheld.contains c.name) = true →
    ∀ z, AffineFeasibility.Fits n w.prior z → ReadingAt w c z (calibrated c.name z)

def registeredSensors {n : Nat} (w : World n) (withheld : List String) : List Sensor :=
  (w.channels.stableSort (fun a b => a.name ≤ b.name)).map fun c => sensorOf c (!withheld.contains c.name)

variable {n : Nat} {w : World n} {withheld : List String}

def WorldModel.target (m : WorldModel w withheld) (x : Fin 2 → ℝ) : ℝ :=
  signal w.targetProbe (clocks x) (w.law.trajectory (clocks x)) (m.targetOffset (clocks x))

def WorldModel.reading (m : WorldModel w withheld) (name : String) (x : Fin 2 → ℝ) : ℝ :=
  m.calibrated name (clocks x)

def WorldModel.likelihood (m : WorldModel w withheld) : (Fin 2 → ℝ) → ℝ :=
  registeredLikelihood (registeredSensors w withheld) m.reading

def WorldModel.evidence (m : WorldModel w withheld) (base : Region) : ℝ :=
  ∫ x in domain base.rows, m.likelihood x ∂(uniformPrior base)

def WorldModel.eventMass (m : WorldModel w withheld) (base : Region) (event : Band) : ℝ :=
  ∫ x in domain base.rows, (targetEvent m.target event).indicator m.likelihood x ∂(uniformPrior base)

def WorldModel.complementMass (m : WorldModel w withheld) (base : Region) (event : Band) : ℝ :=
  ∫ x in domain base.rows, (targetEvent m.target event)ᶜ.indicator m.likelihood x ∂(uniformPrior base)

def PhysicalMasses (row : WorldIntegrals) (m : WorldModel w withheld) : Prop :=
  EvidenceEnclosed row.integral.masses (m.evidence row.base) (m.eventMass row.base row.eventBand)
    (m.complementMass row.base row.eventBand)

theorem sensor_source {s : Sensor} (used : s ∈ registeredSensors w withheld) :
    ∃ c ∈ w.channels, sensorOf c (!withheld.contains c.name) = s := by
  obtain ⟨c,member,eq⟩ := List.mem_map.mp used
  exact ⟨c, (List.mergeSort_perm w.channels _).mem_iff.mp
    (by simpa only [List.stableSort_eq_mergeSort] using member), eq⟩

theorem WorldModel.reading_measurable (m : WorldModel w withheld) (s : Sensor)
    (used : s ∈ registeredSensors w withheld) (fitted : s.fitted = true) :
    Measurable (m.reading s.name) := by
  obtain ⟨c,member,rfl⟩ := sensor_source used
  exact (m.calibratedMeasurable c member fitted).comp (CoupledPosteriorDomain.clocks_continuous n).measurable

private theorem WorldModel.event_measurable (m : WorldModel w withheld) (event : Band) :
    MeasurableSet (targetEvent m.target event) :=
  (CoupledPosteriorDomain.clocks_continuous n).measurable
    (canonical_event_measurable w.targetProbe m.targetOffset m.targetMeasurable event)

theorem reading_realizes (c : CoupledHistoryOriginals.Channel w.law w.box w.start w.h w.steps)
    (flag : Bool) (hn : n = 1 ∨ n = 2) (x : Fin 2 → ℝ) (fits : AffineFeasibility.Fits n w.prior (clocks x))
    (y : ℝ) (admissible : ReadingAt w c (clocks x) y) : (sensorOf c flag).Realizes x y := by
  obtain ⟨d,hd,t,ht,position,error⟩ := admissible
  refine ⟨t,ht,signal c.probe (clocks x) (w.law.trajectory (clocks x)) d,position,?_,error⟩
  change |signal c.probe (clocks x) (w.law.trajectory (clocks x)) d -
    (CalibratedPosteriorSensors.form c.probe.response).realValue x| ≤ (c.probe.response.radius : ℝ)
  rw [CoupledPosteriorDomain.probe_form_value c.probe hn x]
  exact canonical_signal_enclosed c.probe _ (w.in_box _ fits) d hd

theorem WorldModel.fittedReadings (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) :
    FittedReadings base (registeredSensors w withheld) m.reading := by
  unfold FittedReadings
  filter_upwards [ae_restrict_mem (AffineRegionBounds.domain_closed base.rows).measurableSet] with x hx
  have fits := ((CoupledPosteriorDomain.domain_fits_iff w hn built x).mp hx).1
  intro s used fitted
  obtain ⟨c,member,rfl⟩ := sensor_source used
  exact reading_realizes c _ hn x fits _ (m.calibratedPhysical c member fitted (clocks x) fits)

theorem replay_inputs (name lawPin : String) (event : Band) (order : Option (String × String))
    {row : WorldIntegrals} (run : integrateWorld name lawPin w event withheld order = some row) :
    CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some row.base ∧
    row.eventBand = event ∧
    integrate [row.base] (row.base.integral []) (CalibratedPosteriorSensors.response w.target) event
      (registeredSensors w withheld) row.lag = some row.integral := by
  unfold integrateWorld at run
  obtain ⟨base,built,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨integral,accepted,finish⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj finish
  exact ⟨built,rfl,accepted⟩

theorem original_prior_map (w : World n) (hn : n = 1 ∨ n = 2) (name lawPin : String)
    (event : Band) (withheld : List String) (order : Option (String × String)) {row : WorldIntegrals}
    (run : integrateWorld name lawPin w event withheld order = some row) :
    Measure.map (clocks (n := n)) (uniformPrior row.base) = CoupledPosteriorPrior.originalPrior w :=
  CoupledPosteriorPrior.mapped_uniform_prior w hn (replay_inputs name lawPin event order run).1

theorem original_prior_probability (w : World n) (name lawPin : String) (event : Band)
    (withheld : List String) (order : Option (String × String)) {row : WorldIntegrals}
    (run : integrateWorld name lawPin w event withheld order = some row) (geometry : row.integral.geometry = true) :
    uniformPrior row.base univ = 1 := by
  obtain ⟨_,_,accepted⟩ := replay_inputs name lawPin event order run
  exact CalibratedPosteriorMeasure.uniformPrior_univ row.base
    (List.all_eq_true.mp geometry row.base (integrate_records accepted (by simp))) (integrate_valid accepted).1

theorem WorldModel.target_measurable (model : WorldModel w withheld) : Measurable model.target :=
  (CoupledHistoryOriginals.canonical_signal_measurable w.targetProbe model.targetOffset model.targetMeasurable).comp
    (CoupledPosteriorDomain.clocks_continuous n).measurable

theorem WorldModel.target_enclosed (model : WorldModel w withheld) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (x : Fin 2 → ℝ) (hx : x ∈ domain base.rows) :
    |model.target x - (CalibratedPosteriorSensors.form w.target).realValue x| ≤ (w.target.radius : ℝ) := by
  have fits := ((CoupledPosteriorDomain.domain_fits_iff w hn built x).mp hx).1
  change |model.target x - (CalibratedPosteriorSensors.form w.targetProbe.response).realValue x| ≤
    (w.targetProbe.response.radius : ℝ)
  rw [CoupledPosteriorDomain.probe_form_value w.targetProbe hn x]
  exact canonical_signal_enclosed w.targetProbe _ (w.in_box _ fits) _ (model.targetBound _ fits)

/-- The registered replay encloses the three integrals for every admissible
physical realization, including when the event or fitted evidence is empty. -/
theorem original_world_masses (w : World n) (hn : n = 1 ∨ n = 2) (name lawPin : String)
    (event : Band) (withheld : List String) (order : Option (String × String)) (model : WorldModel w withheld)
    {row : WorldIntegrals} (run : integrateWorld name lawPin w event withheld order = some row)
    (geometry : row.integral.geometry = true) : PhysicalMasses row model := by
  obtain ⟨built,eventEq,accepted⟩ := replay_inputs name lawPin event order run
  have checked := List.all_eq_true.mp geometry row.base (integrate_records accepted (by simp))
  have enclosed := integrate_uniform_enclosed row.base checked [row.base]
    (CalibratedPosteriorSensors.response w.target) event (registeredSensors w withheld) row.lag
    accepted geometry (by simp) (by simp) model.reading model.target (model.event_measurable event)
    (by simpa using model.fittedReadings hn built)
    (fun _ _ s used fitted => (model.reading_measurable s used fitted).aemeasurable)
    (by simpa using model.target_enclosed hn built)
  simpa only [PhysicalMasses, eventEq, WorldModel.evidence, WorldModel.eventMass, WorldModel.complementMass,
    WorldModel.likelihood, CalibratedPosteriorMeasure.datedSupport, union_empty] using enclosed

/-- Evidence is the positive-normalizer quantity for the inclusive event and
its genuine complement. This equality also holds when all three masses vanish. -/
theorem original_evidence_partition (w : World n) (_hn : n = 1 ∨ n = 2) (name lawPin : String)
    (event : Band) (withheld : List String) (order : Option (String × String)) (model : WorldModel w withheld)
    {row : WorldIntegrals} (run : integrateWorld name lawPin w event withheld order = some row)
    (geometry : row.integral.geometry = true) :
    model.evidence row.base = model.eventMass row.base row.eventBand + model.complementMass row.base row.eventBand := by
  obtain ⟨_,_,accepted⟩ := replay_inputs name lawPin event order run
  have checked := List.all_eq_true.mp geometry row.base (integrate_records accepted (by simp))
  let s := targetEvent model.target row.eventBand
  have hs : MeasurableSet s := model.event_measurable row.eventBand
  have integrable : IntegrableOn model.likelihood (domain row.base.rows) :=
    CalibratedPosteriorMeasure.registeredLikelihood_integrable row.base checked _ model.reading
      (fun sensor used fitted => (model.reading_measurable sensor used fitted).aemeasurable)
  have partition :
      (∫ x in domain row.base.rows, s.indicator model.likelihood x + sᶜ.indicator model.likelihood x) =
        ∫ x in domain row.base.rows, model.likelihood x := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases member : x ∈ s <;> simp [member]
  rw [integral_add (integrable.indicator hs) (integrable.indicator hs.compl)] at partition
  unfold WorldModel.evidence WorldModel.eventMass WorldModel.complementMass
  simp only [CalibratedPosteriorMeasure.uniformPrior_integral row.base checked (domain row.base.rows) Subset.rfl]
  rw [← add_div, partition]

/-- Likelihood in the original nuisance coordinates, with only the fitted instrument factors. -/
def physicalLikelihood (m : WorldModel w withheld) : (Fin n → ℝ) → ℝ :=
  registeredLikelihood (registeredSensors w withheld) m.calibrated

theorem likelihood_measurable (m : WorldModel w withheld) : Measurable (physicalLikelihood m) := by
  apply CalibratedPosteriorMeasure.registeredLikelihood_measurable
  intro s used fitted
  obtain ⟨c,member,rfl⟩ := sensor_source used
  exact m.calibratedMeasurable c member fitted

/-- The checked normalized base gives a probability measure on the original
coordinates, including for an extruded one-dimensional physical prior. -/
theorem prior_is_probability (w : World n) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) (verified : base.verified = true)
    (positive : 0 < base.integral []) : IsProbabilityMeasure (CoupledPosteriorPrior.originalPrior w) := by
  constructor
  rw [← CoupledPosteriorPrior.mapped_uniform_prior w hn built,Measure.map_apply (CoupledPosteriorDomain.clocks_continuous n).measurable MeasurableSet.univ,
    preimage_univ]
  exact CalibratedPosteriorMeasure.uniformPrior_univ base verified positive

theorem physical_likelihood_integrable (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) (verified : base.verified = true)
    (positive : 0 < base.integral []) : Integrable (physicalLikelihood m) (CoupledPosteriorPrior.originalPrior w) := by
  letI := prior_is_probability w hn built verified positive
  exact CalibratedPosteriorMeasure.registeredLikelihood_integrable_of_finite (CoupledPosteriorPrior.originalPrior w) (registeredSensors w withheld) m.calibrated
    (likelihood_measurable m).aemeasurable

#print axioms prior_is_probability
#print axioms physical_likelihood_integrable
#print axioms likelihood_measurable
#print axioms readingAt_iff_original
#print axioms WorldModel.fittedReadings
#print axioms original_prior_map
#print axioms original_prior_probability
#print axioms original_world_masses
#print axioms original_evidence_partition
end
end SciCert.UQ.CoupledPosteriorMeasure
