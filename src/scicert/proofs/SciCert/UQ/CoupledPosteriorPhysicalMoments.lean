import SciCert.Wire.StableSort
import SciCert.UQ.CoupledPosteriorPhysicalMixture
import SciCert.UQ.CalibratedMomentMeasure

/-! First moments of the original dated ODE target and the calibrated outputs of withheld instruments. -/
namespace SciCert.UQ.CoupledPosteriorPhysicalMoments

open MeasureTheory Set SciCert.Wire SciCert.Statistics
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (WorldIntegrals Reconstruction integrateWorld reconstruct clocks sensorOf)
open CoupledPosteriorPhysicalMixture (OriginalRoster requestWorld original_roster_of_reconstruct)
open CoupledPosteriorMeasure (WorldModel ReadingAt registeredSensors sensor_source reading_realizes replay_inputs)
open CalibratedPolygonPosterior (Sensor FirstMoment integrate_valid)
open CalibratedPosteriorMeasure (uniformPrior registeredLikelihood)
open CalibratedPosteriorBounds (Contains MassBound)
open CalibratedMomentBounds (ValidMoment worldMoment reportedMean)
open CalibratedPosteriorMixture (Prior ScenarioView FlatConditional)
open AffinePolygonMoments (Band)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)

/-- Withheld channels predict their physical calibrated outputs at the same shared assignment as the fit. -/
structure ForecastModel {n : Nat} (w : World n) (withheld : List String) extends WorldModel w withheld where
  withheldMeasurable : ∀ k ∈ withheld, Measurable (calibrated k)
  withheldPhysical : ∀ c ∈ w.channels, c.name ∈ withheld → ∀ z, AffineFeasibility.Fits n w.prior z →
    ReadingAt w c z (calibrated c.name z)

variable {n : Nat} {w : World n} {withheld : List String}

noncomputable def ForecastModel.originalObservable (m : ForecastModel w withheld) : Option String → (Fin n → ℝ) → ℝ
  | none => fun z => CoupledHistoryOriginals.signal w.targetProbe z (w.law.trajectory z) (m.targetOffset z)
  | some k => m.calibrated k

noncomputable def ForecastModel.observable (m : ForecastModel w withheld) (key : Option String) (x : Fin 2 → ℝ) : ℝ :=
  m.originalObservable key (clocks x)

theorem ForecastModel.original_measurable (m : ForecastModel w withheld) {key : Option String}
    (selected : key ∈ none :: withheld.map some) : Measurable (m.originalObservable key) := by
  cases key with
  | none => exact CoupledHistoryOriginals.canonical_signal_measurable w.targetProbe m.targetOffset m.targetMeasurable
  | some k => exact m.withheldMeasurable k (by simpa using selected)

noncomputable def ForecastModel.originalMoment (m : ForecastModel w withheld) (key : Option String) : ℝ :=
  ∫ z, m.originalObservable key z * CoupledPosteriorMeasure.physicalLikelihood m.toWorldModel z
    ∂(CoupledPosteriorPrior.originalPrior w)

noncomputable def ForecastModel.originalEvidence (m : ForecastModel w withheld) : ℝ :=
  ∫ z, CoupledPosteriorMeasure.physicalLikelihood m.toWorldModel z ∂(CoupledPosteriorPrior.originalPrior w)

noncomputable def ForecastModel.moment (m : ForecastModel w withheld) (key : Option String) (base : Region) : ℝ :=
  ∫ x in domain base.rows, m.observable key x * m.toWorldModel.likelihood x ∂(uniformPrior base)

private theorem withheld_source {name pin event order row} (run : integrateWorld name pin w event withheld order = some row)
    {k : String} (member : k ∈ withheld) :
    ∃ s ∈ registeredSensors w withheld, s.name = k ∧ s.fitted = false := by
  unfold integrateWorld at run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,check,_⟩ := Option.bind_eq_some_iff.mp run
  let cs := w.channels.stableSort (fun a b => a.name ≤ b.name)
  have valid : withheld.Nodup ∧ ∀ i ∈ withheld, i ∈ cs.map (fun c => c.name) := by
    by_contra bad
    change guard (withheld.Nodup ∧ ∀ i ∈ withheld, i ∈ cs.map (fun c => c.name)) = some _ at check
    have refused : (guard (withheld.Nodup ∧ ∀ i ∈ withheld, i ∈ cs.map (fun c => c.name)) :
        Option Unit) = none := by simp only [guard, bad, if_false]; rfl
    rw [refused] at check
    contradiction
  obtain ⟨c,hc,hk⟩ := List.mem_map.mp (valid.2 k member)
  refine ⟨sensorOf c (!withheld.contains c.name),List.mem_map.mpr ⟨c,hc,rfl⟩,hk,?_⟩
  change (!withheld.contains c.name) = false
  simp [hk,member]

theorem represents (m : ForecastModel w withheld) (dim : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base) (key : Option String)
    (registered : key ∈ none :: withheld.map some) :
    CalibratedMomentMeasure.Represents base (registeredSensors w withheld) (CalibratedPosteriorSensors.response w.target)
      key (m.observable key) := by
  intro x hx
  cases key with
  | none => exact m.toWorldModel.target_enclosed dim built x hx
  | some k =>
    have listed : k ∈ withheld := by simpa using registered
    intro s used named flag
    obtain ⟨c,member,rfl⟩ := sensor_source used
    change c.name = k at named
    subst k
    have fits := ((CoupledPosteriorDomain.domain_fits_iff w dim built x).mp hx).1
    exact reading_realizes c _ dim x fits _ (m.withheldPhysical c member listed _ fits)

private theorem observable_integrable (m : ForecastModel w withheld) (dim : n = 1 ∨ n = 2)
    {name pin event order row} (run : integrateWorld name pin w event withheld order = some row)
    (baseOK : row.base.verified = true) (key : Option String) (selected : key ∈ none :: withheld.map some) :
    IntegrableOn (fun x => m.observable key x * m.toWorldModel.likelihood x) (domain row.base.rows) := by
  have built := (replay_inputs name pin event order run).1
  have available : CalibratedMomentMeasure.ObservableRegistered (registeredSensors w withheld) key := by
    cases key with
    | none => trivial
    | some name => exact withheld_source run (show name ∈ withheld by simpa using selected)
  have measurable : Measurable (m.observable key) :=
    (m.original_measurable selected).comp (CoupledPosteriorDomain.clocks_continuous n).measurable
  exact CalibratedMomentMeasure.represents_integrable row.base baseOK _ _ key available _ _ measurable
    (represents m dim built key selected) (CalibratedPosteriorMeasure.registeredLikelihood_integrable row.base
      baseOK _ m.toWorldModel.reading (fun s hs fit => (m.toWorldModel.reading_measurable s hs fit).aemeasurable))

theorem original_integrals (m : ForecastModel w withheld) (dim : n = 1 ∨ n = 2) {base : Region}
    (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (key : Option String) (selected : key ∈ none :: withheld.map some) :
    m.toWorldModel.evidence base = m.originalEvidence ∧ m.moment key base = m.originalMoment key := by
  have likelihood := CoupledPosteriorMeasure.likelihood_measurable m.toWorldModel
  exact ⟨CoupledPosteriorPrior.original_prior_integral w dim built _ likelihood,
    CoupledPosteriorPrior.original_prior_integral w dim built _ ((m.original_measurable selected).mul likelihood)⟩

def rowChecks (row : WorldIntegrals) (w : World n) (withheld : List String) (key : Option String) : Bool :=
  match worldMoment key row.integral.masses with
  | none => false
  | some m => CalibratedMomentMeasure.verify row.base (registeredSensors w withheld)
      (CalibratedPosteriorSensors.response w.target) key m

def worldChecks (s : Reconstruction) (lookup : String → String → Option (World n)) : Bool :=
  s.worlds.all fun row => match lookup row.name row.lawPin with
    | none => false
    | some w => (none :: s.withheld.map some).all (rowChecks row w s.withheld)

theorem original_world_moment {name pin event order row} (m : ForecastModel w withheld) (dim : n = 1 ∨ n = 2)
    (run : integrateWorld name pin w event withheld order = some row) (baseOK : row.base.verified = true)
    (key : Option String) (selected : key ∈ none :: withheld.map some) (checked : rowChecks row w withheld key = true)
    {published : FirstMoment} (computed : worldMoment key row.integral.masses = some published) :
    ValidMoment published (m.toWorldModel.evidence row.base) (m.moment key row.base) := by
  obtain ⟨built,_,replay⟩ := replay_inputs name pin event order run
  have accepted : CalibratedMomentMeasure.verify row.base (registeredSensors w withheld)
      (CalibratedPosteriorSensors.response w.target) key published = true := by simpa [rowChecks,computed] using checked
  exact CalibratedMomentMeasure.verify_sound row.base _ _ key published accepted m.toWorldModel.reading (m.observable key)
    (integrate_valid replay).2.1 (m.toWorldModel.fittedReadings dim built)
    (fun s hs fit => (m.toWorldModel.reading_measurable s hs fit).aemeasurable)
    (represents m dim built key selected) (observable_integrable m dim run baseOK key selected)

def PhysicalMoments (s : Reconstruction) (lookup : String → String → Option (World n))
    (key : Option String) (e v : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧ ∃ m : ForecastModel w s.withheld,
    e row.name = m.originalEvidence ∧ v row.name = m.originalMoment key

def MeansSound (s : Reconstruction) (lookup : String → String → Option (World n)) : Prop :=
  ∀ (name : String) (p : Prior) (views : List (String × ScenarioView)) (view : ScenarioView) (c : FlatConditional),
    s.priors.lookup name = some p → s.scenarioViews = some views → views.lookup name = some view →
    view.conditional = some c → ∀ (key : Option String) (band : Band), key ∈ none :: s.withheld.map some →
    reportedMean key c = some band → ∀ e v : String → ℝ, PhysicalMoments s lookup key e v →
    0 < s.trueMass p e ∧ Contains band (s.trueMass p v / s.trueMass p e)

theorem reconstructed_physical_means {request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true) (lowers : s.worldMassLowersOK = true)
    (worlds : worldChecks s (requestWorld request recover) = true)
    (means : CalibratedMomentBounds.meansOK s.study = true) : MeansSound s (requestWorld request recover) := by
  have dim : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  have roster := original_roster_of_reconstruct parsed
  intro name p views view c hp hv hn hc key band listed reported e v models
  apply CalibratedMomentBounds.named_mean_encloses s.study means weights hp hv hn hc listed reported e v
  intro row member
  obtain ⟨source,hs,run⟩ := roster row member
  obtain ⟨w,hw,m,he,hm⟩ := models row member
  cases Option.some.inj (hs.symm.trans hw)
  have g := Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)
  have checked := List.all_eq_true.mp worlds row member
  simp only [hs] at checked
  have good := List.all_eq_true.mp checked key listed
  have lower : 0 ≤ row.integral.masses.evidence.1 ∧ 0 ≤ row.integral.masses.event.1 ∧
      0 ≤ row.integral.masses.complement.1 := of_decide_eq_true (List.all_eq_true.mp lowers row member)
  have bounds := CoupledPosteriorMeasure.original_world_masses source dim row.name row.lawPin s.eventBand s.withheld
    s.order m.toWorldModel run g.2
  change MassBound row.integral.masses.evidence (e row.name) ∧ _
  have transport := original_integrals m dim (replay_inputs row.name row.lawPin s.eventBand s.order run).1 key listed
  rw [he,← transport.1]
  refine ⟨⟨lower.1,bounds.1.1,bounds.1.2⟩,?_⟩
  intro data computed
  change ValidMoment data (e row.name) (v row.name)
  change worldMoment key row.integral.masses = some data at computed
  rw [he,← transport.1,hm,← transport.2]
  exact original_world_moment m dim run g.1 key listed good computed

#print axioms original_integrals
#print axioms original_world_moment
#print axioms reconstructed_physical_means
end SciCert.UQ.CoupledPosteriorPhysicalMoments
