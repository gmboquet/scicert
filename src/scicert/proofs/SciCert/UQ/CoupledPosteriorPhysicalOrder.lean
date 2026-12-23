import SciCert.UQ.CalibratedOrderMeasure
import SciCert.UQ.CoupledPosteriorPhysicalMixture

/-! Posterior order of two registered readings in elapsed physical seconds. All
three clock events use the likelihood of the original dated readings and the
uniform measure on the original constrained nuisance coordinates. -/
namespace SciCert.UQ.CoupledPosteriorPhysicalOrder

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineRegionBounds (domain)
open CalibratedPolygonPosterior (integrate_records)
open CalibratedPosteriorBounds (Direction Contains MassBound)
open CalibratedPosteriorMeasure (uniformPrior)
open CoupledHistoryOriginals (World Channel)
open CoupledPosteriorOriginals
open CoupledPosteriorMeasure (WorldModel registeredSensors physicalLikelihood likelihood_measurable)
open CoupledPosteriorPrior (originalPrior)
abbrev Clock := SciCert.Statistics.ContinuousForwardOriginals.Form

noncomputable section

def clockEvent {n : Nat} (d : Direction) (a b : Clock) : Set (Fin n → ℝ) :=
  match d with
  | .before => {z | a.value z < b.value z}
  | .after => {z | b.value z < a.value z}
  | .tie => {z | a.value z = b.value z}

theorem clockEvent_measurable (n : Nat) (d : Direction) (a b : Clock) :
    MeasurableSet (clockEvent (n := n) d a b) := by
  have ha := CoupledHistoryFlow.form_value_continuous n a
  have hb := CoupledHistoryFlow.form_value_continuous n b
  cases d
  · exact (isOpen_lt ha hb).measurableSet
  · exact (isOpen_lt hb ha).measurableSet
  · exact (isClosed_eq ha hb).measurableSet

theorem original_selection {n : Nat} (hn : n = 1 ∨ n = 2) (d : Direction) (a b : Clock) :
    CalibratedOrderMeasure.selection d (ageLag n a b) = clocks ⁻¹' clockEvent (n := n) d a b := by
  ext x
  cases d
  · exact first_before_iff hn a b x
  · change (ageLag n a b).realValue x < 0 ↔ b.value (clocks x : Fin n → ℝ) < a.value (clocks x)
    rw [original_lag_value hn]
    exact sub_neg
  · exact tie_iff hn a b x

def physicalMass {n w withheld} (m : @WorldModel n w withheld) (s : Set (Fin n → ℝ)) : ℝ :=
  ∫ z, s.indicator (physicalLikelihood m) z ∂(originalPrior w)

private theorem transport {n : Nat} {w : World n} {withheld base} (m : WorldModel w withheld)
    (hn : n = 1 ∨ n = 2) (built : CalibratedPosteriorStudy.physicalDomain w.box w.restrictions = some base)
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    (∫ x in domain base.rows, (clocks ⁻¹' s).indicator m.likelihood x ∂(uniformPrior base)) = physicalMass m s := by
  have pull : (clocks ⁻¹' s).indicator m.likelihood =
      fun x => s.indicator (physicalLikelihood m) (clocks x) := by
    funext x
    by_cases mem : clocks x ∈ s
    · simp only [Set.indicator_of_mem (show x ∈ clocks ⁻¹' s from mem),Set.indicator_of_mem mem] <;> rfl
    · rw [Set.indicator_of_notMem (show x ∉ clocks ⁻¹' s from mem),Set.indicator_of_notMem mem]
  rw [pull]
  exact CoupledPosteriorPrior.original_prior_integral w hn built _ ((likelihood_measurable m).indicator hs)

/-- The original rows fix a pair of clocks on the same physical datum before
any likelihood or conditional probability is considered. -/
def NamedClocks {n : Nat} (w : World n) (first second : String) (a b : Clock) : Prop :=
  ∃ c e : Channel w.law w.box w.start w.h w.steps,
    w.channels.find? (fun r => r.name == first) = some c ∧
    w.channels.find? (fun r => r.name == second) = some e ∧
    c.calibration.timeDatum = w.datum ∧ e.calibration.timeDatum = w.datum ∧
    a = c.probe.age ∧ b = e.probe.age

theorem replay_lag {n : Nat} {w : World n} {name pin event withheld order row}
    (run : integrateWorld name pin w event withheld order = some row) : orderLag? w order = some row.lag := by
  unfold integrateWorld at run
  iterate 3 obtain ⟨_,_,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨lag,pair,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,finish⟩ := Option.bind_eq_some_iff.mp run
  cases Option.some.inj finish
  exact pair

theorem clock_pair {n : Nat} {w : World n} {first second lag}
    (bound : orderLag? w (some (first,second)) = some (some lag)) :
    first ≠ second ∧ ∃ a b, NamedClocks w first second a b ∧ lag = ageLag n a b := by
  obtain ⟨ne,c,e,hc,he,dc,de,eq⟩ := original_order_lag w first second lag bound
  exact ⟨ne,c.probe.age,e.probe.age,⟨c,e,hc,he,dc,de,rfl,rfl⟩,eq⟩

private theorem named_unique {n : Nat} {w : World n} {first second a b a' b'}
    (u : NamedClocks w first second a b) (v : NamedClocks w first second a' b') : a = a' ∧ b = b' := by
  obtain ⟨c,e,hc,he,_,_,rfl,rfl⟩ := u
  obtain ⟨c',e',hc',he',_,_,rfl,rfl⟩ := v
  rw [hc] at hc'
  rw [he] at he'
  cases Option.some.inj hc'
  cases Option.some.inj he'
  exact ⟨rfl,rfl⟩

/-- One checked coupled world, with its measured likelihood and the two
original named clocks. The complementary mass includes ties for strict orders. -/
theorem original_order_integrals {n : Nat} (w : World n) (hn : n = 1 ∨ n = 2)
    (name pin : String) (event : Band) (withheld : List String) (first second : String)
    (m : WorldModel w withheld) (a b : Clock) (named : NamedClocks w first second a b)
    {row : WorldIntegrals} {lag : Form}
    (run : integrateWorld name pin w event withheld (some (first,second)) = some row)
    (hlag : row.lag = some lag) (geometry : row.integral.geometry = true)
    (checked : CalibratedOrderMeasure.check row.base (registeredSensors w withheld) lag row.integral.masses = true)
    (d : Direction) :
    let s := clockEvent (n := n) d a b
    let yes := physicalMass m s
    let no := physicalMass m sᶜ
    m.evidence row.base = yes + no ∧ Contains row.integral.masses.evidence (yes + no) ∧
      Contains (d.part row.integral.masses) yes ∧ Contains (d.other row.integral.masses) no := by
  obtain ⟨built,_,accepted⟩ := CoupledPosteriorMeasure.replay_inputs name pin event (some (first,second)) run
  rw [hlag] at accepted
  have source := replay_lag run
  rw [hlag] at source
  obtain ⟨_,a',b',named',eq⟩ := clock_pair source
  have ids := named_unique named' named
  rw [ids.1,ids.2] at eq
  subst lag
  have baseOK := List.all_eq_true.mp geometry row.base (integrate_records accepted (by simp))
  have measured : ∀ s ∈ registeredSensors w withheld, s.fitted = true →
      AEMeasurable (m.reading s.name) (volume.restrict (domain row.base.rows)) :=
    fun s hs hfit => (m.reading_measurable s hs hfit).aemeasurable
  have enclosed := CalibratedOrderMeasure.integrate_uniform_order row.base
    (CalibratedPosteriorSensors.response w.target) event (registeredSensors w withheld) _
    accepted geometry checked m.reading (m.fittedReadings hn built) measured d
  have splitMass := CalibratedOrderMeasure.order_partition row.base baseOK (registeredSensors w withheld)
    m.reading measured d (ageLag n a b)
  let sel := CalibratedOrderMeasure.selection d (ageLag n a b)
  let sourceEvent := clockEvent (n := n) d a b
  let yesPlan := ∫ x in domain row.base.rows, sel.indicator m.likelihood x ∂(uniformPrior row.base)
  let noPlan := ∫ x in domain row.base.rows, selᶜ.indicator m.likelihood x ∂(uniformPrior row.base)
  change m.evidence row.base = yesPlan + noPlan at splitMass
  change Contains row.integral.masses.evidence (m.evidence row.base) ∧
    Contains (d.part row.integral.masses) yesPlan ∧ Contains (d.other row.integral.masses) noPlan at enclosed
  have select : sel = clocks ⁻¹' sourceEvent := original_selection hn d a b
  have other : selᶜ = clocks ⁻¹' sourceEventᶜ := congrArg (fun A : Set (Fin 2 → ℝ) => Aᶜ) select
  have hs := clockEvent_measurable n d a b
  have yes : yesPlan = physicalMass m sourceEvent := by
    dsimp only [yesPlan]
    rw [select]
    exact transport m hn built sourceEvent hs
  have no : noPlan = physicalMass m sourceEventᶜ := by
    dsimp only [noPlan]
    rw [other]
    exact transport m hn built sourceEventᶜ hs.compl
  rw [yes,no] at splitMass enclosed
  exact ⟨splitMass,splitMass ▸ enclosed.1,enclosed.2⟩

end
end SciCert.UQ.CoupledPosteriorPhysicalOrder

namespace SciCert.UQ.CoupledPosteriorOriginals

open CoupledHistoryOriginals (World)
open CoupledPosteriorPhysicalMixture (OriginalRoster)
open CoupledPosteriorMeasure (WorldModel registeredSensors)
open CoupledPosteriorPhysicalOrder (NamedClocks Clock clockEvent physicalMass original_order_integrals)
open CalibratedPosteriorBounds (Direction Contains MassBound)
open CalibratedPosteriorMixture (Prior ScenarioView FlatConditional)
open AffinePolygonMoments (Band Form)

noncomputable section

private def goodOrderLowers (r : WorldIntegrals) (d : Direction) : Bool :=
  decide (0 ≤ (d.part r.integral.masses).1 ∧ 0 ≤ (d.other r.integral.masses).1)

/-- Replay the calibration/clock partition of each original world. One split
checks the strict forward, reverse and tie bands and their complements. -/
def Reconstruction.worldOrderChecks {n : Nat} (s : Reconstruction)
    (lookup : String → String → Option (World n)) : Bool :=
  if s.order.isNone then true else
    s.worlds.all fun r =>
      match lookup r.name r.lawPin, r.lag with
      | some w, some lag =>
        (CalibratedOrderMeasure.check r.base (registeredSensors w s.withheld) lag r.integral.masses &&
          decide (0 ≤ r.integral.masses.evidence.1)) &&
          [Direction.before,.after,.tie].all (goodOrderLowers r)
      | _, _ => false

private theorem checked_row {n : Nat} {s : Reconstruction} {lookup : String → String → Option (World n)}
    {first second : String} (registered : s.order = some (first,second))
    (allOK : s.worldOrderChecks lookup = true) {row : WorldIntegrals} (member : row ∈ s.worlds)
    {w} (hw : lookup row.name row.lawPin = some w) :
    ∃ lag, row.lag = some lag ∧
      CalibratedOrderMeasure.check row.base (registeredSensors w s.withheld) lag row.integral.masses = true ∧
      0 ≤ row.integral.masses.evidence.1 ∧
      ∀ d : Direction, 0 ≤ (d.part row.integral.masses).1 ∧ 0 ≤ (d.other row.integral.masses).1 := by
  unfold Reconstruction.worldOrderChecks at allOK
  rw [registered] at allOK
  have checked := List.all_eq_true.mp allOK row member
  cases hl : row.lag with
  | none => simp [hw,hl] at checked
  | some lag =>
    simp only [hw,hl,Bool.and_eq_true,decide_eq_true_eq] at checked
    refine ⟨lag,rfl,checked.1.1,checked.1.2,?_⟩
    intro d
    have present : d ∈ [Direction.before,.after,.tie] := by cases d <;> simp
    exact of_decide_eq_true (List.all_eq_true.mp checked.2 d present)

/-- Which actual per-world likelihood integrals are combined under the named
priors. Each mass pair uses a single choice of physical calibrated responses
and the same nuisance assignment for both elapsed times. -/
def Reconstruction.originalOrderMasses {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n))
    (first second : String) (d : Direction) (a b : String → ℝ) : Prop :=
  ∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧
    ∃ (m : WorldModel w s.withheld) (u v : Clock), NamedClocks w first second u v ∧
      a row.name = physicalMass m (clockEvent d u v) ∧ b row.name = physicalMass m (clockEvent d u v)ᶜ

theorem Reconstruction.physical_order_rows {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup) (geometry : s.geometry = true)
    (checked : s.worldOrderChecks lookup = true) {first second : String} (registered : s.order = some (first,second))
    (d : Direction) (a b : String → ℝ) (model : s.originalOrderMasses lookup first second d a b) :
    ∀ row ∈ s.worlds, MassBound row.integral.masses.evidence (a row.name + b row.name) ∧
      MassBound (d.part row.integral.masses) (a row.name) ∧ MassBound (d.other row.integral.masses) (b row.name) := by
  intro row member
  obtain ⟨source,hsource,run⟩ := roster row member
  obtain ⟨w,hw,m,u,v,named,ha,hb⟩ := model row member
  have same := Option.some.inj (hsource.symm.trans hw)
  subst source
  obtain ⟨lag,hlag,ok,he,hd⟩ := checked_row registered checked member hw
  rw [registered] at run
  have g := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp geometry row member)).2
  obtain ⟨_,e,p,q⟩ := original_order_integrals w hn row.name row.lawPin s.eventBand s.withheld first second
    m u v named run hlag g ok d
  rw [ha,hb]
  exact ⟨⟨he,e.1,e.2⟩,⟨(hd d).1,p.1,p.2⟩,⟨(hd d).2,q.1,q.2⟩⟩

private theorem positive_view_of_hulls (s : Reconstruction) {first second : String}
    (registered : s.order = some (first,second)) {hulls : List Band} (published : s.orderBounds = some (some hulls))
    {name : String} {p : Prior} (prior : s.priors.lookup name = some p) :
    ∃ views v, s.scenarioViews = some views ∧ views.lookup name = some v ∧ 0 < v.normalizer.1 := by
  cases reports : s.scenarioViews with
  | none => simp [Reconstruction.orderBounds,reports] at published
  | some views =>
    simp [Reconstruction.orderBounds,reports,registered] at published
    -- Each component hull collects a positively normalized band from every named view.
    obtain ⟨_,firstHull,_⟩ := Option.bind_eq_some_iff.mp published
    obtain ⟨_,parts,_⟩ := Option.bind_eq_some_iff.mp firstHull
    obtain ⟨v,chosen⟩ := s.study.view_of_prior prior reports
    have present : (name,v) ∈ views := by
      obtain ⟨a,b,rfl,_⟩ := List.lookup_eq_some_iff.mp chosen
      simp
    obtain ⟨band,_,component⟩ := CalibratedPosteriorStudy.map_some_member _ views parts present
    refine ⟨views,v,?_,chosen,?_⟩
    · first | exact reports | rfl
    · change (do
        guard (0 < v.normalizer.1)
        let c ← v.conditional
        guard (c.orders.length = 3)
        c.orders[0]?) = some band at component
      by_contra bad
      simp [bad] at component

/-- Published probabilities refer to the named original clocks, including the
almost-sure label, under all registered priors with defined conditioning. An
upper normalizer of zero establishes actual zero evidence. -/
def Reconstruction.physicalOrderSound {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n)) : Prop :=
  ∀ first second : String, s.order = some (first,second) →
    (∀ row ∈ s.worlds, ∃ w, lookup row.name row.lawPin = some w ∧ first ≠ second ∧
      ∃ u v, NamedClocks w first second u v ∧ row.lag = some (ageLag n u v)) ∧
    (∀ (d : Direction) (a b : String → ℝ), s.originalOrderMasses lookup first second d a b →
      s.orderMassBounds d a b ∧ ∀ (name : String) (p : Prior), s.priors.lookup name = some p →
      let evidence := s.trueMass p a + s.trueMass p b
      let probability := s.trueMass p a / evidence
      (∀ (views : List (String × ScenarioView)) (v : ScenarioView),
        s.scenarioViews = some views → views.lookup name = some v →
        MassBound v.normalizer evidence ∧ (v.normalizer.2 = 0 → evidence = 0) ∧
        (∀ c : FlatConditional, v.conditional = some c → 0 < evidence ∧
          ∀ band : Band, c.orders[d.index]? = some band → Contains band probability)) ∧
      (∀ (hulls : List Band) (band : Band), s.orderBounds = some (some hulls) →
        hulls[d.index]? = some band → 0 < evidence ∧ Contains band probability)) ∧
    (∀ label : String, s.relation = some (some label) →
      ∃ d : Direction, relationNames[d.index]? = some label ∧
        ∀ (a b : String → ℝ), s.originalOrderMasses lookup first second d a b →
        ∀ (name : String) (p : Prior), s.priors.lookup name = some p →
          0 < s.trueMass p a + s.trueMass p b ∧ s.trueMass p a / (s.trueMass p a + s.trueMass p b) = 1)

theorem Reconstruction.physical_order_sound {n : Nat} (s : Reconstruction) (lookup : String → String → Option (World n))
    (hn : n = 1 ∨ n = 2) (roster : OriginalRoster s lookup) (geometry : s.geometry = true)
    (weights : s.registeredWeightsOK = true) (checked : s.worldOrderChecks lookup = true) : s.physicalOrderSound lookup := by
  intro first second registered
  constructor
  · intro row member
    obtain ⟨w,hw,run⟩ := roster row member
    obtain ⟨lag,hlag,_⟩ := checked_row registered checked member hw
    rw [registered] at run
    have pair := CoupledPosteriorPhysicalOrder.replay_lag run
    rw [hlag] at pair
    obtain ⟨distinct,u,v,named,eq⟩ := CoupledPosteriorPhysicalOrder.clock_pair pair
    exact ⟨w,hw,distinct,u,v,named,eq ▸ hlag⟩
  constructor
  · intro d a b physical
    have rows := s.physical_order_rows lookup hn roster geometry checked registered d a b physical
    have bounded : s.orderMassBounds d a b := fun row member => (rows row member).2
    refine ⟨bounded,?_⟩
    intro name p selected
    have evidence {views v} (reports : s.scenarioViews = some views) (chosen : views.lookup name = some v) :
        MassBound v.normalizer (s.trueMass p a + s.trueMass p b) := by
      rw [← s.study.trueMass_add p a b]
      exact s.study.normalizer_encloses weights selected reports chosen (fun k => a k + b k)
        (fun row member => (rows row member).1)
    constructor
    · intro views v reports chosen
      have enclosed := evidence reports chosen
      refine ⟨enclosed,fun zero => enclosed.zero_of_upper zero,?_⟩
      intro c published
      have positive := enclosed.positive_of_lower (s.study.normalizer_positive_of_conditional weights selected reports chosen published)
      refine ⟨positive,?_⟩
      intro band entry
      exact s.order_sound weights d name p views v c band (by simp [Reconstruction.study,registered])
        selected reports chosen published entry a b bounded positive
    · intro hulls band published entry
      obtain ⟨views,v,reports,chosen,lower⟩ := positive_view_of_hulls s registered published selected
      have positive := (evidence reports chosen).positive_of_lower lower
      exact ⟨positive,s.order_bounds_sound weights d hulls band published entry name p selected a b bounded positive⟩
  · intro label published
    obtain ⟨d,named,certain⟩ := s.relation_probability_one weights label published
    obtain ⟨_,views,j,reports,_,allPriors⟩ := s.relation_sound label published
    refine ⟨d,named,?_⟩
    intro a b physical name p selected
    have rows := s.physical_order_rows lookup hn roster geometry checked registered d a b physical
    obtain ⟨v,_,chosen,lower,_⟩ := allPriors name p selected
    have enclosed := s.study.normalizer_encloses weights selected reports chosen (fun k => a k + b k)
      (fun row member => (rows row member).1)
    rw [s.study.trueMass_add p a b] at enclosed
    have positive := enclosed.positive_of_lower lower
    exact ⟨positive,certain name p selected a b (fun row member => (rows row member).2) positive⟩

end
end SciCert.UQ.CoupledPosteriorOriginals

namespace SciCert.UQ.CoupledPosteriorPhysicalOrder

open SciCert.Wire
open CoupledHistoryOriginals (World)
open CoupledPosteriorOriginals (Reconstruction reconstruct)
open CoupledPosteriorPhysicalMixture (requestWorld original_roster_of_reconstruct)

theorem reconstructed_physical_order {n request physicalModel wrapperPin targetId}
    {recover : Value → String → String → Option (World n)} {s : Reconstruction}
    (parsed : reconstruct request physicalModel wrapperPin targetId recover = some s)
    (geometry : s.geometry = true) (weights : s.registeredWeightsOK = true)
    (checked : s.worldOrderChecks (requestWorld request recover) = true) :
    s.physicalOrderSound (requestWorld request recover) := by
  have dimension : n = 1 ∨ n = 2 := by
    by_contra bad
    have refused : (guard (n = 1 ∨ n = 2) : Option Unit) = none := by simp [guard, bad]
    change (guard (n = 1 ∨ n = 2) >>= _) = some s at parsed
    rw [refused] at parsed
    contradiction
  exact s.physical_order_sound _ dimension (original_roster_of_reconstruct parsed) geometry weights checked

#print axioms original_selection
#print axioms original_order_integrals
#print axioms CoupledPosteriorOriginals.Reconstruction.physical_order_rows
#print axioms CoupledPosteriorOriginals.Reconstruction.physical_order_sound
#print axioms reconstructed_physical_order

end SciCert.UQ.CoupledPosteriorPhysicalOrder
