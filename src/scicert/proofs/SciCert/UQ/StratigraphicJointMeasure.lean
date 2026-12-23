import SciCert.UQ.StratigraphicMomentMeasure
import SciCert.UQ.StratigraphicOrderMeasure
import SciCert.UQ.StratigraphicWorldWeights

/-! Interpret all stratigraphic posterior fields using one family of
original fitted signals and their restrictions to the held-out dates. -/
namespace SciCert.UQ.StratigraphicJointMeasure

open MeasureTheory Set
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPosteriorBounds (Contains Direction MassBound weightedMass_add)
open CalibratedPolygonPosterior (integrate_records)
open CalibratedPosteriorMeasure
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (ScenarioReport Conditional scenarios followupProbabilities)
open StratigraphicPosteriorReports
open StratigraphicPosteriorMeasure (PhysicalMasses PhysicalNamedTargetEncloses PhysicalTargetEncloses)
open StratigraphicWorldWeights (PhysicalEvidence PhysicalWeightsEnclose)
open StratigraphicDateMeasure (PhysicalDateMasses PhysicalDatePredictions priorEvidence)
open StratigraphicMomentMeasure (WorldObservables observables PhysicalMoments PhysicalMeansEnclose reportedMean)
open StratigraphicOrderMeasure (PhysicalOrderMasses PhysicalOrderEncloses geologicalEvent geological_selection relationName)

def available (s : Reconstruction) (phase : Bool) : Bool :=
  s.archives.all fun a => (a.inputs.domains phase).isSome

def distinctPriors (s : Reconstruction) : Bool := decide ((s.priors.map Prod.fst).Nodup)

noncomputable section

private abbrev Point := Fin 2 → ℝ

abbrev SignalFamily (s : Reconstruction) :=
  ∀ a ∈ s.archives, ∀ w ∈ a.worlds, WorldObservables w a.inputs.fitted (observables s)

structure WorldValues where
  evidence : ℝ
  event : ℝ
  complement : ℝ
  moment : Option String → ℝ
  order : Direction → ℝ
  orderComplement : Direction → ℝ

private def emptyValues : WorldValues := ⟨0,0,0,fun _ => 0,fun _ => 0,fun _ => 0⟩

def orderEvent (a : ArchiveIntegrals) (d : Direction) : Set Point :=
  a.clock.elim ∅ (fun clock => geologicalEvent clock d)

theorem orderEvent_measurable (a : ArchiveIntegrals) (d : Direction) : MeasurableSet (orderEvent a d) := by
  cases found : a.clock with
  | none => simp [orderEvent,found]
  | some clock =>
    simpa only [orderEvent,found,Option.elim_some,← geological_selection clock d] using
      CalibratedOrderMeasure.selection_measurable d clock.lag

/-- All fields use the same fitted likelihood and the same physical prior.
Only the dated support changes with the phase. -/
def integrateWorld (a : ArchiveIntegrals) {w keys}
    (fitted : WorldObservables w a.inputs.fitted keys) (phase : Bool) : WorldValues :=
  let support := datedSupport ((a.inputs.domains phase).getD [])
  let prior := uniformPrior a.inputs.prior
  let likelihood := registeredLikelihood w.registered fitted.reading
  let event := targetEvent (fitted.observable none) a.inputs.event
  ⟨∫ x in support, likelihood x ∂prior,
    ∫ x in support, event.indicator likelihood x ∂prior,
    ∫ x in support, eventᶜ.indicator likelihood x ∂prior,
    fun key => ∫ x in support, fitted.observable key x * likelihood x ∂prior,
    fun d => ∫ x in support, (orderEvent a d).indicator likelihood x ∂prior,
    fun d => ∫ x in support, (orderEvent a d)ᶜ.indicator likelihood x ∂prior⟩

private def signalTable (s : Reconstruction) (signals : SignalFamily s) :
    List (WorldId × (Bool → WorldValues)) :=
  s.archives.attach.flatMap fun a => a.val.worlds.attach.map fun w =>
    ((a.val.name,w.val.name),integrateWorld a.val (signals a.val a.property w.val w.property))

private theorem signalTable_ids (s : Reconstruction) (signals : SignalFamily s) :
    (signalTable s signals).map Prod.fst = s.worldIds := by
  have localNames (a : {a // a ∈ s.archives}) :
      (a.val.worlds.attach.map (fun w =>
        ((a.val.name,w.val.name),integrateWorld a.val (signals a.val a.property w.val w.property)))).map Prod.fst =
      a.val.worlds.map (fun w => (a.val.name,w.name)) := by
    rw [List.map_map]
    exact List.attach_map_val (l := a.val.worlds) (f := fun w => (a.val.name,w.name))
  unfold signalTable Reconstruction.worldIds
  simp only [List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def]
  apply congrArg List.flatten
  calc
    _ = s.archives.attach.map (fun a => a.val.worlds.map (fun w => (a.val.name,w.name))) :=
      List.map_congr_left (fun a _ => by simpa only [List.map_map,Function.comp_def] using localNames a)
    _ = _ := List.attach_map_val (l := s.archives) (f := fun a => a.worlds.map (fun w => (a.name,w.name)))

def values (s : Reconstruction) (signals : SignalFamily s) (phase : Bool) (id : WorldId) : WorldValues :=
  (((signalTable s signals).lookup id).map (fun world => world phase)).getD emptyValues

theorem values_at (s : Reconstruction) (signals : SignalFamily s) (unique : s.worldIds.Nodup)
    (a : ArchiveIntegrals) (ha : a ∈ s.archives) (w : WorldIntegrals) (hw : w ∈ a.worlds) (phase : Bool) :
    values s signals phase (a.name,w.name) = integrateWorld a (signals a ha w hw) phase := by
  have present : ((a.name,w.name),integrateWorld a (signals a ha w hw)) ∈ signalTable s signals := by
    unfold signalTable
    refine List.mem_flatMap.mpr ⟨⟨a,ha⟩,List.mem_attach _ _,?_⟩
    exact List.mem_map.mpr ⟨⟨w,hw⟩,List.mem_attach _ _,rfl⟩
  have distinct : ((signalTable s signals).map Prod.fst).Nodup := by
    simpa only [signalTable_ids] using unique
  have indexed := lookup_member_of_nodup distinct present
  simp [values,indexed]

theorem available_regions {s : Reconstruction} {phase : Bool} (checked : available s phase = true)
    (a : ArchiveIntegrals) (ha : a ∈ s.archives) : ∃ regions, a.inputs.domains phase = some regions := by
  unfold available at checked
  have selected := List.all_eq_true.mp checked a ha
  cases h : a.inputs.domains phase with
  | none => simp [h] at selected
  | some regions => exact ⟨regions,rfl⟩

theorem distinct_world_ids (s : Reconstruction) (phase : Bool) {rows : Rows}
    (opened : s.phaseIntegrals phase = some rows) (checked : StratigraphicWorldWeights.phaseChecks s rows = true) :
    s.worldIds.Nodup := by
  unfold StratigraphicWorldWeights.phaseChecks at checked
  have registered := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  rw [← s.phaseIntegrals_ids phase opened]
  exact registered.1

private theorem physical_fields (s : Reconstruction) (phase : Bool) (signals : SignalFamily s)
    (unique : s.worldIds.Nodup) (checked : available s phase = true) (source : ∀ a ∈ s.archives, a.SourceSound) :
    let v := values s signals phase
    PhysicalEvidence s phase (fun id => (v id).evidence) ∧
    PhysicalMasses s phase (fun id => (v id).event) (fun id => (v id).complement) ∧
    PhysicalMoments s phase (fun id => (v id).evidence) (fun key id => (v id).moment key) ∧
    ((∀ a ∈ s.archives, ∃ clock, a.clock = some clock) →
      ∀ d, PhysicalOrderMasses s phase d (fun id => (v id).order d) (fun id => (v id).orderComplement d)) := by
  dsimp only
  have phaseData (a : ArchiveIntegrals) (ha : a ∈ s.archives) (w : WorldIntegrals) (hw : w ∈ a.worlds) :
      ∃ regions, a.inputs.domains phase = some regions ∧
        ∃ data : WorldObservables w regions (observables s),
          data.reading = (signals a ha w hw).reading ∧ data.observable = (signals a ha w hw).observable := by
    obtain ⟨regions,selected⟩ := available_regions checked a ha
    obtain ⟨data,read,obs,_⟩ := (signals a ha w hw).phases a (source a ha) (by simp [observables]) phase regions selected
    exact ⟨regions,selected,data,read,obs⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha w hw
    obtain ⟨regions,selected,data,read,_⟩ := phaseData a ha w hw
    refine ⟨regions,selected,data.toWorldReadings,?_⟩
    simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,
      StratigraphicDateMeasure.WorldReadings.evidence,read]
  · intro a ha w hw
    obtain ⟨regions,selected,data,read,obs⟩ := phaseData a ha w hw
    let target := data.targetRealization a (by simp [observables])
    refine ⟨regions,selected,target,?_,?_⟩
    all_goals
      simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,target,
        WorldObservables.targetRealization,StratigraphicPosteriorMeasure.WorldRealization.eventMass,
        StratigraphicPosteriorMeasure.WorldRealization.complementMass,read,obs]
  · intro a ha w hw
    obtain ⟨regions,selected,data,read,obs⟩ := phaseData a ha w hw
    refine ⟨regions,selected,data,?_,?_⟩
    · simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,
        StratigraphicDateMeasure.WorldReadings.evidence,read]
    · intro key _
      simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,
        WorldObservables.moment,read,obs]
  · intro clocks d a ha w hw
    obtain ⟨clock,registered⟩ := clocks a ha
    obtain ⟨regions,selected,data,read,_⟩ := phaseData a ha w hw
    refine ⟨clock,registered,regions,selected,data.toWorldReadings,?_,?_⟩
    all_goals
      simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,
        StratigraphicOrderMeasure.geologicalMass,orderEvent,registered,Option.elim_some,read]

private theorem phase_partitions (s : Reconstruction) (phase : Bool) (signals : SignalFamily s)
    (unique : s.worldIds.Nodup) (checked : available s phase = true) (source : ∀ a ∈ s.archives, a.SourceSound)
    (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    {rows : Rows} (opened : s.phaseIntegrals phase = some rows) :
    ∀ row ∈ rows,
      let v := values s signals phase row.1
      v.evidence = v.event + v.complement ∧ ∀ d, v.evidence = v.order d + v.orderComplement d := by
  intro row used
  obtain ⟨a,ha,w,hw,id,reported⟩ := s.phaseIntegrals_source phase opened used
  obtain ⟨regions,selected⟩ := available_regions checked a ha
  let fitted := signals a ha w hw
  obtain ⟨data,read,_,_⟩ := fitted.phases a (source a ha) (by simp [observables]) phase regions selected
  have run := (source a ha).replayed w hw phase regions row.2 selected reported
  obtain ⟨prior,trace,ordered⟩ := a.phase_geometry (source a ha) (List.all_eq_true.mp geometry a ha)
    (List.all_eq_true.mp separation a ha) w hw phase regions row.2 selected reported
  have verified (r : Region) (hr : r ∈ regions) : r.verified = true :=
    List.all_eq_true.mp trace r (integrate_records run hr)
  have disjoint := datedSeparation_sound regions a.inputs.dateCoordinate verified ordered
  let f := registeredLikelihood w.registered fitted.reading
  have integrable : IntegrableOn f (datedSupport regions) := by
    apply (regionalIntegral_support regions f disjoint ?_).1
    intro r hr
    exact registeredLikelihood_integrable r (verified r hr) w.registered fitted.reading
      (by simpa only [read] using data.measured r hr)
  have included := datedSupport_subset regions ((source a ha).contained phase regions selected)
  have split (sel : Set Point) (measurable : MeasurableSet sel) := CalibratedOrderMeasure.support_partition
    a.inputs.prior prior (datedSupport regions) sel included measurable f integrable
  dsimp only
  rw [id,values_at s signals unique a ha w hw]
  simp only [integrateWorld,selected,Option.getD_some]
  exact ⟨split _ (fitted.targetRealization a (by simp [observables])).measurable,
    fun d => split _ (orderEvent_measurable a d)⟩

structure PosteriorValues where
  normalizer : ℝ
  world : WorldId → ℝ
  archive : String → ℝ
  target : ℝ
  mean : Option String → ℝ
  order : Direction → ℝ

def posteriorValues (s : Reconstruction) (phase : Bool) (signals : SignalFamily s) (rows : Rows) (p : Prior) :
    PosteriorValues :=
  let v := values s signals phase
  let z := mass rows p (fun id => (v id).evidence)
  ⟨z, fun id => (weight p id : ℝ)*(v id).evidence / z,
    fun archive => mass (rows.filter (fun row => row.1.1 == archive)) p (fun id => (v id).evidence) / z,
    mass rows p (fun id => (v id).event) / z,
    fun key => mass rows p (fun id => (v id).moment key) / z,
    fun d => mass rows p (fun id => (v id).order d) / z⟩

structure ConditionalInterpretation (s : Reconstruction) (realized : PosteriorValues) (c : Conditional) : Prop where
  positive : 0 < realized.normalizer
  worldNames : c.worlds.map Prod.fst = s.worldIds
  archiveNames : c.archives.map Prod.fst = StratigraphicWorldWeights.archiveNames s
  worlds : ∀ id band, (id,band) ∈ c.worlds → Contains band (realized.world id)
  archives : ∀ name band, (name,band) ∈ c.archives → Contains band (realized.archive name)
  target : Contains c.target realized.target
  means : ∀ key ∈ observables s, ∀ band, reportedMean key c = some band → Contains band (realized.mean key)
  order : s.order = true → ∀ d band, c.orders[d.index]? = some band → Contains band (realized.order d)

structure ReportInterpretation (s : Reconstruction) (realized : PosteriorValues) (reports : Reports)
    (r : ScenarioReport) : Prop where
  evidence : MassBound r.normalizer realized.normalizer
  zero : r.normalizer.2 = 0 → realized.normalizer = 0
  available : r.conditional.isSome = true ↔ 0 < r.normalizer.1
  conditional : ∀ c, r.conditional = some c → ConditionalInterpretation s realized c
  targetRange : ∀ hull, enclosure none reports = some hull → 0 < realized.normalizer ∧ Contains hull realized.target
  orderRanges : s.order = true → ∀ d hull, enclosure (some d) reports = some hull →
    0 < realized.normalizer ∧ Contains hull (realized.order d)
  relation : s.order = true → ∀ label, StratigraphicPosteriorReports.relation reports = some label →
    ∃ d, label = relationName d ∧ 0 < realized.normalizer ∧ realized.order d = 1

def PhaseSound (s : Reconstruction) (phase : Bool) : Prop :=
  ∀ signals : SignalFamily s, ∀ rows reports,
    s.phaseIntegrals phase = some rows → scenarios s phase = some reports →
    ∀ name p, (name,p) ∈ s.priors → ∀ r, (name,r) ∈ reports →
      ReportInterpretation s (posteriorValues s phase signals rows p) reports r

private theorem sum_partition (rows : Rows) (p : Prior) (e a b : WorldId → ℝ)
    (split : ∀ r ∈ rows, e r.1 = a r.1 + b r.1) : mass rows p e = mass rows p a + mass rows p b := by
  unfold mass
  rw [← weightedMass_add]
  unfold CalibratedPosteriorBounds.weightedMass
  apply congrArg List.sum
  exact List.map_congr_left (fun r hr => by simp only [split r hr])

private theorem has_conditional {reports : Reports} {d : Option Direction} {name : String} {r : ScenarioReport}
    (member : (name,r) ∈ reports) {hull : Band} (published : enclosure d reports = some hull) :
    ∃ c, r.conditional = some c := by
  obtain ⟨bands,collected,_⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨band,_,componentRun⟩ := CalibratedPosteriorStudy.map_some_member (component d) reports collected member
  cases entered : r.conditional with
  | none => simp [component,entered] at componentRun
  | some c => exact ⟨c,rfl⟩

theorem phase_sound (s : Reconstruction) (phase : Bool)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    (support : available s phase = true) (priors : distinctPriors s = true)
    (checks : (s.phaseIntegrals phase).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (weights : PhysicalWeightsEnclose s phase) (moments : PhysicalMeansEnclose s phase)
    (targets : PhysicalNamedTargetEncloses s phase) (targetRange : PhysicalTargetEncloses s phase)
    (ordering : s.order = true → (∀ a ∈ s.archives, ∃ clock, a.clock = some clock) ∧ PhysicalOrderEncloses s phase) :
    PhaseSound s phase := by
  intro signals rows reports opened reported name p registered r member
  have verified : StratigraphicWorldWeights.phaseChecks s rows = true := by simpa [opened] using checks
  have unique := distinct_world_ids s phase opened verified
  have names : (s.priors.map Prod.fst).Nodup := of_decide_eq_true priors
  have distinct : (reports.map Prod.fst).Nodup := by
    simpa only [scenarioNames s phase opened reported] using names
  have same_report (candidate : ScenarioReport) (inReport : (name,candidate) ∈ reports) : candidate = r :=
    Option.some.inj ((lookup_member_of_nodup distinct inReport).symm.trans (lookup_member_of_nodup distinct member))
  let v := values s signals phase
  let realized := posteriorValues s phase signals rows p
  let ev := fun id => (v id).evidence
  let yes := fun id => (v id).event
  let no := fun id => (v id).complement
  obtain ⟨physicalEvidence,physicalTarget,physicalMoments,physicalOrders⟩ :=
    physical_fields s phase signals unique support source
  have partitions := phase_partitions s phase signals unique support source geometry separation opened
  have eventTotal : realized.normalizer = mass rows p yes + mass rows p no :=
    sum_partition rows p ev yes no (fun row used => (partitions row used).1)
  have orderTotal (d : Direction) :
      realized.normalizer = mass rows p (fun id => (v id).order d) + mass rows p (fun id => (v id).orderComplement d) :=
    sum_partition rows p ev _ _ (fun row used => (partitions row used).2 d)
  obtain ⟨weighted,present,normalizer,zero,availability,model⟩ :=
    weights rows reports opened reported name p registered ev physicalEvidence
  have exactReport := same_report weighted present
  subst weighted
  have order_masses (enabled : s.order = true) (d : Direction) :
      PhysicalOrderMasses s phase d (fun id => (v id).order d) (fun id => (v id).orderComplement d) :=
    physicalOrders (ordering enabled).1 d
  refine ⟨normalizer,zero,availability,?_,?_,?_,?_⟩
  · intro c conditioned
    obtain ⟨positive,worldNames,_,archiveNames,_,worldBands,archiveBands⟩ := model c conditioned
    have targetPositive : 0 < mass rows p yes + mass rows p no := by
      rw [← eventTotal]
      exact positive
    obtain ⟨targetRow,entered,target⟩ := targets rows reports opened reported name p registered yes no
      physicalTarget targetPositive
    have targetBand := target c (by simpa only [same_report targetRow entered] using conditioned)
    obtain ⟨meanRow,inMeans,_,mean⟩ := moments rows reports opened reported name p registered ev
      (fun key id => (v id).moment key) physicalMoments
    have allMeans := (mean c (by simpa only [same_report meanRow inMeans] using conditioned)).2
    refine ⟨positive,worldNames,archiveNames,fun i b h => (worldBands i b h).1,archiveBands,?_,allMeans,?_⟩
    · rw [← eventTotal] at targetBand
      exact targetBand
    · intro enabled d band output
      obtain ⟨orderRow,entered,_,_,namedOrder,_⟩ :=
        (ordering enabled).2 rows reports opened reported d _ _ (order_masses enabled d) name p registered
      have bandBound := (namedOrder c (by simpa only [same_report orderRow entered] using conditioned)).2 band output
      rw [← orderTotal d] at bandBound
      exact bandBound
  · intro hull published
    obtain ⟨c,conditioned⟩ := has_conditional member published
    have positive : 0 < realized.normalizer := (model c conditioned).1
    have bounded := targetRange rows reports opened reported hull published name p registered yes no physicalTarget
      (by rw [← eventTotal]; exact positive)
    rw [← eventTotal] at bounded
    exact ⟨positive,bounded⟩
  · intro enabled d hull published
    obtain ⟨_,_,_,_,_,ranges⟩ :=
      (ordering enabled).2 rows reports opened reported d _ _ (order_masses enabled d) name p registered
    have bounded := ranges hull published
    rw [← orderTotal d] at bounded
    exact bounded
  · intro enabled label published
    obtain ⟨d,same,almostSure⟩ := StratigraphicOrderMeasure.physical_order_relation s phase (ordering enabled).2
      rows reports opened reported label published
    have exactValue := almostSure _ _ (order_masses enabled d) name p registered
    rw [← orderTotal d] at exactValue
    exact ⟨d,same,exactValue.1,exactValue.2⟩

theorem physical_evidence (s : Reconstruction) (phase : Bool) (signals : SignalFamily s)
    (unique : s.worldIds.Nodup) (checked : available s phase = true) (source : ∀ a ∈ s.archives, a.SourceSound) :
    PhysicalEvidence s phase (fun id => (values s signals phase id).evidence) :=
  (physical_fields s phase signals unique checked source).1

theorem physical_dates (s : Reconstruction) (signals : SignalFamily s) (unique : s.worldIds.Nodup)
    (withheld : available s true = true) :
    PhysicalDateMasses s (fun id => (values s signals false id).evidence)
      (fun id => (values s signals true id).evidence) := by
  intro a ha w hw
  obtain ⟨regions,selected⟩ := available_regions withheld a ha
  let fitted := signals a ha w hw
  have original : a.inputs.withheld = some regions := selected
  refine ⟨regions,original,fitted.toWorldReadings,?_,?_⟩
  · simp only [values_at s signals unique a ha w hw,integrateWorld,
      show a.inputs.domains false = some a.inputs.fitted from rfl, Option.getD_some,
      StratigraphicDateMeasure.WorldReadings.evidence,fitted]
  · simp only [values_at s signals unique a ha w hw,integrateWorld,selected,Option.getD_some,fitted]

def DateSound (s : Reconstruction) : Prop :=
  ∀ signals : SignalFamily s, ∀ published, followupProbabilities s = some published →
    ∀ name p, (name,p) ∈ s.priors →
      let fit := priorEvidence s p (fun id => (values s signals false id).evidence)
      let update := priorEvidence s p (fun id => (values s signals true id).evidence)
      ∃ result : Option Band, (name,result) ∈ published ∧
        (∀ band, result = some band → 0 < fit ∧ Contains band (update/fit)) ∧
        (∀ hull, followupHull s = some (some hull) → 0 < fit ∧ Contains hull (update/fit))

/-- Prediction integrates the same signals under the same prior density, with
the held-out controls restricting just the numerator's observation support. -/
theorem date_sound (s : Reconstruction)
    (checks : (s.phaseIntegrals false).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (withheld : available s true = true) (published : PhysicalDatePredictions s) : DateSound s := by
  obtain ⟨rows,opened,verified⟩ := Option.map_eq_some_iff.mp checks
  have unique := distinct_world_ids s false opened verified
  intro signals predictions run name p registered
  exact published predictions run name p registered _ _ (physical_dates s signals unique withheld)

#print axioms phase_sound
#print axioms date_sound
end
end SciCert.UQ.StratigraphicJointMeasure
