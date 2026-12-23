import SciCert.UQ.LikelihoodMixtureMeasure
import SciCert.UQ.StratigraphicJointMeasure

/-! The normalized law on original world identities and shared physical
coordinates. Fitted and updated phases differ only in their dated supports. -/
namespace SciCert.UQ.StratigraphicPosteriorLaw

open MeasureTheory Set
open scoped BigOperators ENNReal
open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated integrate_valid integrate_records)
open CalibratedPosteriorMeasure
open CalibratedPosteriorBounds (Contains Direction MassBound weightedMass)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (ScenarioReport scenarios followupProbabilities)
open StratigraphicPosteriorReports (Rows Reports enclosure followupHull lookup_member_of_nodup mass weight weightsOK weightsOK_lookup)
open StratigraphicDateMeasure (priorEvidence phase_mass_eq)
open StratigraphicMomentMeasure (observables reportedMean)
open StratigraphicOrderMeasure (relationName)
open StratigraphicJointMeasure
open LikelihoodMixtureMeasure (Component joint posterior)

abbrev Point := Fin 2 → ℝ

abbrev State (rows : Rows) := Fin rows.length × Point

private structure OriginalRow (s : Reconstruction) (phase : Bool) (row : WorldId × Integrated) where
  archive : ArchiveIntegrals
  archiveMember : archive ∈ s.archives
  world : WorldIntegrals
  worldMember : world ∈ archive.worlds
  identity : row.1 = (archive.name,world.name)
  replayed : world.phase phase = some row.2

noncomputable section

variable {s : Reconstruction} {phase : Bool} {rows : Rows}

private def original (opened : s.phaseIntegrals phase = some rows) (i : Fin rows.length) :
    OriginalRow s phase (rows.get i) :=
  Classical.choice (by
    obtain ⟨a,ha,w,hw,id,run⟩ := s.phaseIntegrals_source phase opened (List.get_mem rows i)
    exact ⟨⟨a,ha,w,hw,id,run⟩⟩)

private def fitted (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (i : Fin rows.length) :=
  let row := original opened i
  signals row.archive row.archiveMember row.world row.worldMember

private def components (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (p : Prior)
    (i : Fin rows.length) : Component Point :=
  let row := original opened i
  ⟨(uniformPrior row.archive.inputs.prior).restrict (datedSupport ((row.archive.inputs.domains phase).getD [])),
    registeredLikelihood row.world.registered (fitted opened signals i).reading, weight p (rows.get i).1⟩

def unnormalized (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) : Measure (State rows) := joint (components opened signals p)

def law (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) : Measure (State rows) := posterior (components opened signals p)

private def sectionEvent (sections : Fin rows.length → Set Point) : Set (State rows) :=
  {z | z.2 ∈ sections z.1}

private def targetSections (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (i : Fin rows.length) : Set Point :=
  targetEvent ((fitted opened signals i).observable none) (original opened i).archive.inputs.event

def target (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) : Set (State rows) :=
  sectionEvent (targetSections opened signals)

def order (opened : s.phaseIntegrals phase = some rows) (d : Direction) : Set (State rows) :=
  sectionEvent (fun i => orderEvent (original opened i).archive d)

private def labelSections (rows : Rows) (select : WorldId → Bool) (i : Fin rows.length) : Set Point :=
  if select (rows.get i).1 then univ else ∅

def worldEvent (rows : Rows) (id : WorldId) : Set (State rows) :=
  sectionEvent (labelSections rows (fun key => decide (key = id)))

def archiveEvent (rows : Rows) (name : String) : Set (State rows) :=
  sectionEvent (labelSections rows (fun key => key.1 == name))

def observable (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (key : Option String)
    (z : State rows) : ℝ := (fitted opened signals z.1).observable key z.2

private theorem sum_map_index {α : Type*} (xs : List α) (f : α → ℝ) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) :=
  ((congrArg List.sum (List.ofFn_getElem_eq_map xs f)).symm).trans (Fin.sum_ofFn _)

private theorem row_values (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (unique : s.worldIds.Nodup) (i : Fin rows.length) :
    values s signals phase (rows.get i).1 =
      integrateWorld (original opened i).archive (fitted opened signals i) phase := by
  let row := original opened i
  change values s signals phase (rows.get i).1 =
    integrateWorld row.archive (signals row.archive row.archiveMember row.world row.worldMember) phase
  rw [row.identity,values_at s signals unique row.archive row.archiveMember row.world row.worldMember]

private theorem row_weight (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (checked : weightsOK s rows = true) {name p} (registered : (name,p) ∈ s.priors) (i : Fin rows.length) :
    0 ≤ (components opened signals p i).weight := by
  change 0 ≤ (weight p (rows.get i).1 : ℝ)
  exact_mod_cast (weightsOK_lookup checked registered (List.get_mem rows i)).2

private theorem row_nonnegative (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (i : Fin rows.length) (x : Point) : 0 ≤ (components opened signals p i).likelihood x :=
  registeredLikelihood_nonnegative _ _ x

private theorem row_integrability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true) (support : available s phase = true)
    (checks : StratigraphicMomentMeasure.worldChecks s phase = true) (i : Fin rows.length) :
    Integrable (components opened signals p i).likelihood (components opened signals p i).prior ∧
    ∀ key ∈ observables s,
      Integrable (fun x => (components opened signals p i).likelihood x * observable opened signals key (i,x))
        (components opened signals p i).prior := by
  let row := original opened i
  let a := row.archive
  let w := row.world
  let signal := fitted opened signals i
  have originalSource := source a row.archiveMember
  obtain ⟨regions,selected⟩ := available_regions support a row.archiveMember
  obtain ⟨data,read,obs,_⟩ := signal.phases a originalSource (by simp [observables]) phase regions selected
  have accepted := originalSource.replayed w row.worldMember phase regions (rows.get i).2 selected row.replayed
  obtain ⟨prior,trace,ordered⟩ := a.phase_geometry originalSource (List.all_eq_true.mp geometry a row.archiveMember)
    (List.all_eq_true.mp separation a row.archiveMember) w row.worldMember phase regions (rows.get i).2
    selected row.replayed
  have verified (d : Region) (hd : d ∈ regions) : d.verified = true :=
    List.all_eq_true.mp trace d (integrate_records accepted hd)
  have disjoint := datedSeparation_sound regions a.inputs.dateCoordinate verified ordered
  have included := datedSupport_subset regions (originalSource.contained phase regions selected)
  let f := registeredLikelihood w.registered signal.reading
  have regionLikelihood (d : Region) (hd : d ∈ regions) : IntegrableOn f (domain d.rows) :=
    registeredLikelihood_integrable d (verified d hd) w.registered signal.reading
      (by simpa only [read] using data.measured d hd)
  have lift (g : Point → ℝ) (integrable : ∀ d ∈ regions, IntegrableOn g (domain d.rows)) :
      IntegrableOn g (datedSupport regions) (uniformPrior a.inputs.prior) := by
    apply uniformPrior_integrableOn a.inputs.prior prior (integrate_valid accepted).1 included
    exact (regionalIntegral_support regions g disjoint integrable).1
  have base : (components opened signals p i).prior =
      (uniformPrior a.inputs.prior).restrict (datedSupport regions) := by
    change (uniformPrior a.inputs.prior).restrict (datedSupport ((a.inputs.domains phase).getD [])) = _
    rw [selected,Option.getD_some]
  rw [base]
  refine ⟨lift f regionLikelihood,?_⟩
  intro key hk
  have registered := StratigraphicMomentMeasure.checked_registered checks row.archiveMember row.worldMember
    selected row.replayed hk
  change IntegrableOn (fun x => f x * signal.observable key x) (datedSupport regions) (uniformPrior a.inputs.prior)
  suffices IntegrableOn (fun x => signal.observable key x * f x) (datedSupport regions)
      (uniformPrior a.inputs.prior) by simpa only [mul_comm] using this
  apply lift
  intro d hd
  exact CalibratedMomentMeasure.represents_integrable_ae d (verified d hd) w.registered w.target key registered
    (signal.observable key) f (signal.outputMeasurable key hk)
    (by simpa only [obs] using data.represented key hk d hd) (regionLikelihood d hd)

private theorem normalizer (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (p : Prior)
    (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior) :
    (unnormalized opened signals p).real univ = (posteriorValues s phase signals rows p).normalizer := by
  unfold unnormalized
  rw [LikelihoodMixtureMeasure.joint_mass _ hw (row_nonnegative opened signals p) hf]
  change _ = mass rows p (fun id => (values s signals phase id).evidence)
  rw [mass,weightedMass,sum_map_index]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_values opened signals unique i]
  rfl

private theorem mean (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (p : Prior)
    (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (key : Option String) (hk : key ∈ observables s)
    (hg : ∀ i, Integrable (fun x => (components opened signals p i).likelihood x * observable opened signals key (i,x))
      (components opened signals p i).prior) :
    (∫ z, observable opened signals key z ∂law opened signals p) = (posteriorValues s phase signals rows p).mean key := by
  have measured : Measurable (observable opened signals key) :=
    measurable_from_prod_countable_right (fun i => (fitted opened signals i).outputMeasurable key hk)
  unfold law
  rw [LikelihoodMixtureMeasure.posterior_integral, LikelihoodMixtureMeasure.joint_integral _ _ measured hw
    (row_nonnegative opened signals p) hf hg]
  change _ / (unnormalized opened signals p).real univ = _
  rw [normalizer opened signals p unique hw hf]
  change _ / _ = mass rows p (fun id => (values s signals phase id).moment key) / _
  congr 1
  rw [mass,weightedMass,sum_map_index]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_values opened signals unique i]
  simp only [components,observable,integrateWorld,mul_comm]

private theorem section_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (sections : Fin rows.length → Set Point) (measured : ∀ i, MeasurableSet (sections i)) :
    (law opened signals p).real (sectionEvent sections) =
      (∑ i, (components opened signals p i).weight *
        ∫ x, (sections i).indicator (components opened signals p i).likelihood x ∂(components opened signals p i).prior) /
        (posteriorValues s phase signals rows p).normalizer := by
  let sel := sectionEvent sections
  let g : State rows → ℝ := sel.indicator 1
  have selMeasured : MeasurableSet sel := by
    apply measurableSet_setOf.mpr
    exact measurable_from_prod_countable_right (fun i => measurable_mem.mpr (measured i))
  have gMeasured : Measurable g := measurable_const.indicator selMeasured
  have restrict (i : Fin rows.length) :
      (fun x => (components opened signals p i).likelihood x * g (i,x)) =
      (sections i).indicator (components opened signals p i).likelihood := by
    funext x
    by_cases hx : x ∈ sections i <;> simp [g,sel,sectionEvent,hx]
  have product (i : Fin rows.length) :
      Integrable (fun x => (components opened signals p i).likelihood x * g (i,x))
        (components opened signals p i).prior := by
    rw [restrict i]
    exact (hf i).indicator (measured i)
  rw [← integral_indicator_one selMeasured]
  change (∫ z, g z ∂law opened signals p) = _
  unfold law
  rw [LikelihoodMixtureMeasure.posterior_integral, LikelihoodMixtureMeasure.joint_integral _ _ gMeasured hw
    (row_nonnegative opened signals p) hf product]
  change _ / (unnormalized opened signals p).real univ = _
  rw [normalizer opened signals p unique hw hf]
  simp_rw [← restrict]

private theorem target_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior) :
    (law opened signals p).real (target opened signals) = (posteriorValues s phase signals rows p).target := by
  have measured (i : Fin rows.length) : MeasurableSet (targetSections opened signals i) :=
    ((fitted opened signals i).targetRealization (original opened i).archive (by simp [observables])).measurable
  rw [target,section_probability opened signals p unique hw hf _ measured]
  change _ / _ = mass rows p (fun id => (values s signals phase id).event) / _
  congr 1
  rw [mass,weightedMass,sum_map_index]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_values opened signals unique i]
  rfl

private theorem order_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (d : Direction) :
    (law opened signals p).real (order opened d) = (posteriorValues s phase signals rows p).order d := by
  rw [order,section_probability opened signals p unique hw hf _
    (fun i => orderEvent_measurable (original opened i).archive d)]
  change _ / _ = mass rows p (fun id => (values s signals phase id).order d) / _
  congr 1
  rw [mass,weightedMass,sum_map_index]
  apply Finset.sum_congr rfl
  intro i _
  rw [row_values opened signals unique i]
  rfl

private theorem label_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (select : WorldId → Bool) :
    (law opened signals p).real (sectionEvent (labelSections rows select)) =
      (∑ i : Fin rows.length, if select (rows.get i).1 then
        (weight p (rows.get i).1 : ℝ) * (values s signals phase (rows.get i).1).evidence else 0) /
        (posteriorValues s phase signals rows p).normalizer := by
  have measured (i : Fin rows.length) : MeasurableSet (labelSections rows select i) := by
    cases h : select rows[i.val].1 <;> simp [labelSections,h]
  rw [section_probability opened signals p unique hw hf _ measured]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [row_values opened signals unique i]
  cases h : select rows[i.val].1 <;> simp [labelSections,h,components,integrateWorld]

private theorem world_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (id : WorldId) (member : id ∈ s.worldIds) :
    (law opened signals p).real (worldEvent rows id) = (posteriorValues s phase signals rows p).world id := by
  have roster := s.phaseIntegrals_ids phase opened
  have distinct : (rows.map Prod.fst).Nodup := roster.symm ▸ unique
  rw [← roster] at member
  obtain ⟨r,used,identity⟩ := List.mem_map.mp member
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp used
  have selected : (rows.get i).1 = id := by rw [hi,identity]
  have injective : Function.Injective (fun j : Fin rows.length => (rows.get j).1) := by
    intro j k same
    let j' : Fin (rows.map Prod.fst).length := ⟨j.val, by simpa using j.isLt⟩
    let k' : Fin (rows.map Prod.fst).length := ⟨k.val, by simpa using k.isLt⟩
    have keys : (rows.map Prod.fst).get j' = (rows.map Prod.fst).get k' := by
      simpa [j',k',List.get_eq_getElem] using same
    have sameIndex : j'.val = k'.val := congrArg Fin.val (distinct.get_inj_iff.mp keys)
    exact Fin.ext sameIndex
  rw [worldEvent,label_probability opened signals p unique hw hf]
  rw [Finset.sum_eq_single i]
  · rw [selected]
    simp [posteriorValues]
  · intro j _ different
    have no : (rows.get j).1 ≠ id := fun equal => different (injective (equal.trans selected.symm))
    simp only [decide_eq_true_eq, if_neg no]
  · simp

private theorem sum_filtered {α : Type*} (xs : List α) (take : α → Bool) (f : α → ℝ) :
    ((xs.filter take).map f).sum = (xs.map fun x => if take x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : take x <;> simp [h,ih]

private theorem archive_probability (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (name : String) :
    (law opened signals p).real (archiveEvent rows name) = (posteriorValues s phase signals rows p).archive name := by
  rw [archiveEvent,label_probability opened signals p unique hw hf]
  change _ / _ = mass (rows.filter (fun row => row.1.1 == name)) p (fun id => (values s signals phase id).evidence) / _
  rw [mass,weightedMass,sum_filtered,sum_map_index]
  rfl

/-- The same normalized law interprets every conditional field. The unnormalized
evidence is also enclosed when no conditional result could be certified. -/
structure ReportLaw (opened : s.phaseIntegrals phase = some rows) (signals : SignalFamily s) (p : Prior)
    (reports : Reports) (r : ScenarioReport) : Prop where
  evidence : MassBound r.normalizer ((unnormalized opened signals p).real univ)
  zero : r.normalizer.2 = 0 → unnormalized opened signals p = 0
  available : r.conditional.isSome = true ↔ 0 < r.normalizer.1
  conditional : ∀ c, r.conditional = some c →
    IsProbabilityMeasure (law opened signals p) ∧
    (∀ id band, (id,band) ∈ c.worlds → Contains band ((law opened signals p).real (worldEvent rows id))) ∧
    (∀ name band, (name,band) ∈ c.archives → Contains band ((law opened signals p).real (archiveEvent rows name))) ∧
    Contains c.target ((law opened signals p).real (target opened signals)) ∧
    (∀ key ∈ observables s, ∀ band, reportedMean key c = some band →
      Contains band (∫ z, observable opened signals key z ∂law opened signals p)) ∧
    (s.order = true → ∀ d band, c.orders[d.index]? = some band →
      Contains band ((law opened signals p).real (order opened d)))
  targetRange : ∀ hull : Band, enclosure none reports = some hull →
    IsProbabilityMeasure (law opened signals p) ∧ Contains hull ((law opened signals p).real (target opened signals))
  orderRanges : s.order = true → ∀ d hull, enclosure (some d) reports = some hull →
    IsProbabilityMeasure (law opened signals p) ∧ Contains hull ((law opened signals p).real (order opened d))
  relation : s.order = true → ∀ label, StratigraphicPosteriorReports.relation reports = some label →
    ∃ d, label = relationName d ∧ IsProbabilityMeasure (law opened signals p) ∧
      (law opened signals p).real (order opened d) = 1

def PhaseLawFor (s : Reconstruction) (phase : Bool) (signals : SignalFamily s) : Prop :=
  ∀ rows reports,
    ∀ opened : s.phaseIntegrals phase = some rows, scenarios s phase = some reports →
    ∀ name p, (name,p) ∈ s.priors → ∀ r, (name,r) ∈ reports → ReportLaw opened signals p reports r

def PhaseLaw (s : Reconstruction) (phase : Bool) : Prop :=
  ∀ signals : SignalFamily s, PhaseLawFor s phase signals

theorem phase_law (s : Reconstruction) (phase : Bool)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    (support : available s phase = true) (checks : StratigraphicMomentMeasure.worldChecks s phase = true)
    (weights : (s.phaseIntegrals phase).map (weightsOK s) = some true)
    (roster : (s.phaseIntegrals phase).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (sound : PhaseSound s phase) : PhaseLaw s phase := by
  intro signals rows reports opened reported name p registered r member
  have unique := distinct_world_ids s phase opened (by simpa [opened] using roster)
  have checked : weightsOK s rows = true := by simpa [opened] using weights
  have hw := row_weight opened signals checked registered
  have integrable i := row_integrability opened signals p source geometry separation support checks i
  have hf i := (integrable i).1
  have evidence := normalizer opened signals p unique hw hf
  have report := sound signals rows reports opened reported name p registered r member
  have probability (positive : 0 < (posteriorValues s phase signals rows p).normalizer) :
      IsProbabilityMeasure (law opened signals p) :=
    LikelihoodMixtureMeasure.posterior_probability _ (evidence.symm ▸ positive)
  have targetEqual := target_probability opened signals p unique hw hf
  have orderEqual d := order_probability opened signals p unique hw hf d
  refine ⟨by rw [evidence]; exact report.evidence,?_,report.available,?_,?_,?_,?_⟩
  · intro upperZero
    have realZero := evidence.trans (report.zero upperZero)
    have finite : unnormalized opened signals p univ ≠ ⊤ := by
      change LikelihoodMixtureMeasure.joint (components opened signals p) univ ≠ ⊤
      exact LikelihoodMixtureMeasure.joint_finite _ hw (row_nonnegative opened signals p) hf
    exact Measure.measure_univ_eq_zero.mp (((ENNReal.toReal_eq_zero_iff _).mp realZero).resolve_right finite)
  · intro c conditioned
    have physical := report.conditional c conditioned
    refine ⟨probability physical.positive,?_,?_,?_,?_,?_⟩
    · intro id band found
      have known : id ∈ s.worldIds := physical.worldNames ▸ List.mem_map.mpr ⟨(id,band),found,rfl⟩
      rw [world_probability opened signals p unique hw hf id known]
      exact physical.worlds id band found
    · intro label band found
      rw [archive_probability opened signals p unique hw hf label]
      exact physical.archives label band found
    · rw [targetEqual]
      exact physical.target
    · intro key hk band found
      rw [mean opened signals p unique hw hf key hk (fun i => (integrable i).2 key hk)]
      exact physical.means key hk band found
    · intro enabled d band found
      rw [orderEqual]
      exact physical.order enabled d band found
  · intro hull published
    obtain ⟨positive,bounded⟩ := report.targetRange hull published
    exact ⟨probability positive,targetEqual.symm ▸ bounded⟩
  · intro enabled d hull published
    obtain ⟨positive,bounded⟩ := report.orderRanges enabled d hull published
    exact ⟨probability positive,(orderEqual d).symm ▸ bounded⟩
  · intro enabled label published
    obtain ⟨d,identity,positive,certain⟩ := report.relation enabled label published
    exact ⟨d,identity,probability positive,(orderEqual d).trans certain⟩

private def heldoutSections (opened : s.phaseIntegrals false = some rows) (i : Fin rows.length) : Set Point :=
  datedSupport (((original opened i).archive.inputs.domains true).getD [])

def heldoutEvent (opened : s.phaseIntegrals false = some rows) : Set (State rows) :=
  sectionEvent (heldoutSections opened)

private theorem heldout_probability (opened : s.phaseIntegrals false = some rows) (signals : SignalFamily s)
    (p : Prior) (unique : s.worldIds.Nodup) (hw : ∀ i, 0 ≤ (components opened signals p i).weight)
    (hf : ∀ i, Integrable (components opened signals p i).likelihood (components opened signals p i).prior)
    (source : ∀ a ∈ s.archives, a.SourceSound) (withheld : available s true = true) :
    (law opened signals p).real (heldoutEvent opened) =
      priorEvidence s p (fun id => (values s signals true id).evidence) /
        priorEvidence s p (fun id => (values s signals false id).evidence) := by
  rw [heldoutEvent,section_probability opened signals p unique hw hf (heldoutSections opened)
    (fun i => datedSupport_measurable (((original opened i).archive.inputs.domains true).getD []))]
  change _ / mass rows p (fun id => (values s signals false id).evidence) = _
  rw [phase_mass_eq s false opened, ← phase_mass_eq s false opened p (fun id => (values s signals true id).evidence)]
  congr 1
  rw [mass,weightedMass,sum_map_index]
  apply Finset.sum_congr rfl
  intro i _
  let row := original opened i
  obtain ⟨regions, dated⟩ := available_regions withheld row.archive row.archiveMember
  have selected : row.archive.inputs.withheld = some regions := dated
  have included := (source row.archive row.archiveMember).followupContained regions selected
  have update : (values s signals true (rows.get i).1).evidence =
      (integrateWorld row.archive (fitted opened signals i) true).evidence := by
    rw [row.identity,values_at s signals unique row.archive row.archiveMember row.world row.worldMember true]
    rfl
  rw [update]
  -- Only the integration set changes. The likelihood and prior in the
  -- restricted integral are the ones used by the fitted posterior.
  have fit : row.archive.inputs.domains false = some row.archive.inputs.fitted := rfl
  change (weight p (rows.get i).1 : ℝ) *
      (∫ x, (datedSupport ((row.archive.inputs.domains true).getD [])).indicator
        (registeredLikelihood row.world.registered (fitted opened signals i).reading) x
        ∂((uniformPrior row.archive.inputs.prior).restrict (datedSupport ((row.archive.inputs.domains false).getD [])))) =
    (weight p (rows.get i).1 : ℝ) * (integrateWorld row.archive (fitted opened signals i) true).evidence
  simp only [Option.getD_some,integrateWorld,dated,fit]
  rw [integral_indicator (datedSupport_measurable regions),Measure.restrict_restrict_of_subset included]

def DateLawFor (s : Reconstruction) (signals : SignalFamily s) : Prop :=
  ∀ rows, ∀ opened : s.phaseIntegrals false = some rows,
    ∀ published, followupProbabilities s = some published → ∀ name p, (name,p) ∈ s.priors →
      ∃ result : Option Band, (name,result) ∈ published ∧
        (∀ band, result = some band → IsProbabilityMeasure (law opened signals p) ∧
          Contains band ((law opened signals p).real (heldoutEvent opened))) ∧
        (∀ hull, followupHull s = some (some hull) → IsProbabilityMeasure (law opened signals p) ∧
          Contains hull ((law opened signals p).real (heldoutEvent opened)))

def DateLaw (s : Reconstruction) : Prop :=
  ∀ signals : SignalFamily s, DateLawFor s signals

theorem date_law (s : Reconstruction)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true) (separation : s.datesSeparated = true)
    (fit : available s false = true) (withheld : available s true = true)
    (checks : StratigraphicMomentMeasure.worldChecks s false = true)
    (weights : (s.phaseIntegrals false).map (weightsOK s) = some true)
    (roster : (s.phaseIntegrals false).map (StratigraphicWorldWeights.phaseChecks s) = some true)
    (sound : DateSound s) : DateLaw s := by
  intro signals rows opened published reported name p registered
  have unique := distinct_world_ids s false opened (by simpa [opened] using roster)
  have checked : weightsOK s rows = true := by simpa [opened] using weights
  have hw := row_weight opened signals checked registered
  have hf i := (row_integrability opened signals p source geometry separation fit checks i).1
  have total := (normalizer opened signals p unique hw hf).trans
    (phase_mass_eq s false opened p (fun id => (values s signals false id).evidence))
  have probability (positive : 0 < priorEvidence s p (fun id => (values s signals false id).evidence)) :
      IsProbabilityMeasure (law opened signals p) :=
    LikelihoodMixtureMeasure.posterior_probability _ (total.symm ▸ positive)
  have massIdentity := heldout_probability opened signals p unique hw hf source withheld
  obtain ⟨result,entered,named,across⟩ := sound signals published reported name p registered
  refine ⟨result,entered,?_,?_⟩
  · intro band output
    obtain ⟨positive,bounded⟩ := named band output
    exact ⟨probability positive,massIdentity.symm ▸ bounded⟩
  · intro hull output
    obtain ⟨positive,bounded⟩ := across hull output
    exact ⟨probability positive,massIdentity.symm ▸ bounded⟩

private theorem same_key {α β : Type*} [BEq β] [LawfulBEq β] (xs : List α) (key : α → β)
    (unique : (xs.map key).Nodup) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (equal : key x = key y) : x = y := by
  let entries := xs.map fun z => (key z,z)
  have distinct : (entries.map Prod.fst).Nodup := by
    simpa only [entries,List.map_map,Function.comp_def] using unique
  have first := lookup_member_of_nodup distinct (show (key x,x) ∈ entries from List.mem_map.mpr ⟨x,hx,rfl⟩)
  have second := lookup_member_of_nodup distinct (show (key y,y) ∈ entries from List.mem_map.mpr ⟨y,hy,rfl⟩)
  rw [equal] at first
  exact Option.some.inj (first.symm.trans second)

private theorem same_original {fit update : WorldId × Integrated}
    (before : OriginalRow s false fit) (after : OriginalRow s true update) (same : update.1 = fit.1)
    (archives : (StratigraphicWorldWeights.archiveNames s).Nodup) (worlds : s.worldIds.Nodup) :
    before.archive = after.archive ∧ before.world = after.world := by
  have names := before.identity.symm.trans (same.symm.trans after.identity)
  have archive := same_key s.archives ArchiveIntegrals.name archives before.archiveMember after.archiveMember
    (congrArg Prod.fst names)
  have roster : (s.archives.flatMap fun a => a.worlds.map (fun w => (a.name,w.name))).Nodup := worlds
  have perArchive := (List.nodup_flatMap.mp roster).1 before.archive before.archiveMember
  have other : after.world ∈ before.archive.worlds := by
    rw [archive]
    exact after.worldMember
  refine ⟨archive,same_key before.archive.worlds (fun w => (before.archive.name,w.name)) perArchive
    before.worldMember other ?_⟩
  simpa only [archive] using names

private theorem same_reading (signals : SignalFamily s)
    {a b : ArchiveIntegrals} (ha : a ∈ s.archives) (hb : b ∈ s.archives)
    {w v : WorldIntegrals} (hw : w ∈ a.worlds) (hv : v ∈ b.worlds) (archive : a = b) (world : w = v) :
    (signals a ha w hw).reading = (signals b hb v hv).reading := by
  subst b
  subst v
  rfl

def phaseIndex {updates : Rows} (fit : s.phaseIntegrals false = some rows)
    (update : s.phaseIntegrals true = some updates) : Fin rows.length ≃ Fin updates.length :=
  finCongr (by
    simpa only [List.length_map] using
      congrArg List.length ((s.phaseIntegrals_ids false fit).trans (s.phaseIntegrals_ids true update).symm))

private theorem phaseIndex_key {updates : Rows} (fit : s.phaseIntegrals false = some rows)
    (update : s.phaseIntegrals true = some updates) (i : Fin rows.length) :
    (updates.get (phaseIndex fit update i)).1 = (rows.get i).1 := by
  have roster := (s.phaseIntegrals_ids true update).trans (s.phaseIntegrals_ids false fit).symm
  have index : i.val < (updates.map Prod.fst).length := by
    simpa only [List.length_map,phaseIndex,finCongr_apply_coe] using (phaseIndex fit update i).isLt
  simpa only [List.get_eq_getElem,List.getElem_map,phaseIndex,finCongr_apply_coe] using List.getElem_of_eq roster index

private theorem followup_component {updates : Rows} (fit : s.phaseIntegrals false = some rows)
    (update : s.phaseIntegrals true = some updates) (signals : SignalFamily s) (p : Prior)
    (source : ∀ a ∈ s.archives, a.SourceSound) (withheld : available s true = true)
    (archives : (StratigraphicWorldWeights.archiveNames s).Nodup) (worlds : s.worldIds.Nodup) (i : Fin rows.length) :
    components update signals p (phaseIndex fit update i) =
      LikelihoodMixtureMeasure.restrictComponents (components fit signals p) (heldoutEvent fit) i := by
  let before := original fit i
  let after := original update (phaseIndex fit update i)
  have ids := phaseIndex_key fit update i
  obtain ⟨archive,world⟩ := same_original before after ids archives worlds
  have reading : (fitted fit signals i).reading = (fitted update signals (phaseIndex fit update i)).reading :=
    same_reading signals before.archiveMember after.archiveMember before.worldMember after.worldMember archive world
  obtain ⟨regions,dated⟩ := available_regions withheld before.archive before.archiveMember
  have selected : before.archive.inputs.withheld = some regions := dated
  have inside := (source before.archive before.archiveMember).followupContained regions selected
  have domainFit : before.archive.inputs.domains false = some before.archive.inputs.fitted := rfl
  change Component.mk
      ((uniformPrior after.archive.inputs.prior).restrict (datedSupport ((after.archive.inputs.domains true).getD [])))
      (registeredLikelihood after.world.registered (fitted update signals (phaseIndex fit update i)).reading)
      (↑(weight p (updates.get (phaseIndex fit update i)).1)) =
    Component.mk
      (((uniformPrior before.archive.inputs.prior).restrict (datedSupport ((before.archive.inputs.domains false).getD []))).restrict
        (datedSupport ((before.archive.inputs.domains true).getD [])))
      (registeredLikelihood before.world.registered (fitted fit signals i).reading) (↑(weight p (rows.get i).1))
  rw [← reading,← archive,← world,ids,dated,domainFit]
  simp only [Option.getD_some,Measure.restrict_restrict_of_subset inside]

/-- Compare laws after identifying the same original world in both row lists.
A zero-mass restriction gives the zero measure through the same formula. -/
def PhaseUpdateLawFor (s : Reconstruction) (signals : SignalFamily s) : Prop :=
  ∀ fittedRows updatedRows,
    ∀ fit : s.phaseIntegrals false = some fittedRows, ∀ update : s.phaseIntegrals true = some updatedRows,
    ∀ p : Prior, 0 < (unnormalized fit signals p).real univ →
      let selected := (law fit signals p).restrict (heldoutEvent fit)
      let updated := (selected univ)⁻¹ • selected
      updated.map (LikelihoodMixtureMeasure.reindex (phaseIndex fit update)) = law update signals p

def PhaseUpdateLaw (s : Reconstruction) : Prop :=
  ∀ signals : SignalFamily s, PhaseUpdateLawFor s signals

theorem phase_update_law (s : Reconstruction) (source : ∀ a ∈ s.archives, a.SourceSound)
    (withheld : available s true = true)
    (roster : (s.phaseIntegrals false).map (StratigraphicWorldWeights.phaseChecks s) = some true) : PhaseUpdateLaw s := by
  intro signals fittedRows updatedRows fit update p positive
  have checked : StratigraphicWorldWeights.phaseChecks s fittedRows = true := by simpa [fit] using roster
  have worlds := distinct_world_ids s false fit checked
  unfold StratigraphicWorldWeights.phaseChecks at checked
  have unique : (fittedRows.map Prod.fst).Nodup ∧ (StratigraphicWorldWeights.archiveNames s).Nodup :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  have measured : MeasurableSet (heldoutEvent fit) := by
    change MeasurableSet {z : State fittedRows | z.2 ∈ heldoutSections fit z.1}
    apply measurableSet_setOf.mpr
    exact measurable_from_prod_countable_right
      (fun i => measurable_mem.mpr (datedSupport_measurable (((original fit i).archive.inputs.domains true).getD [])))
  obtain ⟨nonzero,finite⟩ := ENNReal.toReal_pos_iff.mp positive
  dsimp only
  unfold law
  rw [LikelihoodMixtureMeasure.posterior_restrict (components fit signals p) measured
    (ne_of_gt nonzero) (ne_of_lt finite)]
  exact LikelihoodMixtureMeasure.posterior_reindex _ _ (phaseIndex fit update)
    (measurable_of_countable _) (fun i => followup_component fit update signals p source withheld unique.2 worlds i)

#print axioms phase_law
#print axioms date_law
#print axioms phase_update_law
end
end SciCert.UQ.StratigraphicPosteriorLaw
