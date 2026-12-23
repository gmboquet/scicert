import SciCert.UQ.StratigraphicCalendarPosterior

/-! Joint calendar-age and physical target probabilities. Every age restriction
clips the existing dated polygons, retaining the original prior normalization
and identical physical target and fitted reading functions. -/
namespace SciCert.UQ.StratigraphicCalendarTarget

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain realValue_continuous)
open AffineEventIntegral (clipBand clipBand_domain bandDomain)
open CalibratedPolygonPosterior (Integrated integrate integrate_records integrate_valid)
open CalibratedPosteriorMeasure
open CalibratedPosteriorBounds (Contains MassBound weightedBand weightedMass weighted_mass_enclosed)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorReports (weight followup_probability_encloses)
open StratigraphicCalendarPosterior (Flow Window ageForm)
open StratigraphicPosteriorMeasure (WorldRealization)

structure Replay where
  archive : ArchiveIntegrals
  world : WorldIntegrals
  clock : Form
  domains : List Region
  full : Integrated
  cut : Integrated

def Replay.id (r : Replay) : WorldId := (r.archive.name,r.world.name)

def originalClock (flow : Flow) (name event : String) : Option Form := do
  let archive ← flow.archives.find? (fun a => a.name == name)
  let clock ← archive.events.find? (fun e => e.location.name == event)
  if h : archive.binding.deposition.val < 2 then return ageForm ⟨archive.binding.deposition.val,h⟩ clock
  else none

theorem original_clock {flow : Flow} {name event : String} {clock : Form}
    (found : originalClock flow name event = some clock) :
    ∃ archive ∈ flow.archives, ∃ e ∈ archive.events, ∃ i : Fin 2,
      archive.name = name ∧ e.location.name = event ∧
      i.val = archive.binding.deposition.val ∧ clock = ageForm i e := by
  unfold originalClock at found
  obtain ⟨archive,known,found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨e,located,result⟩ := Option.bind_eq_some_iff.mp found
  split at result
  · rename_i hi
    have fromArchive := List.find?_some known
    have fromLocation := List.find?_some located
    exact ⟨archive,List.mem_of_find?_eq_some known,e,List.mem_of_find?_eq_some located,
      ⟨_,hi⟩,beq_iff_eq.mp fromArchive,beq_iff_eq.mp fromLocation,
      rfl,(Option.some.inj result).symm⟩
  · simp at result

def Replay.restrict (r : Replay) (q : Window) : List Region :=
  r.domains.map (fun d => clipBand d r.clock q.interval)

def select (a : ArchiveIntegrals) (w : WorldIntegrals) (domains : List Region) (clock : Form) (q : Window) :
    Option Integrated :=
  integrate (domains.map (fun d => clipBand d clock q.interval)) (a.inputs.prior.integral [])
    w.target a.inputs.event w.registered none

private def worldReplay (a : ArchiveIntegrals) (clock : Form) (domains : List Region) (q : Window) (phase : Bool)
    (w : WorldIntegrals) : Option Replay := do
  let full ← w.phase phase
  let cut ← select a w domains clock q
  return ⟨a,w,clock,domains,full,cut⟩

private def archiveReplay (flow : Flow) (q : Window) (phase : Bool) (a : ArchiveIntegrals) : Option (List Replay) := do
  let clock ← originalClock flow a.name q.event
  let domains ← a.inputs.domains phase
  a.worlds.mapM (worldReplay a clock domains q phase)

def replays (study : Reconstruction) (flow : Flow) (q : Window) (phase : Bool) : Option (List Replay) := do
  let rows ← study.archives.mapM (archiveReplay flow q phase)
  return rows.flatten

structure Replay.Original (r : Replay) (study : Reconstruction) (flow : Flow) (q : Window) (phase : Bool) : Prop where
  archive : r.archive ∈ study.archives
  world : r.world ∈ r.archive.worlds
  clock : originalClock flow r.archive.name q.event = some r.clock
  domains : r.archive.inputs.domains phase = some r.domains
  full : r.world.phase phase = some r.full
  cut : select r.archive r.world r.domains r.clock q = some r.cut

theorem replays_original {study flow q phase rows} (opened : replays study flow q phase = some rows)
    {r : Replay} (used : r ∈ rows) : r.Original study flow q phase := by
  unfold replays at opened
  obtain ⟨groups,computed,joined⟩ := Option.bind_eq_some_iff.mp opened
  have same : groups.flatten = rows := Option.some.inj joined
  rw [← same] at used
  obtain ⟨rs,selected,member⟩ := List.mem_flatten.mp used
  obtain ⟨a,seen,running⟩ := mapM_output _ study.archives computed selected
  unfold archiveReplay at running
  obtain ⟨clock,known,dated⟩ := Option.bind_eq_some_iff.mp running
  obtain ⟨domains,chosen,worlds⟩ := Option.bind_eq_some_iff.mp dated
  obtain ⟨world,registered,replayed⟩ := mapM_output _ a.worlds worlds member
  unfold worldReplay at replayed
  obtain ⟨full,original,restricted⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨cut,done,shape⟩ := Option.bind_eq_some_iff.mp restricted
  have eq : (⟨a,world,clock,domains,full,cut⟩ : Replay) = r := Option.some.inj shape
  subst r
  exact ⟨seen,registered,known,chosen,original,done⟩

def checks (study : Reconstruction) (rows : List Replay) : Bool :=
  decide (rows.map Replay.id = study.worldIds) &&
  ((study.priors.all fun (_,p) => rows.all fun r =>
    match p.lookup r.id with
    | none => false
    | some w => decide (0 ≤ w)) &&
  rows.all fun r => r.cut.geometry && decide (0 ≤ r.full.masses.evidence.1 ∧
    0 ≤ r.cut.masses.evidence.1 ∧ 0 ≤ r.cut.masses.event.1 ∧ 0 ≤ r.cut.masses.complement.1))

structure Report where
  evidence : Band
  joint : Option Band
  conditional : Option Band
  deriving DecidableEq

def scenario (rows : List Replay) (p : Prior) : Report :=
  let limited (get : Integrated → Band) := weightedBand rows (fun r => weight p r.id) (fun r => get r.cut)
  let full := weightedBand rows (fun r => weight p r.id) (fun r => r.full.masses.evidence)
  let evidence := limited (·.masses.evidence)
  let event := limited (·.masses.event)
  let other := limited (·.masses.complement)
  ⟨evidence,StratigraphicPosteriorMixture.followupProbability full event,
    if 0 < evidence.1 then some (CalibratedPosteriorMixture.probability event other) else none⟩

def reports (study : Reconstruction) (rows : List Replay) : List (String × Report) :=
  study.priors.map fun (name,p) => (name,scenario rows p)

def hull (get : Report → Option Band) (reports : List (String × Report)) : Option Band :=
  (reports.mapM (fun r => get r.2)).bind CalibratedPosteriorStudy.hull?

def readReplays (study : Reconstruction) (flow : Option Flow) (request : SciCert.Wire.Value)
    (phase : Bool) : Option (List Replay) := do
  let f ← flow
  let q ← StratigraphicCalendarPosterior.readWindow request
  guard q.includeTarget
  replays study f q phase

def replayChecks (study : Option Reconstruction) (flow : Option Flow) (request : SciCert.Wire.Value)
    (phase : Bool) : Option Bool := do
  let s ← study
  (readReplays s flow request phase).map (checks s)

def replayReports (study : Option Reconstruction) (flow : Option Flow) (request : SciCert.Wire.Value)
    (phase : Bool) : Option (List (String × Report)) := do
  let s ← study
  (readReplays s flow request phase).map (reports s)

noncomputable section

private abbrev Point := Fin 2 → ℝ
private abbrev Lebesgue := (volume : Measure Point)

def ageSet (r : Replay) (q : Window) : Set Point :=
  datedSupport r.domains ∩ {x | ProxyCalibration.inside q.interval (r.clock.realValue x)}

theorem restricted_support (r : Replay) (q : Window) :
    datedSupport (r.restrict q) = ageSet r q := by
  ext x
  rw [mem_datedSupport]
  change (∃ d ∈ r.restrict q, x ∈ domain d.rows) ↔ _
  constructor
  · rintro ⟨d,member,inside⟩
    obtain ⟨src,used,rfl⟩ := List.mem_map.mp member
    rw [clipBand_domain] at inside
    exact ⟨(mem_datedSupport r.domains x).mpr ⟨src,used,inside.1⟩,inside.2⟩
  · rintro ⟨dated,band⟩
    obtain ⟨src,used,inside⟩ := (mem_datedSupport r.domains x).mp dated
    exact ⟨clipBand src r.clock q.interval,List.mem_map.mpr ⟨src,used,rfl⟩,
      by rw [clipBand_domain]; exact ⟨inside,band⟩⟩

def fullMass (r : Replay) (m : WorldRealization r.archive r.world r.domains) : ℝ :=
  ∫ x in datedSupport r.domains, registeredLikelihood r.world.registered m.reading x ∂uniformPrior r.archive.inputs.prior

def windowMass (r : Replay) (q : Window) (m : WorldRealization r.archive r.world r.domains) : ℝ :=
  ∫ x in ageSet r q, registeredLikelihood r.world.registered m.reading x ∂uniformPrior r.archive.inputs.prior

def partMass (r : Replay) (q : Window) (m : WorldRealization r.archive r.world r.domains) (event : Bool) : ℝ :=
  let hit := targetEvent m.target r.archive.inputs.event
  let selected := if event then hit else hitᶜ
  ∫ x in ageSet r q ∩ selected, registeredLikelihood r.world.registered m.reading x
    ∂uniformPrior r.archive.inputs.prior

structure Bounds (r : Replay) (f e a b : ℝ) : Prop where
  full : MassBound r.full.masses.evidence f
  evidence : MassBound r.cut.masses.evidence e
  event : MassBound r.cut.masses.event a
  other : MassBound r.cut.masses.complement b
  partition : e = a+b
  subset : a ≤ f

theorem physical_bounds {r : Replay} {study flow q phase} (original : r.Original study flow q phase)
    (source : r.archive.SourceSound) (geometry : r.archive.geometry = true)
    (separation : r.archive.datesSeparated = true) (cutOK : r.cut.geometry = true)
    (signs : 0 ≤ r.full.masses.evidence.1 ∧ 0 ≤ r.cut.masses.evidence.1 ∧
      0 ≤ r.cut.masses.event.1 ∧ 0 ≤ r.cut.masses.complement.1)
    (m : WorldRealization r.archive r.world r.domains) :
    Bounds r (fullMass r m) (windowMass r q m) (partMass r q m true) (partMass r q m false) := by
  let prior := r.archive.inputs.prior
  let likelihood := registeredLikelihood r.world.registered m.reading
  let hit := targetEvent m.target r.archive.inputs.event
  let cut := r.restrict q
  have clipSub (d : Region) : domain (clipBand d r.clock q.interval).rows ⊆ domain d.rows := by
    rw [clipBand_domain]
    exact inter_subset_left
  have inside (d : Region) (used : d ∈ cut) : ∃ src ∈ r.domains, domain d.rows ⊆ domain src.rows := by
    obtain ⟨src,seen,rfl⟩ := List.mem_map.mp used
    exact ⟨src,seen,clipSub src⟩
  have rootSub := source.contained phase r.domains original.domains
  have accepted := source.replayed r.world original.world phase r.domains r.full original.domains original.full
  obtain ⟨priorOK,fullOK,dateOrder⟩ := r.archive.phase_geometry source geometry separation
    r.world original.world phase r.domains r.full original.domains original.full
  have domainOK (d : Region) (hd : d ∈ r.domains) : d.verified = true :=
    List.all_eq_true.mp fullOK d (integrate_records accepted hd)
  have ordered := datedSeparation_sound r.domains r.archive.inputs.dateCoordinate domainOK dateOrder
  have cutOrdered : cut.Pairwise (fun a b => AEDisjoint Lebesgue (domain a.rows) (domain b.rows)) := by
    apply List.pairwise_map.mpr
    apply ordered.imp
    intro a b hab
    exact measure_mono_null (inter_subset_inter (clipSub a) (clipSub b)) hab
  have inherited := CalibratedPosteriorMeasure.integrate_uniform_enclosed prior priorOK cut r.world.target
    r.archive.inputs.event r.world.registered none original.cut cutOK
    (fun d used => by obtain ⟨src,hm,hs⟩ := inside d used; exact hs.trans (rootSub src hm))
    cutOrdered m.reading m.target m.measurable
    (fun d used => by obtain ⟨src,hm,hs⟩ := inside d used
                      exact ae_restrict_of_ae_restrict_of_subset hs (m.adopted src hm))
    (fun d used s hs flag => by
      obtain ⟨src,hm,included⟩ := inside d used
      exact (m.measured src hm s hs flag).mono_measure (Measure.restrict_mono included le_rfl))
    (fun d used x hx => by obtain ⟨src,hm,hs⟩ := inside d used
                           exact m.within src hm x (hs hx))
  have enclosed := r.archive.phase_measure source geometry separation r.world original.world phase
    r.domains r.full original.domains original.full m.reading m.target m.measurable m.adopted m.measured m.within
  have localInt (d : Region) (hd : d ∈ r.domains) : IntegrableOn likelihood (domain d.rows) :=
    registeredLikelihood_integrable d (domainOK d hd) _ m.reading (m.measured d hd)
  have finite := uniformPrior_integrableOn prior priorOK (integrate_valid accepted).1
    (datedSupport_subset r.domains rootSub) (regionalIntegral_support r.domains likelihood ordered localInt).1
  have hitIn : ageSet r q ∩ hit ⊆ datedSupport r.domains := inter_subset_left.trans inter_subset_left
  have cutIn : ageSet r q ⊆ datedSupport r.domains := inter_subset_left
  have equations : EvidenceEnclosed r.cut.masses (windowMass r q m) (partMass r q m true) (partMass r q m false) := by
    have selected := restricted_support r q
    change EvidenceEnclosed r.cut.masses
      (∫ x in datedSupport cut, likelihood x ∂uniformPrior prior)
      (∫ x in datedSupport cut, hit.indicator likelihood x ∂uniformPrior prior)
      (∫ x in datedSupport cut, hitᶜ.indicator likelihood x ∂uniformPrior prior) at inherited
    have indicator_on (u : Set Point) (measured : MeasurableSet u) :
        (∫ x in datedSupport cut, u.indicator likelihood x ∂uniformPrior prior) =
          ∫ x in datedSupport cut ∩ u, likelihood x ∂uniformPrior prior := by
      rw [integral_indicator measured, Measure.restrict_restrict measured, inter_comm u]
    rw [indicator_on hit m.measurable, indicator_on hitᶜ m.measurable.compl, selected] at inherited
    exact inherited
  have partition : windowMass r q m = partMass r q m true + partMass r q m false := by
    change (∫ x in ageSet r q, likelihood x ∂uniformPrior prior) =
      (∫ x in ageSet r q ∩ hit, likelihood x ∂uniformPrior prior) +
      (∫ x in ageSet r q ∩ hitᶜ, likelihood x ∂uniformPrior prior)
    exact (integral_inter_add_diff m.measurable (finite.mono_set cutIn)).symm
  have subset : partMass r q m true ≤ fullMass r m :=
    setIntegral_mono_set finite (Filter.Eventually.of_forall (registeredLikelihood_nonnegative _ _))
      (Filter.Eventually.of_forall fun _ h => hitIn h)
  exact ⟨⟨signs.1,enclosed.1.1,enclosed.1.2⟩,⟨signs.2.1,equations.1.1,equations.1.2⟩,
    ⟨signs.2.2.1,equations.2.1.1,equations.2.1.2⟩,⟨signs.2.2.2,equations.2.2.1,equations.2.2.2⟩,
    partition,subset⟩

def mix (rows : List Replay) (p : Prior) (mass : Replay → ℝ) :=
  weightedMass rows (fun r => weight p r.id) mass

private theorem mix_partition (rows : List Replay) (p : Prior) (e a b : Replay → ℝ)
    (each : ∀ r ∈ rows, e r = a r + b r) :
    mix rows p e = mix rows p a + mix rows p b := by
  induction rows with
  | nil => simp [mix,weightedMass]
  | cons r rest ih =>
    have tail := ih (fun d hd => each d (List.mem_cons_of_mem r hd))
    simp only [mix,weightedMass,List.map_cons,List.sum_cons] at tail ⊢
    rw [each r (by simp),mul_add,tail]
    ring

private theorem mix_mono (rows : List Replay) (p : Prior) (a f : Replay → ℝ)
    (weights : ∀ r ∈ rows, 0 ≤ weight p r.id) (included : ∀ r ∈ rows, a r ≤ f r) :
    mix rows p a ≤ mix rows p f := by
  induction rows with
  | nil => simp [mix,weightedMass]
  | cons r rest ih =>
    have w : (0 : ℝ) ≤ (weight p r.id : ℝ) := by exact_mod_cast weights r (by simp)
    have tail := ih (fun d hd => weights d (List.mem_cons_of_mem r hd))
      (fun d hd => included d (List.mem_cons_of_mem r hd))
    simpa only [mix,weightedMass,List.map_cons,List.sum_cons] using
      add_le_add (mul_le_mul_of_nonneg_left (included r (by simp)) w) tail

def RatioSound (published : Option Band) (part full : ℝ) : Prop :=
  ∀ band, published = some band → 0 < full ∧ Contains band (part/full)

private theorem joint_ratio {full part : Band} {f a : ℝ}
    (fit : MassBound full f) (event : MassBound part a) (subset : a ≤ f) :
    RatioSound (StratigraphicPosteriorMixture.followupProbability full part) a f := by
  intro b published
  have pos : 0 < full.1 := by
    by_contra no
    simp [StratigraphicPosteriorMixture.followupProbability,no] at published
  exact ⟨fit.positive_of_lower pos,followup_probability_encloses published fit event subset⟩

private theorem conditional_ratio {window part other : Band} {e a b : ℝ}
    (evidence : MassBound window e) (event : MassBound part a) (complement : MassBound other b)
    (partition : e = a+b) :
    RatioSound (if 0 < window.1 then some (CalibratedPosteriorMixture.probability part other) else none) a e := by
  intro chosen found
  by_cases h : 0 < window.1
  · have equal : CalibratedPosteriorMixture.probability part other = chosen := by simpa [h] using found
    have positive := evidence.positive_of_lower h
    subst chosen
    exact ⟨positive,by rw [partition] at positive ⊢
                       exact CalibratedPosteriorBounds.probability_encloses event complement positive⟩
  · simp [h] at found

theorem scenario_sound (rows : List Replay) (p : Prior) (f e a b : Replay → ℝ)
    (weights : ∀ r ∈ rows, 0 ≤ weight p r.id) (bounded : ∀ r ∈ rows, Bounds r (f r) (e r) (a r) (b r)) :
    let v := scenario rows p
    MassBound v.evidence (mix rows p e) ∧
    RatioSound v.joint (mix rows p a) (mix rows p f) ∧ RatioSound v.conditional (mix rows p a) (mix rows p e) := by
  have full := weighted_mass_enclosed rows (fun r => weight p r.id) (fun r => r.full.masses.evidence)
    f weights (fun r used => (bounded r used).full)
  have evidence := weighted_mass_enclosed rows (fun r => weight p r.id) (fun r => r.cut.masses.evidence)
    e weights (fun r used => (bounded r used).evidence)
  have event := weighted_mass_enclosed rows (fun r => weight p r.id) (fun r => r.cut.masses.event)
    a weights (fun r used => (bounded r used).event)
  have other := weighted_mass_enclosed rows (fun r => weight p r.id) (fun r => r.cut.masses.complement)
    b weights (fun r used => (bounded r used).other)
  exact ⟨evidence, joint_ratio full event (mix_mono rows p a f weights (fun r used => (bounded r used).subset)),
    conditional_ratio evidence event other (mix_partition rows p e a b (fun r used => (bounded r used).partition))⟩

private theorem hull_sound (get : Report → Option Band) {views : List (String × Report)}
    {name : String} {r : Report} {a e : ℝ} (registered : (name,r) ∈ views)
    (bound : RatioSound (get r) a e) : RatioSound (hull get views) a e := by
  intro outer published
  unfold hull at published
  obtain ⟨bands,all,selected⟩ := Option.bind_eq_some_iff.mp published
  obtain ⟨priorBand,used,same⟩ := CalibratedPosteriorStudy.map_some_member (fun a => get a.2) views all registered
  obtain ⟨positive,inside⟩ := bound priorBand same
  exact ⟨positive,CalibratedPosteriorStudy.hull_contains selected used _ inside⟩

def Actual (rows : List Replay) (q : Window) (f e a b : Replay → ℝ) : Prop :=
  ∀ r ∈ rows, ∃ m : WorldRealization r.archive r.world r.domains,
    f r = fullMass r m ∧ e r = windowMass r q m ∧ a r = partMass r q m true ∧ b r = partMass r q m false

def Sound (study : Reconstruction) (flow : Flow) (q : Window) (phase : Bool) (rows : List Replay) : Prop :=
  rows.map Replay.id = study.worldIds ∧
  (∀ r ∈ rows, r.Original study flow q phase ∧
    ∃ arc ∈ flow.archives, ∃ e ∈ arc.events, ∃ i : Fin 2,
      arc.name = r.archive.name ∧ e.location.name = q.event ∧
      i.val = arc.binding.deposition.val ∧ r.clock = ageForm i e) ∧
  ∀ f e a b : Replay → ℝ, Actual rows q f e a b → ∀ name p, (name,p) ∈ study.priors →
    let v := scenario rows p
    (name,v) ∈ reports study rows ∧ MassBound v.evidence (mix rows p e) ∧
    RatioSound v.joint (mix rows p a) (mix rows p f) ∧ RatioSound v.conditional (mix rows p a) (mix rows p e) ∧
    RatioSound (hull Report.joint (reports study rows)) (mix rows p a) (mix rows p f) ∧
    RatioSound (hull Report.conditional (reports study rows)) (mix rows p a) (mix rows p e)

theorem sound {study flow q phase rows} (opened : replays study flow q phase = some rows)
    (checked : checks study rows = true)
    (source : ∀ a ∈ study.archives, a.SourceSound)
    (geometry : study.geometry = true) (separation : study.datesSeparated = true) :
    Sound study flow q phase rows := by
  have all := Bool.and_eq_true_iff.mp checked
  have details := Bool.and_eq_true_iff.mp all.2
  refine ⟨of_decide_eq_true all.1,fun r member => ?_,?_⟩
  · have rOrig := replays_original opened member
    exact ⟨rOrig,original_clock rOrig.clock⟩
  · intro f e a b actual name p registered
    have weights (r : Replay) (used : r ∈ rows) : 0 ≤ weight p r.id := by
      have h := List.all_eq_true.mp (List.all_eq_true.mp details.1 (name,p) registered) r used
      cases found : p.lookup r.id with
      | none => simp [found] at h
      | some w => simpa [weight,found] using h
    have bounded (r : Replay) (used : r ∈ rows) : Bounds r (f r) (e r) (a r) (b r) := by
      obtain ⟨m,fit,win,event,other⟩ := actual r used
      have original := replays_original opened used
      have valid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp details.2 r used)
      rw [fit,win,event,other]
      exact physical_bounds original (source r.archive original.archive)
        (List.all_eq_true.mp geometry r.archive original.archive)
        (List.all_eq_true.mp separation r.archive original.archive) valid.1 (of_decide_eq_true valid.2) m
    have found : (name,scenario rows p) ∈ reports study rows :=
      List.mem_map.mpr ⟨(name,p),registered,rfl⟩
    obtain ⟨mass,event,conditional⟩ := scenario_sound rows p f e a b weights bounded
    exact ⟨found,mass,event,conditional,hull_sound Report.joint found event,
      hull_sound Report.conditional found conditional⟩

#print axioms original_clock
#print axioms restricted_support
#print axioms physical_bounds
#print axioms scenario_sound
#print axioms sound
end
end SciCert.UQ.StratigraphicCalendarTarget
