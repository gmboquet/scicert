import SciCert.UQ.StratigraphicPosteriorMixture
import SciCert.UQ.CalibratedPosteriorStudyBounds

/-! Enclosures across declared priors on joint (archive, physical world) identities. -/
namespace SciCert.UQ.StratigraphicPosteriorReports

open AffinePolygonMoments (Band)
open CalibratedPolygonPosterior (Integrated Masses)
open CalibratedPosteriorBounds (Direction Contains MassBound weightedMass)
open StratigraphicPosteriorOriginals (WorldId Prior Reconstruction ArchiveIntegrals mapM_projection)
open StratigraphicPosteriorMixture

abbrev Rows := List (WorldId × Integrated)
abbrev Reports := List (String × ScenarioReport)

def component (direction : Option Direction) (entry : String × ScenarioReport) : Option Band := do
  let c ← entry.2.conditional
  match direction with
  | none => return c.target
  | some d => c.orders[d.index]?

def enclosure (direction : Option Direction) (reports : Reports) : Option Band := do
  let bands ← reports.mapM (component direction)
  CalibratedPosteriorStudy.hull? bands

def relation (reports : Reports) : Option String :=
  if enclosure (some .before) reports = some (1,1) then some "first-before-second" else
  if enclosure (some .after) reports = some (1,1) then some "second-before-first" else
  if enclosure (some .tie) reports = some (1,1) then some "equal" else none

def followupHull (s : Reconstruction) : Option (Option Band) := do
  let rows ← datePredictions s
  return (rows.mapM DatePrediction.bounds).bind CalibratedPosteriorStudy.hull?

/-- Prediction of the withheld date uses the fitted evidence as denominator.
Zero mass on the restricted dates is allowed. -/
theorem followup_probability_encloses {fit update band : Band} {f u : ℝ}
    (output : StratigraphicPosteriorMixture.followupProbability fit update = some band)
    (hf : MassBound fit f) (hu : MassBound update u) (subset : u ≤ f) : Contains band (u/f) := by
  by_cases positive : 0 < fit.1
  · have eq : (update.1/fit.2, min 1 (update.2/fit.1)) = band := by
      simpa [StratigraphicPosteriorMixture.followupProbability,positive] using output
    rw [← eq]
    have lo : (0 : ℝ) < (fit.1 : ℝ) := by exact_mod_cast positive
    have fp := lo.trans_le hf.lower
    have upper := fp.trans_le hf.upper
    have lower : (0 : ℝ) ≤ (update.1 : ℝ) := by exact_mod_cast hu.nonnegative
    have uneg := lower.trans hu.lower
    have uhi := uneg.trans hu.upper
    change (((update.1 / fit.2 : ℚ) : ℝ) ≤ u / f ∧ u / f ≤ ((min 1 (update.2 / fit.1) : ℚ) : ℝ))
    simp only [Rat.cast_div, Rat.cast_min, Rat.cast_one]
    constructor
    · apply (div_le_div_iff₀ upper fp).mpr
      exact (mul_le_mul_of_nonneg_right hu.lower fp.le).trans (mul_le_mul_of_nonneg_left hf.upper uneg)
    · apply le_min ((div_le_iff₀ fp).mpr (by simpa using subset))
      apply (div_le_div_iff₀ fp lo).mpr
      exact (mul_le_mul_of_nonneg_right hu.upper lo.le).trans (mul_le_mul_of_nonneg_left hf.lower uhi)
  · simp [StratigraphicPosteriorMixture.followupProbability,positive] at output

def PredictsDates (s : Reconstruction) : Prop :=
  ∀ rows hull, datePredictions s = some rows → followupHull s = some (some hull) →
    ∀ r ∈ rows, ∀ f u : ℝ, MassBound r.fit f → MassBound r.updated u → u ≤ f → Contains hull (u/f)

theorem followup_hull_encloses (s : Reconstruction) : PredictsDates s := by
  intro rows hull registered published r hr f u fitted updated subset
  have bound : (rows.mapM DatePrediction.bounds).bind CalibratedPosteriorStudy.hull? = some hull := by
    simpa [followupHull,registered] using published
  obtain ⟨bands,allBands,range⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨band,inBands,localBound⟩ := CalibratedPosteriorStudy.map_some_member DatePrediction.bounds rows allBands hr
  exact CalibratedPosteriorStudy.hull_contains range inBands _ (followup_probability_encloses localBound fitted updated subset)

def weight (p : Prior) (id : WorldId) : ℚ := (p.lookup id).getD 0

def weightsOK (s : Reconstruction) (rows : Rows) : Bool :=
  s.priors.all fun (_,p) => rows.all fun r =>
    match p.lookup r.1 with
    | none => false
    | some v => decide (0 ≤ v)

theorem weightsOK_lookup {s : Reconstruction} {rows : Rows} (checked : weightsOK s rows = true)
    {name : String} {p : Prior} (registered : (name,p) ∈ s.priors) {r : WorldId × Integrated} (used : r ∈ rows) :
    p.lookup r.1 = some (weight p r.1) ∧ 0 ≤ weight p r.1 := by
  have good := List.all_eq_true.mp (List.all_eq_true.mp checked (name,p) registered) r used
  cases found : p.lookup r.1 with
  | none => simp [found] at good
  | some q =>
    have nonneg : 0 ≤ q := by simpa [found] using good
    simp [weight,found,nonneg]

def part (d : Option Direction) (m : Masses) : Band :=
  match d with | none => m.event | some k => k.part m

def other (d : Option Direction) (m : Masses) : Band :=
  match d with | none => m.complement | some k => k.other m

noncomputable def mass (rows : Rows) (p : Prior) (a : WorldId → ℝ) : ℝ :=
  weightedMass rows (fun r => weight p r.1) (fun r => a r.1)

theorem namedNormalizer_spec {s : Reconstruction} {rows : Rows} (checked : weightsOK s rows = true)
    {name : String} {p : Prior} (registered : (name,p) ∈ s.priors)
    {r : ScenarioReport} (reported : forPrior s rows p = some r) :
    r.normalizer = CalibratedPosteriorBounds.weightedBand rows (fun r => weight p r.1) (fun r => r.2.masses.evidence) ∧
      (r.conditional.isSome = true ↔ 0 < r.normalizer.1) := by
  unfold forPrior StratigraphicPosteriorMixture.scenario at reported
  obtain ⟨raw, accepted, output⟩ := Option.bind_eq_some_iff.mp reported
  have same : (⟨raw.normalizer,raw.conditional.map fun part =>
    ⟨part.worlds,part.groups,part.target,part.targetMean,part.orders,part.predictions⟩⟩ : ScenarioReport) = r :=
    Option.some.inj output
  rw [← same]
  simpa only [Option.isSome_map] using CalibratedPosteriorBounds.scenario_normalizer
    (s.archives.map ArchiveIntegrals.name) s.withheld s.order rows p (weight p)
    (fun _ h => (weightsOK_lookup checked registered h).1) accepted

theorem namedNormalizer_encloses {s : Reconstruction} {rows : Rows} (checked : weightsOK s rows = true)
    {name : String} {p : Prior} (registered : (name,p) ∈ s.priors)
    {r : ScenarioReport} (reported : forPrior s rows p = some r)
    (actual : WorldId → ℝ) (bounded : ∀ row ∈ rows, MassBound row.2.masses.evidence (actual row.1)) :
    MassBound r.normalizer (mass rows p actual) := by
  rw [(namedNormalizer_spec checked registered reported).1]
  exact CalibratedPosteriorBounds.weighted_mass_enclosed rows (fun row => weight p row.1)
    (fun row => row.2.masses.evidence) (fun row => actual row.1)
    (fun _ h => (weightsOK_lookup checked registered h).2) bounded

theorem namedNormalizer_positive {s : Reconstruction} {rows : Rows} (checked : weightsOK s rows = true)
    {name : String} {p : Prior} (registered : (name,p) ∈ s.priors)
    {r : ScenarioReport} {c : Conditional} (reported : forPrior s rows p = some r)
    (conditional : r.conditional = some c) : 0 < r.normalizer.1 :=
  (namedNormalizer_spec checked registered reported).2.mp (by simp [conditional])

theorem datePrediction_of_prior {s : Reconstruction} {fit update : Rows} {predictions : List DatePrediction}
    (fitted : s.phaseIntegrals false = some fit) (withheld : s.phaseIntegrals true = some update)
    (reported : datePredictions s = some predictions) {name : String} {p : Prior}
    (registered : (name,p) ∈ s.priors) :
    ∃ f u, forPrior s fit p = some f ∧ forPrior s update p = some u ∧
      (⟨name,f.normalizer,u.normalizer⟩ : DatePrediction) ∈ predictions := by
  have allPredictions : s.priors.mapM (datePrediction s fit update) = some predictions := by
    simpa [datePredictions, fitted, withheld] using reported
  obtain ⟨r, used, made⟩ := CalibratedPosteriorStudy.map_some_member
    (datePrediction s fit update) s.priors allPredictions registered
  unfold datePrediction at made
  obtain ⟨f, rf, rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨u, ru, result⟩ := Option.bind_eq_some_iff.mp rest
  have same : (⟨name,f.normalizer,u.normalizer⟩ : DatePrediction) = r := Option.some.inj result
  exact ⟨f,u,rf,ru,by simpa only [same] using used⟩

theorem namedScenario_of_prior (study : Reconstruction) (followup : Bool) (rows : Rows) (reports : Reports)
    (opened : study.phaseIntegrals followup = some rows) (reported : scenarios study followup = some reports)
    (name : String) (p : Prior) (registered : (name,p) ∈ study.priors) :
    ∃ r, (name,r) ∈ reports ∧
      StratigraphicPosteriorMixture.scenario (study.archives.map ArchiveIntegrals.name)
        study.withheld study.order rows p = some r := by
  have allReports : study.priors.mapM (named study rows) = some reports := by
    simpa [scenarios, opened] using reported
  obtain ⟨v, entered, bound⟩ := CalibratedPosteriorStudy.map_some_member
    (named study rows) study.priors allReports registered
  cases report : StratigraphicPosteriorMixture.scenario (study.archives.map ArchiveIntegrals.name)
      study.withheld study.order rows p with
  | none => simp [named, forPrior, report] at bound
  | some r =>
    have same : (name,r) = v := by simpa [named, forPrior, report] using bound
    exact ⟨r, by simpa only [same] using entered, rfl⟩

theorem scenarioNames (s : Reconstruction) (phase : Bool) {rows : Rows} {reports : Reports}
    (opened : s.phaseIntegrals phase = some rows) (run : scenarios s phase = some reports) :
    reports.map Prod.fst = s.priors.map Prod.fst := by
  have matched : s.priors.mapM (named s rows) = some reports := by
    simpa [scenarios,opened] using run
  refine mapM_projection _ s.priors matched Prod.fst Prod.fst ?_
  intro entry result selected
  unfold named at selected
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp selected
  cases Option.some.inj built
  rfl

/-- With distinct keys, each member is the result of looking up its key. -/
theorem lookup_member_of_nodup {α β : Type*} [BEq α] [LawfulBEq α] {rows : List (α × β)}
    (unique : (rows.map Prod.fst).Nodup) {key : α} {value : β} (used : (key,value) ∈ rows) :
    rows.lookup key = some value := by
  induction rows with
  | nil => simp at used
  | cons head rest ih =>
    obtain ⟨k,v⟩ := head
    have noDuplicates := List.nodup_cons.mp unique
    rcases List.mem_cons.mp used with h | inRest
    · cases h
      exact List.lookup_cons_self
    · have different : key ≠ k := by
        intro sameKey
        apply noDuplicates.1
        exact List.mem_map.mpr ⟨(key,value),inRest,sameKey⟩
      have comparison : (key == k) = false := beq_false_of_ne different
      simpa only [List.lookup_cons,comparison] using ih noDuplicates.2 inRest

/-- Every registered prior uses the same reconstructed rows. The two masses may vary
with the original archive and physical-world identities. -/
def Encloses (s : Reconstruction) (followup : Bool) : Prop :=
  ∀ rows reports, s.phaseIntegrals followup = some rows → scenarios s followup = some reports →
    ∀ (d : Option Direction) (hull : Band), (d.isSome = true → s.order = true) →
    enclosure d reports = some hull → ∀ (name : String) (p : Prior), (name,p) ∈ s.priors →
    ∀ a b : WorldId → ℝ, (∀ r ∈ rows, MassBound (part d r.2.masses) (a r.1)) →
    (∀ r ∈ rows, MassBound (other d r.2.masses) (b r.1)) →
    0 < mass rows p a + mass rows p b →
    Contains hull (mass rows p a / (mass rows p a + mass rows p b))

theorem phase_encloses (s : Reconstruction) (followup : Bool)
    (weights : (s.phaseIntegrals followup).map (weightsOK s) = some true) : Encloses s followup := by
  intro rows reports recovered run d hull enabled checked name p hp a b ha hb pos
  have okw : weightsOK s rows = true := by simpa [recovered] using weights
  have atRow (r) (hr : r ∈ rows) : p.lookup r.1 = some (weight p r.1) ∧ 0 ≤ weight p r.1 := by
    exact weightsOK_lookup okw hp hr
  have allReports : s.priors.mapM (named s rows) = some reports := by
    simpa [scenarios,recovered] using run
  obtain ⟨v,present,hv⟩ := CalibratedPosteriorStudy.map_some_member (named s rows) s.priors allReports hp
  obtain ⟨bands,components,range⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨band,inBands,field⟩ := CalibratedPosteriorStudy.map_some_member (component d) reports components present
  apply CalibratedPosteriorStudy.hull_contains range inBands
  cases h : StratigraphicPosteriorMixture.scenario (s.archives.map ArchiveIntegrals.name) s.withheld s.order rows p with
  | none => simp [named,forPrior,h] at hv
  | some r =>
    have eq : v = (name,r) := by simpa [named,forPrior,h] using hv.symm
    unfold StratigraphicPosteriorMixture.scenario at h
    obtain ⟨raw, accepted, built⟩ := Option.bind_eq_some_iff.mp h
    have wrapped : (⟨raw.normalizer, raw.conditional.map fun c =>
        ⟨c.worlds,c.groups,c.target,c.targetMean,c.orders,c.predictions⟩⟩ : ScenarioReport) = r :=
      Option.some.inj built
    subst r
    cases hc : raw.conditional with
    | none => simp [eq,component,hc] at field
    | some c =>
      cases d with
      | none =>
        have target : c.target = band := by simpa [component,eq,hc] using field
        rw [← target]
        exact CalibratedPosteriorBounds.scenario_target_encloses (s.archives.map ArchiveIntegrals.name) s.withheld s.order rows p (weight p)
          (fun r hr => (atRow r hr).1) accepted hc a b (fun r hr => (atRow r hr).2) ha hb pos
      | some direction =>
        have order := enabled rfl
        have bound : c.orders[direction.index]? = some band := by simpa [component,eq,hc] using field
        rw [order] at accepted
        exact CalibratedPosteriorBounds.scenario_order_encloses (s.archives.map ArchiveIntegrals.name) s.withheld direction rows p (weight p)
          (fun r hr => (atRow r hr).1) accepted hc bound a b (fun r hr => (atRow r hr).2) ha hb pos

#print axioms phase_encloses
#print axioms followup_probability_encloses
#print axioms followup_hull_encloses
end SciCert.UQ.StratigraphicPosteriorReports
