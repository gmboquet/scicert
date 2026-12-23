import SciCert.UQ.StratigraphicPosteriorMeasure

/-! Predict the original held-out date bands under the fitted archive
posterior. Both phases share the physical likelihood and the prior. -/
namespace SciCert.UQ.StratigraphicDateMeasure

open AffinePolygonMoments (Band)
open AffineRegionBounds (domain realValue_continuous)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (Integrated integrate_records integrate_valid integrate_target_radius)
open CalibratedPosteriorMeasure
open CalibratedPosteriorBounds (Contains MassBound weightedMass)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (DatePrediction datePredictions followupProbabilities)
open StratigraphicPosteriorReports (Rows weight weightsOK mass weightsOK_lookup namedNormalizer_encloses
  datePrediction_of_prior followupHull followup_probability_encloses followup_hull_encloses)
open MeasureTheory Set

def nonnegativeEvidence (rows : Rows) : Bool :=
  rows.all fun r => decide (0 ≤ r.2.masses.evidence.1)

noncomputable section

private abbrev Point := Fin 2 → ℝ
private abbrev Lebesgue := (volume : Measure Point)

/-- The fitted sensor signals used in a held-out prediction are the same
functions on the original physical coordinates in both phases. -/
structure WorldReadings (world : WorldIntegrals) (regions : List Region) where
  reading : String → Point → ℝ
  adopted : ∀ d ∈ regions, FittedReadings d world.registered reading
  measured : ∀ d ∈ regions, ∀ s ∈ world.registered, s.fitted = true →
    AEMeasurable (reading s.name) (Lebesgue.restrict (domain d.rows))

def WorldReadings.restrict {world : WorldIntegrals} {fitted : List Region} (data : WorldReadings world fitted)
    (withheld : List Region) (inside : ∀ d ∈ withheld, ∃ f ∈ fitted, domain d.rows ⊆ domain f.rows) :
    WorldReadings world withheld where
  reading := data.reading
  adopted := fun d h => by
    obtain ⟨f, hf, contained⟩ := inside d h
    exact ae_restrict_of_ae_restrict_of_subset contained (data.adopted f hf)
  measured := fun d h s hs fit => by
    obtain ⟨f, hf, contained⟩ := inside d h
    exact (data.measured f hf s hs fit).mono_measure (Measure.restrict_mono contained le_rfl)

def WorldReadings.evidence {world regions} (data : WorldReadings world regions) (prior : Region) : ℝ :=
  ∫ x in datedSupport regions, registeredLikelihood world.registered data.reading x ∂(uniformPrior prior)

/-- Only the original measured likelihood is needed to interpret a date
prediction. Use a nominal target to instantiate the total evidence theorem. -/
theorem phase_evidence (archive : ArchiveIntegrals) (source : archive.SourceSound)
    (geometry : archive.geometry = true) (separation : archive.datesSeparated = true)
    (world : WorldIntegrals) (used : world ∈ archive.worlds)
    (followup : Bool) (regions : List Region) (run : Integrated)
    (selected : archive.inputs.domains followup = some regions) (reported : world.phase followup = some run)
    (data : WorldReadings world regions) :
    ProxyCalibration.inside run.masses.evidence (data.evidence archive.inputs.prior) := by
  let nominal := world.target.nominal.realValue
  have eventMeasurable : MeasurableSet (targetEvent nominal archive.inputs.event) := by
    have continuous : Continuous nominal := realValue_continuous world.target.nominal
    exact ((isClosed_le continuous_const continuous).inter (isClosed_le continuous continuous_const)).measurableSet
  have accepted := source.replayed world used followup regions run selected reported
  have nonnegative : (0 : ℝ) ≤ (world.target.radius : ℝ) := by exact_mod_cast integrate_target_radius accepted
  have within : ∀ d ∈ regions, ∀ x ∈ domain d.rows, |nominal x - world.target.nominal.realValue x| ≤
      (world.target.radius : ℝ) := by
    intro d hd x hx
    simpa [nominal] using nonnegative
  exact (archive.phase_measure source geometry separation world used followup regions run selected reported
    data.reading nominal eventMeasurable data.adopted data.measured within).1

theorem withheld_evidence_mono (archive : ArchiveIntegrals) (source : archive.SourceSound)
    (geometry : archive.geometry = true) (separation : archive.datesSeparated = true)
    (world : WorldIntegrals) (used : world ∈ archive.worlds)
    (withheld : List Region) (selected : archive.inputs.withheld = some withheld)
    (fitted : WorldReadings world archive.inputs.fitted) :
    (fitted.restrict withheld (source.followupCells withheld selected)).evidence archive.inputs.prior ≤
      fitted.evidence archive.inputs.prior := by
  let prior := archive.inputs.prior
  let likelihood := registeredLikelihood world.registered fitted.reading
  let fit := archive.inputs.fitted
  have chosen : archive.inputs.domains false = some fit := rfl
  have accepted := source.replayed world used false fit world.fit chosen rfl
  obtain ⟨checked, verified, ordered⟩ := archive.phase_geometry source geometry separation
    world used false fit world.fit chosen rfl
  have localInt (d : Region) (hd : d ∈ fit) : IntegrableOn likelihood (domain d.rows) :=
    registeredLikelihood_integrable d (List.all_eq_true.mp verified d (integrate_records accepted hd))
      world.registered fitted.reading (fitted.measured d hd)
  have disjoint := datedSeparation_sound fit archive.inputs.dateCoordinate
    (fun d hd => List.all_eq_true.mp verified d (integrate_records accepted hd)) ordered
  have integrated := (regionalIntegral_support fit likelihood disjoint localInt).1
  have physical : datedSupport fit ⊆ domain prior.rows :=
    datedSupport_subset fit (source.contained false fit chosen)
  have subset := source.followupContained withheld selected
  have area : (0 : ℝ) ≤ (prior.integral [] : ℝ) := by exact_mod_cast (integrate_valid accepted).1.le
  change (∫ x in datedSupport withheld, likelihood x ∂(uniformPrior prior)) ≤
    ∫ x in datedSupport fit, likelihood x ∂(uniformPrior prior)
  rw [uniformPrior_integral prior checked _ (subset.trans physical),
    uniformPrior_integral prior checked _ physical]
  refine div_le_div_of_nonneg_right ?_ area
  exact setIntegral_mono_set integrated
    (Filter.Eventually.of_forall (registeredLikelihood_nonnegative world.registered fitted.reading))
    (HasSubset.Subset.eventuallyLE subset)

def PhysicalDateMasses (study : Reconstruction) (fit updated : WorldId → ℝ) : Prop :=
  ∀ a ∈ study.archives, ∀ w ∈ a.worlds, ∃ withheld, ∃ selected : a.inputs.withheld = some withheld,
    ∃ fitted : WorldReadings w a.inputs.fitted,
      fit (a.name,w.name) = fitted.evidence a.inputs.prior ∧
      updated (a.name,w.name) =
        ∫ x in datedSupport withheld, registeredLikelihood w.registered fitted.reading x ∂(uniformPrior a.inputs.prior)

theorem physical_date_phase_bounds (study : Reconstruction) (followup : Bool) (rows : Rows)
    (opened : study.phaseIntegrals followup = some rows)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true) (nonnegative : nonnegativeEvidence rows = true)
    (fit updated : WorldId → ℝ) (actual : PhysicalDateMasses study fit updated) :
    ∀ row ∈ rows, MassBound row.2.masses.evidence ((if followup then updated else fit) row.1) := by
  intro row used
  obtain ⟨a, archived, w, registered, identity, replayed⟩ := study.phaseIntegrals_source followup opened used
  obtain ⟨withheld, selected, fitted, fitValue, updateValue⟩ := actual a archived w registered
  have original := source a archived
  have checked := List.all_eq_true.mp geometry a archived
  have ordered := List.all_eq_true.mp separation a archived
  have lower : 0 ≤ row.2.masses.evidence.1 := of_decide_eq_true (List.all_eq_true.mp nonnegative row used)
  cases followup with
  | false =>
    have enclosed := phase_evidence a original checked ordered w registered false a.inputs.fitted row.2 rfl replayed fitted
    change MassBound row.2.masses.evidence (fit row.1)
    rw [identity, fitValue]
    exact ⟨lower, enclosed.1, enclosed.2⟩
  | true =>
    have dated : a.inputs.domains true = some withheld := selected
    let limited := fitted.restrict withheld (original.followupCells withheld selected)
    have enclosed := phase_evidence a original checked ordered w registered true withheld row.2 dated replayed limited
    change MassBound row.2.masses.evidence (updated row.1)
    rw [identity, updateValue]
    exact ⟨lower, enclosed.1, enclosed.2⟩

theorem physical_date_mass_le (study : Reconstruction)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true)
    (fit updated : WorldId → ℝ) (actual : PhysicalDateMasses study fit updated) :
    ∀ id ∈ study.worldIds, updated id ≤ fit id := by
  intro id used
  unfold Reconstruction.worldIds at used
  obtain ⟨a, archived, grouped⟩ := List.mem_flatMap.mp used
  obtain ⟨w, registered, rfl⟩ := List.mem_map.mp grouped
  obtain ⟨withheld, selected, fitted, fitValue, updateValue⟩ := actual a archived w registered
  rw [updateValue, fitValue]
  exact withheld_evidence_mono a (source a archived) (List.all_eq_true.mp geometry a archived)
    (List.all_eq_true.mp separation a archived) w registered withheld selected fitted

def priorEvidence (study : Reconstruction) (p : Prior) (actual : WorldId → ℝ) : ℝ :=
  weightedMass study.worldIds (weight p) actual

theorem phase_mass_eq (study : Reconstruction) (followup : Bool) {rows : Rows}
    (opened : study.phaseIntegrals followup = some rows) (p : Prior) (actual : WorldId → ℝ) :
    mass rows p actual = priorEvidence study p actual := by
  simp only [mass, priorEvidence, weightedMass, ← study.phaseIntegrals_ids followup opened,
    List.map_map, Function.comp_def]

private theorem priorEvidence_mono (study : Reconstruction) (p : Prior) (fit updated : WorldId → ℝ)
    (weights : ∀ id ∈ study.worldIds, 0 ≤ weight p id)
    (subset : ∀ id ∈ study.worldIds, updated id ≤ fit id) :
    priorEvidence study p updated ≤ priorEvidence study p fit := by
  unfold priorEvidence weightedMass
  have sum_mono (ids : List WorldId) (covered : ∀ id ∈ ids, id ∈ study.worldIds) :
      (ids.map fun id => (weight p id : ℝ) * updated id).sum ≤
        (ids.map fun id => (weight p id : ℝ) * fit id).sum := by
    induction ids with
    | nil => simp
    | cons id tail ih =>
      have registered := covered id (by simp)
      have pos : (0 : ℝ) ≤ (weight p id : ℝ) := by exact_mod_cast weights id registered
      simpa only [List.map_cons, List.sum_cons] using add_le_add
        (mul_le_mul_of_nonneg_left (subset id registered) pos)
        (ih (fun x hx => covered x (List.mem_cons_of_mem _ hx)))
  exact sum_mono study.worldIds (fun _ h => h)

/-- Each published prediction encloses a probability under its own original
prior and shared fitted likelihood. A present cross-prior hull encloses all
such probabilities. A missing band leaves the probability unresolved. -/
def PhysicalDatePredictions (study : Reconstruction) : Prop :=
  ∀ published, followupProbabilities study = some published →
    ∀ name p, (name,p) ∈ study.priors → ∀ fit updated : WorldId → ℝ,
      PhysicalDateMasses study fit updated →
      ∃ result : Option Band, (name,result) ∈ published ∧
        (∀ band, result = some band →
          0 < priorEvidence study p fit ∧ Contains band (priorEvidence study p updated / priorEvidence study p fit)) ∧
        (∀ hull, followupHull study = some (some hull) →
          0 < priorEvidence study p fit ∧ Contains hull (priorEvidence study p updated / priorEvidence study p fit))

theorem physical_date_predictions (study : Reconstruction)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true)
    (fitWeights : (study.phaseIntegrals false).map (weightsOK study) = some true)
    (updateWeights : (study.phaseIntegrals true).map (weightsOK study) = some true)
    (fitEvidence : (study.phaseIntegrals false).map nonnegativeEvidence = some true)
    (updateEvidence : (study.phaseIntegrals true).map nonnegativeEvidence = some true) :
    PhysicalDatePredictions study := by
  intro published reported name p registered fit updated actual
  unfold followupProbabilities at reported
  obtain ⟨predictions, opened, payload⟩ := Option.map_eq_some_iff.mp reported
  have replayed := opened
  unfold datePredictions at replayed
  obtain ⟨fitRows, fitted, rest⟩ := Option.bind_eq_some_iff.mp replayed
  obtain ⟨updateRows, restricted, _⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,u,fitReport,updateReport,entered⟩ := datePrediction_of_prior fitted restricted opened registered
  have checkedFit : weightsOK study fitRows = true := by simpa [fitted] using fitWeights
  have checkedUpdate : weightsOK study updateRows = true := by simpa [restricted] using updateWeights
  have signFit : nonnegativeEvidence fitRows = true := by simpa [fitted] using fitEvidence
  have signUpdate : nonnegativeEvidence updateRows = true := by simpa [restricted] using updateEvidence
  have bfit : MassBound f.normalizer (priorEvidence study p fit) := by
    rw [← phase_mass_eq study false fitted p fit]
    exact namedNormalizer_encloses checkedFit registered fitReport fit
      (physical_date_phase_bounds study false fitRows fitted source geometry separation signFit fit updated actual)
  have bupdate : MassBound u.normalizer (priorEvidence study p updated) := by
    rw [← phase_mass_eq study true restricted p updated]
    exact namedNormalizer_encloses checkedUpdate registered updateReport updated
      (physical_date_phase_bounds study true updateRows restricted source geometry separation signUpdate fit updated actual)
  have subset : priorEvidence study p updated ≤ priorEvidence study p fit := by
    refine priorEvidence_mono study p fit updated ?_
      (physical_date_mass_le study source geometry separation fit updated actual)
    intro id used
    rw [← study.phaseIntegrals_ids false fitted] at used
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp used
    exact (weightsOK_lookup checkedFit registered hr).2
  let row : DatePrediction := ⟨name,f.normalizer,u.normalizer⟩
  have positive {band : Band} (output : row.bounds = some band) : 0 < priorEvidence study p fit := by
    by_cases defined : 0 < f.normalizer.1
    · exact bfit.positive_of_lower defined
    · simp [row,DatePrediction.bounds,StratigraphicPosteriorMixture.followupProbability,defined] at output
  refine ⟨row.bounds, ?_, ?_, ?_⟩
  · rw [← payload]
    exact List.mem_map.mpr ⟨row, entered, rfl⟩
  · intro band output
    exact ⟨positive output,followup_probability_encloses output bfit bupdate subset⟩
  · intro hull output
    have calculated : (predictions.mapM DatePrediction.bounds).bind CalibratedPosteriorStudy.hull? = some hull := by
      simpa [followupHull,opened] using output
    obtain ⟨bands,allBands,_⟩ := Option.bind_eq_some_iff.mp calculated
    obtain ⟨band,_,named⟩ := CalibratedPosteriorStudy.map_some_member DatePrediction.bounds predictions allBands entered
    exact ⟨positive named,followup_hull_encloses study predictions hull opened output row entered _ _ bfit bupdate subset⟩

#print axioms physical_date_phase_bounds
#print axioms physical_date_mass_le
#print axioms physical_date_predictions
end
end SciCert.UQ.StratigraphicDateMeasure
