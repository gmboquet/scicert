import SciCert.UQ.StratigraphicDateMeasure

/-! Archive and physical-world weights are conditional probabilities of
subsets of the original finite mixture under the fitted dated likelihood. -/
namespace SciCert.UQ.StratigraphicWorldWeights

open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Contains MassBound scaleBand weightedBand
  selected_probability_encloses grouped_probability_encloses scenario_alternatives)
open CalibratedPosteriorMixture (probability subtractEndpoints)
open StratigraphicDateMeasure (WorldReadings phase_evidence nonnegativeEvidence)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorMixture (ScenarioReport Conditional forPrior scenarios)
open StratigraphicPosteriorReports (Rows mass weight weightsOK weightsOK_lookup namedNormalizer_encloses
  namedNormalizer_spec namedScenario_of_prior)

def archiveNames (s : Reconstruction) : List String := s.archives.map ArchiveIntegrals.name

def phaseChecks (s : Reconstruction) (rows : Rows) : Bool :=
  nonnegativeEvidence rows && decide ((rows.map Prod.fst).Nodup ∧ (archiveNames s).Nodup)

noncomputable section

def PhysicalEvidence (study : Reconstruction) (phase : Bool) (e : WorldId → ℝ) : Prop :=
  ∀ a ∈ study.archives, ∀ w ∈ a.worlds, ∃ regions, a.inputs.domains phase = some regions ∧
    ∃ data : WorldReadings w regions, e (a.name,w.name) = data.evidence a.inputs.prior

theorem physical_evidence_bounds (study : Reconstruction) (phase : Bool)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true) (rows : Rows) (opened : study.phaseIntegrals phase = some rows)
    (nonnegative : nonnegativeEvidence rows = true) (e : WorldId → ℝ) (actual : PhysicalEvidence study phase e) :
    ∀ row ∈ rows, MassBound row.2.masses.evidence (e row.1) := by
  intro row used
  obtain ⟨a, ha, w, hw, identity, reported⟩ := study.phaseIntegrals_source phase opened used
  obtain ⟨regions, dated, data, value⟩ := actual a ha w hw
  have enclosed := phase_evidence a (source a ha) (List.all_eq_true.mp geometry a ha)
    (List.all_eq_true.mp separation a ha) w hw phase regions row.2 dated reported data
  have lower : 0 ≤ row.2.masses.evidence.1 := of_decide_eq_true (List.all_eq_true.mp nonnegative row used)
  rw [identity, value]
  exact ⟨lower, enclosed.1, enclosed.2⟩

private theorem zero_probability (z : Band) (positive : 0 < z.1) :
    probability (0,0) z = (0,0) := by
  obtain ⟨lo,hi⟩ := z
  have nonzero : lo ≠ 0 := ne_of_gt positive
  by_cases zero : hi = 0 <;> simp [probability, zero, nonzero]

/-- The published alternatives are the original archive and world rosters.
Each probability conditions on the same positive evidence for its named prior. -/
def PhysicalWeightsEnclose (study : Reconstruction) (phase : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals phase = some rows → scenarios study phase = some reports →
    ∀ name p, (name,p) ∈ study.priors → ∀ e, PhysicalEvidence study phase e →
      ∃ r, (name,r) ∈ reports ∧ MassBound r.normalizer (mass rows p e) ∧
        (r.normalizer.2 = 0 → mass rows p e = 0) ∧
        (r.conditional.isSome = true ↔ 0 < r.normalizer.1) ∧
        ∀ c, r.conditional = some c → 0 < mass rows p e ∧
          c.worlds.map Prod.fst = study.worldIds ∧ (c.worlds.map Prod.fst).Nodup ∧
          c.archives.map Prod.fst = archiveNames study ∧ (c.archives.map Prod.fst).Nodup ∧
          (∀ id band, (id,band) ∈ c.worlds →
            Contains band ((weight p id : ℝ)*e id / mass rows p e) ∧
              (weight p id = 0 → band = (0,0))) ∧
          (∀ archive band, (archive,band) ∈ c.archives →
            Contains band (mass (rows.filter (fun row => row.1.1 == archive)) p e / mass rows p e))

theorem physical_weights_enclose (study : Reconstruction) (phase : Bool)
    (source : ∀ a ∈ study.archives, a.SourceSound) (geometry : study.geometry = true)
    (separation : study.datesSeparated = true)
    (weights : (study.phaseIntegrals phase).map (weightsOK study) = some true)
    (checks : (study.phaseIntegrals phase).map (phaseChecks study) = some true) :
    PhysicalWeightsEnclose study phase := by
  intro rows reports opened published name p registered e actual
  have checked : weightsOK study rows = true := by simpa [opened] using weights
  have phaseOK : phaseChecks study rows = true := by simpa [opened] using checks
  have evidenceCheck : nonnegativeEvidence rows = true ∧
      (rows.map Prod.fst).Nodup ∧ (archiveNames study).Nodup := by
    simpa only [phaseChecks,Bool.and_eq_true,decide_eq_true_eq] using phaseOK
  have bounded := physical_evidence_bounds study phase source geometry separation rows opened evidenceCheck.1 e actual
  obtain ⟨r, present, run⟩ := namedScenario_of_prior study phase rows reports opened published name p registered
  have computed : forPrior study rows p = some r := run
  have normalizer := namedNormalizer_encloses checked registered computed e bounded
  have spec := namedNormalizer_spec checked registered computed
  refine ⟨r,present,normalizer,normalizer.zero_of_upper,spec.2,?_⟩
  intro c conditioned
  have lowerPositive := spec.2.mp (by simp [conditioned])
  have positive := normalizer.positive_of_lower lowerPositive
  unfold StratigraphicPosteriorMixture.scenario at run
  obtain ⟨raw, accepted, output⟩ := Option.bind_eq_some_iff.mp run
  have wrapper : (⟨raw.normalizer,raw.conditional.map fun part =>
    ⟨part.worlds,part.groups,part.target,part.targetMean,part.orders,part.predictions⟩⟩ : ScenarioReport) = r :=
      Option.some.inj output
  have sameNormalizer : raw.normalizer = r.normalizer := congrArg ScenarioReport.normalizer wrapper
  rw [← wrapper] at conditioned
  obtain ⟨original, available, rfl⟩ := Option.map_eq_some_iff.mp conditioned
  have sourceWeight (row) (used : row ∈ rows) := weightsOK_lookup checked registered used
  have formulas := scenario_alternatives (archiveNames study) study.withheld study.order rows p (weight p)
    (fun row used => (sourceWeight row used).1) accepted available
  rw [sameNormalizer] at formulas
  have worldRoster : original.worlds.map Prod.fst = rows.map Prod.fst := by
    simp only [formulas.1,List.map_map,Function.comp_def]
  have archiveRoster : original.groups.map Prod.fst = archiveNames study := by
    rw [formulas.2, List.map_map]
    exact List.map_id _
  refine ⟨positive,worldRoster.trans (study.phaseIntegrals_ids phase opened),?_,archiveRoster,?_,?_,?_⟩
  · simpa only [worldRoster] using evidenceCheck.2.1
  · simpa only [archiveRoster] using evidenceCheck.2.2
  · intro id band entered
    change (id,band) ∈ original.worlds at entered
    rw [formulas.1] at entered
    obtain ⟨row, used, entry⟩ := List.mem_map.mp entered
    have sameId : row.1 = id := congrArg Prod.fst entry
    have reported : probability (scaleBand (weight p row.1) row.2.masses.evidence)
        (subtractEndpoints r.normalizer (scaleBand (weight p row.1) row.2.masses.evidence)) = band :=
      congrArg Prod.snd entry
    subst id
    constructor
    · rw [← reported, spec.1]
      exact selected_probability_encloses rows (fun row => weight p row.1) (fun row => row.2.masses.evidence)
        (fun row => e row.1) (fun row h => (sourceWeight row h).2) bounded positive row used
    · intro zero
      rw [← reported,zero]
      simpa [scaleBand,subtractEndpoints] using zero_probability r.normalizer lowerPositive
  · intro archive band entered
    change (archive,band) ∈ original.groups at entered
    rw [formulas.2] at entered
    obtain ⟨key, used, entry⟩ := List.mem_map.mp entered
    have sameName : key = archive := congrArg Prod.fst entry
    let part := weightedBand (rows.filter (fun row => row.1.1 == key)) (fun row => weight p row.1)
      (fun row => row.2.masses.evidence)
    have reported : probability part (subtractEndpoints r.normalizer part) = band := congrArg Prod.snd entry
    subst archive
    rw [← reported,spec.1]
    exact grouped_probability_encloses rows (fun row => row.1.1 == key) (fun row => weight p row.1)
      (fun row => row.2.masses.evidence) (fun row => e row.1)
      (fun row used => (sourceWeight row used).2) bounded positive

#print axioms physical_evidence_bounds
#print axioms physical_weights_enclose
end
end SciCert.UQ.StratigraphicWorldWeights
