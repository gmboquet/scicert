import SciCert.UQ.StratigraphicPosteriorReports

/-! Interpret the published stratigraphic mixture using the physical
integrals of the reconstructed archive/world pairs. -/
namespace SciCert.UQ.StratigraphicPosteriorMeasure

open AffinePolygonMoments (Band)
open AffineRegionBounds (domain)
open AffineTriangleFan (Region)
open CalibratedPosteriorMeasure
open CalibratedPosteriorBounds (Contains MassBound)
open StratigraphicPosteriorOriginals
open StratigraphicPosteriorReports (Rows Reports enclosure mass weight weightsOK)
open MeasureTheory Set

def nonnegativeTargetMasses (rows : Rows) : Bool :=
  rows.all fun r => decide (0 ≤ r.2.masses.event.1 ∧ 0 ≤ r.2.masses.complement.1)

noncomputable section

private abbrev Point := Fin 2 → ℝ
private abbrev Lebesgue := (volume : Measure Point)

/-- Admissible physical responses for the original phase of a reconstructed
world. All fitted instruments and the target use one physical point. -/
structure WorldRealization (archive : ArchiveIntegrals) (world : WorldIntegrals)
    (regions : List Region) where
  reading : String → Point → ℝ
  target : Point → ℝ
  measurable : MeasurableSet (targetEvent target archive.inputs.event)
  adopted : ∀ d ∈ regions, FittedReadings d world.registered reading
  measured : ∀ d ∈ regions, ∀ s ∈ world.registered, s.fitted = true →
    AEMeasurable (reading s.name) (Lebesgue.restrict (domain d.rows))
  within : ∀ d ∈ regions, ∀ x ∈ domain d.rows,
    |target x - world.target.nominal.realValue x| ≤ (world.target.radius : ℝ)

def WorldRealization.eventMass {archive world regions} (m : WorldRealization archive world regions) : ℝ :=
  ∫ x in datedSupport regions,
    (targetEvent m.target archive.inputs.event).indicator (registeredLikelihood world.registered m.reading) x
      ∂(uniformPrior archive.inputs.prior)

def WorldRealization.complementMass {archive world regions} (m : WorldRealization archive world regions) : ℝ :=
  ∫ x in datedSupport regions,
    (targetEvent m.target archive.inputs.event)ᶜ.indicator (registeredLikelihood world.registered m.reading) x
      ∂(uniformPrior archive.inputs.prior)

/-- Held-out dates restrict the fitted support while preserving the
physical prior and the fitted likelihood. -/
theorem withheld_evidence_le (archive : ArchiveIntegrals) (source : archive.SourceSound)
    (world : WorldIntegrals) (withheld : List Region) (selected : archive.inputs.withheld = some withheld)
    (reading : String → Point → ℝ)
    (integrable : IntegrableOn (registeredLikelihood world.registered reading) (datedSupport archive.inputs.fitted)
      (uniformPrior archive.inputs.prior)) :
    (∫ x in datedSupport withheld, registeredLikelihood world.registered reading x
      ∂(uniformPrior archive.inputs.prior)) ≤
      ∫ x in datedSupport archive.inputs.fitted, registeredLikelihood world.registered reading x
        ∂(uniformPrior archive.inputs.prior) :=
  setIntegral_mono_set integrable
    (Filter.Eventually.of_forall (registeredLikelihood_nonnegative world.registered reading))
    (HasSubset.Subset.eventuallyLE (source.followupContained withheld selected))

def PhysicalMasses (study : Reconstruction) (followup : Bool) (event other : WorldId → ℝ) : Prop :=
  ∀ a ∈ study.archives, ∀ w ∈ a.worlds,
    ∃ regions, a.inputs.domains followup = some regions ∧
      ∃ m : WorldRealization a w regions,
        event (a.name,w.name) = m.eventMass ∧ other (a.name,w.name) = m.complementMass

theorem physical_mass_bounds (study : Reconstruction) (followup : Bool) (rows : Rows)
    (opened : study.phaseIntegrals followup = some rows)
    (source : ∀ a ∈ study.archives, a.SourceSound)
    (geometry : study.geometry = true) (separation : study.datesSeparated = true)
    (nonnegative : nonnegativeTargetMasses rows = true)
    (event other : WorldId → ℝ) (actual : PhysicalMasses study followup event other) :
    ∀ row ∈ rows, MassBound row.2.masses.event (event row.1) ∧
      MassBound row.2.masses.complement (other row.1) := by
  intro row used
  obtain ⟨a, archived, w, registered, identity, replayed⟩ := study.phaseIntegrals_source followup opened used
  obtain ⟨regions, dated, model, eventValue, otherValue⟩ := actual a archived w registered
  have bands := a.phase_measure (source a archived) (List.all_eq_true.mp geometry a archived)
    (List.all_eq_true.mp separation a archived) w registered followup regions row.2 dated replayed
    model.reading model.target model.measurable model.adopted model.measured model.within
  have signs : 0 ≤ row.2.masses.event.1 ∧ 0 ≤ row.2.masses.complement.1 :=
    of_decide_eq_true (List.all_eq_true.mp nonnegative row used)
  rw [identity, eventValue, otherValue]
  exact ⟨⟨signs.1, bands.2.1.1, bands.2.1.2⟩,
    ⟨signs.2, bands.2.2.1, bands.2.2.2⟩⟩

def PhysicalTargetEncloses (study : Reconstruction) (followup : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals followup = some rows →
    StratigraphicPosteriorMixture.scenarios study followup = some reports →
    ∀ hull, enclosure none reports = some hull → ∀ name p, (name,p) ∈ study.priors →
    ∀ event other : WorldId → ℝ, PhysicalMasses study followup event other →
      0 < mass rows p event + mass rows p other →
      Contains hull (mass rows p event / (mass rows p event + mass rows p other))

/-- The cross-prior target range encloses the conditional probability of
every admissible original physical realization with positive evidence. -/
theorem phase_physical_encloses (study : Reconstruction) (followup : Bool)
    (source : ∀ a ∈ study.archives, a.SourceSound)
    (geometry : study.geometry = true) (separation : study.datesSeparated = true)
    (weights : (study.phaseIntegrals followup).map (weightsOK study) = some true)
    (nonnegative : (study.phaseIntegrals followup).map nonnegativeTargetMasses = some true) :
    PhysicalTargetEncloses study followup := by
  intro rows reports opened published hull observed name p registered event other actual positive
  have verified : nonnegativeTargetMasses rows = true := by simpa [opened] using nonnegative
  have bounds := physical_mass_bounds study followup rows opened source geometry separation verified event other actual
  exact StratigraphicPosteriorReports.phase_encloses study followup weights rows reports opened published
    none hull (by simp) observed name p registered event other (fun r h => (bounds r h).1)
    (fun r h => (bounds r h).2) positive

def PhysicalNamedTargetEncloses (study : Reconstruction) (followup : Bool) : Prop :=
  ∀ rows reports, study.phaseIntegrals followup = some rows →
    StratigraphicPosteriorMixture.scenarios study followup = some reports →
    ∀ name p, (name,p) ∈ study.priors → ∀ event other : WorldId → ℝ,
      PhysicalMasses study followup event other → 0 < mass rows p event + mass rows p other →
      ∃ r, (name,r) ∈ reports ∧ ∀ c, r.conditional = some c →
        Contains c.target (mass rows p event / (mass rows p event + mass rows p other))

/-- A named published report uses its own registered prior weights for the
event and complement integrals on all of the original worlds. -/
theorem phase_physical_named (study : Reconstruction) (followup : Bool)
    (source : ∀ a ∈ study.archives, a.SourceSound)
    (geometry : study.geometry = true) (separation : study.datesSeparated = true)
    (weights : (study.phaseIntegrals followup).map (weightsOK study) = some true)
    (nonnegative : (study.phaseIntegrals followup).map nonnegativeTargetMasses = some true) :
    PhysicalNamedTargetEncloses study followup := by
  intro rows reports opened published name p registered event other actual positive
  have verified : nonnegativeTargetMasses rows = true := by simpa [opened] using nonnegative
  have bounds := physical_mass_bounds study followup rows opened source geometry separation verified event other actual
  have checked : weightsOK study rows = true := by simpa [opened] using weights
  have priorCheck := List.all_eq_true.mp checked (name,p) registered
  have weightsAt (r : WorldId × CalibratedPolygonPosterior.Integrated) (used : r ∈ rows) :
      p.lookup r.1 = some (weight p r.1) ∧ 0 ≤ weight p r.1 := by
    have present := List.all_eq_true.mp priorCheck r used
    cases found : p.lookup r.1 with
    | none => simp [found] at present
    | some w =>
      have nonneg : 0 ≤ w := by simpa [found] using present
      simp [weight, found, nonneg]
  obtain ⟨r, inReport, replayed⟩ := StratigraphicPosteriorReports.namedScenario_of_prior
    study followup rows reports opened published name p registered
  refine ⟨r, inReport, ?_⟩
  intro c conditional
  unfold StratigraphicPosteriorMixture.scenario at replayed
  obtain ⟨raw, selected, wrapped⟩ := Option.bind_eq_some_iff.mp replayed
  have built : (⟨raw.normalizer, raw.conditional.map fun part =>
      ⟨part.worlds, part.groups, part.target, part.targetMean, part.orders, part.predictions⟩⟩ :
      StratigraphicPosteriorMixture.ScenarioReport) = r := Option.some.inj wrapped
  subst r
  have mapped : raw.conditional.map (fun part =>
      ⟨part.worlds, part.groups, part.target, part.targetMean, part.orders, part.predictions⟩) = some c := conditional
  obtain ⟨part, present, rfl⟩ := Option.map_eq_some_iff.mp mapped
  exact CalibratedPosteriorBounds.scenario_target_encloses (study.archives.map ArchiveIntegrals.name)
    study.withheld study.order rows p (weight p) (fun r h => (weightsAt r h).1) selected present event other
    (fun r h => (weightsAt r h).2) (fun r h => (bounds r h).1) (fun r h => (bounds r h).2) positive

#print axioms physical_mass_bounds
#print axioms withheld_evidence_le
#print axioms phase_physical_encloses
#print axioms phase_physical_named
end
end SciCert.UQ.StratigraphicPosteriorMeasure
