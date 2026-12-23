import SciCert.UQ.StratigraphicCalendarPosterior
import SciCert.UQ.StratigraphicWorldWeights

/-! Archive and physical-world probabilities normalize the selected mass
on the original dated roster. Calendar windows select event mass and an
exact proxy release selects the updated reading evidence. Zero-mass modes
retain their original labels. -/
namespace SciCert.UQ.StratigraphicCalendarModes

open AffinePolygonMoments (Band)
open CalibratedPolygonPosterior (Integrated)
open CalibratedPosteriorBounds (MassBound Contains weightedBand weightedMass weighted_mass_enclosed
  grouped_probability_encloses)
open CalibratedPosteriorMixture (probability subtractEndpoints)
open StratigraphicPosteriorOriginals (Reconstruction WorldId Prior)
open StratigraphicPosteriorReports (Rows weight mass weightsOK weightsOK_lookup lookup_member_of_nodup)
open StratigraphicPosteriorMeasure (PhysicalMasses nonnegativeTargetMasses physical_mass_bounds)
open StratigraphicWorldWeights (archiveNames)

structure Conditional where
  archives : List (String × Band)
  worlds : List (WorldId × Band)
  deriving DecidableEq

structure View where
  normalizer : Band
  status : String
  conditional : Option Conditional
  deriving DecidableEq

abbrev Views := List (String × View)

inductive Mode
  | archive (name : String)
  | world (id : WorldId)

def Mode.includes : Mode → WorldId → Bool
  | .archive name, id => id.1 == name
  | .world key, id => id == key

def Mode.Registered (s : Reconstruction) : Mode → Prop
  | .archive a => a ∈ archiveNames s
  | .world w => w ∈ s.worldIds

def Mode.read (mode : Mode) (view : View) : Option Band := do
  let c ← view.conditional
  match mode with
  | .archive name => c.archives.lookup name
  | .world id => c.worlds.lookup id

def checks (s : Reconstruction) (rows : Rows) : Bool :=
  decide ((rows.map Prod.fst).Nodup ∧ (archiveNames s).Nodup)

abbrev RowMass := WorldId × Integrated → Band

def normalizerBy (bounds : RowMass) (rows : Rows) (p : Prior) :=
  weightedBand rows (fun r => weight p r.1) bounds

def selectedBy (bounds : RowMass) (rows : Rows) (p : Prior) (mode : Mode) : Band :=
  let part := normalizerBy bounds (rows.filter (fun r => mode.includes r.1)) p
  probability part (subtractEndpoints (normalizerBy bounds rows p) part)

def scenarioBy (bounds : RowMass) (s : Reconstruction) (rows : Rows) (p : Prior) : View :=
  let z := normalizerBy bounds rows p
  if 0 < z.1 then
    ⟨z,"BOUNDED",some ⟨(archiveNames s).map (fun name => (name,selectedBy bounds rows p (.archive name))),
      (rows.map Prod.fst).map (fun id => (id,selectedBy bounds rows p (.world id)))⟩⟩
  else ⟨z,if z.2 = 0 then "ZERO_EVIDENCE" else "POSITIVE_NORMALIZER_UNRESOLVED",none⟩

def onRows (bounds : RowMass) (s : Reconstruction) (rows : Rows) : Views :=
  s.priors.map fun (name,p) => (name,scenarioBy bounds s rows p)

def ageWindowMass : RowMass := fun r => r.2.masses.event

def normalizer := normalizerBy ageWindowMass
def selected := selectedBy ageWindowMass
def scenario := scenarioBy ageWindowMass

def reports (s : Reconstruction) (phase : Bool) : Option Views := do
  let rows ← s.phaseIntegrals phase
  return onRows ageWindowMass s rows

def hull (mode : Mode) (views : Views) : Option Band :=
  (views.mapM (fun r => mode.read r.2)).bind CalibratedPosteriorStudy.hull?

def archiveHulls (s : Reconstruction) (views : Views) : Option (List (String × Band)) :=
  (archiveNames s).mapM fun a => (hull (.archive a) views).map (fun b => (a,b))

def worldHulls (s : Reconstruction) (views : Views) : Option (List (WorldId × Band)) :=
  s.worldIds.mapM fun w => (hull (.world w) views).map (fun b => (w,b))

def resultKind (views : Views) : String :=
  match views.mapM (fun r => r.2.conditional) with
  | some (first :: rest) =>
    let singleton (b : Band) := b.1 == b.2
    if (first :: rest).all (fun c => c.archives.all (fun r => singleton r.2) &&
      c.worlds.all (fun r => singleton r.2)) then "exact-posterior-quantities" else "outer-enclosure"
  | _ => "unresolved"

private theorem read_selected (bounds : RowMass) (s : Reconstruction) (rows : Rows) (p : Prior) (mode : Mode)
    (same : rows.map Prod.fst = s.worldIds) (unique : checks s rows = true)
    (used : mode.Registered s) (positive : 0 < (normalizerBy bounds rows p).1) :
    mode.read (scenarioBy bounds s rows p) = some (selectedBy bounds rows p mode) := by
  have ids : (rows.map Prod.fst).Nodup ∧ (archiveNames s).Nodup := of_decide_eq_true unique
  cases mode with
  | archive a =>
    have found : a ∈ archiveNames s := used
    let entries := (archiveNames s).map (fun n => (n,selectedBy bounds rows p (.archive n)))
    have member : (a,selectedBy bounds rows p (.archive a)) ∈ entries := List.mem_map.mpr ⟨a,found,rfl⟩
    have distinct : (entries.map Prod.fst).Nodup := by simpa [entries,List.map_map,Function.comp_def] using ids.2
    simpa [Mode.read,scenarioBy,positive,entries] using lookup_member_of_nodup distinct member
  | world id =>
    have found : id ∈ rows.map Prod.fst := by
      rw [same]
      exact used
    let entries := (rows.map Prod.fst).map (fun w => (w,selectedBy bounds rows p (.world w)))
    have member : (id,selectedBy bounds rows p (.world id)) ∈ entries := List.mem_map.mpr ⟨id,found,rfl⟩
    have distinct : (entries.map Prod.fst).Nodup := by simpa [entries,List.map_map,Function.comp_def] using ids.1
    simpa [Mode.read,scenarioBy,positive,entries] using lookup_member_of_nodup distinct member

noncomputable section

def trueWeight (rows : Rows) (p : Prior) (event : WorldId → ℝ) (mode : Mode) :=
  mass (rows.filter (fun r => mode.includes r.1)) p event / mass rows p event

private theorem hull_preserves {views : Views} {mode : Mode} {name : String} {r : View} {outer : Band}
    {x : ℝ} (member : (name,r) ∈ views) (output : hull mode views = some outer)
    (individual : ∀ b, mode.read r = some b → Contains b x) : Contains outer x := by
  unfold hull at output
  obtain ⟨bands, decoded, selected⟩ := Option.bind_eq_some_iff.mp output
  obtain ⟨inner, found, known⟩ := CalibratedPosteriorStudy.map_some_member
    (fun p => mode.read p.2) views decoded member
  exact CalibratedPosteriorStudy.hull_contains selected found x (individual inner known)

/-- Named mode probabilities share the evidence of the entire labelled mixture. -/
def ModeWeightsEnclose (s : Reconstruction) (rows : Rows) (views : Views) (name : String) (p : Prior)
    (evidence : WorldId → ℝ) : Prop :=
  ∃ r, (name,r) ∈ views ∧ MassBound r.normalizer (mass rows p evidence) ∧
    (r.normalizer.2 = 0 → mass rows p evidence = 0) ∧
    (r.conditional.isSome = true ↔ 0 < r.normalizer.1) ∧
    ∀ mode, mode.Registered s →
      (0 < r.normalizer.1 → ∃ band, mode.read r = some band) ∧
      (∀ band, mode.read r = some band → Contains band (trueWeight rows p evidence mode)) ∧
      (∀ band, hull mode views = some band → Contains band (trueWeight rows p evidence mode))

/-- The selected weighted evidence and its disjoint complement use the same
validated masses as the original mixture normalizer. -/
theorem mode_weights_from_bounds (bounds : RowMass) (s : Reconstruction) (rows : Rows)
    (roster : rows.map Prod.fst = s.worldIds) (complete : checks s rows = true)
    (weights : weightsOK s rows = true) (name : String) (p : Prior) (registered : (name,p) ∈ s.priors)
    (evidence : WorldId → ℝ) (rowBounds : ∀ r ∈ rows, MassBound (bounds r) (evidence r.1)) :
    ModeWeightsEnclose s rows (onRows bounds s rows) name p evidence := by
  have member : (name,scenarioBy bounds s rows p) ∈ onRows bounds s rows :=
    List.mem_map.mpr ⟨(name,p),registered,rfl⟩
  have valid (r) (used : r ∈ rows) : 0 ≤ weight p r.1 := (weightsOK_lookup weights registered used).2
  have bounded := weighted_mass_enclosed rows (fun r => weight p r.1) bounds
    (fun r => evidence r.1) valid rowBounds
  have total : (scenarioBy bounds s rows p).normalizer = normalizerBy bounds rows p := by
    simp only [scenarioBy]; split <;> rfl
  have full : MassBound (scenarioBy bounds s rows p).normalizer (mass rows p evidence) := by
    rw [total]
    exact bounded
  refine ⟨scenarioBy bounds s rows p,member,full,full.zero_of_upper,?_,?_⟩
  · rw [total]
    by_cases h : 0 < (normalizerBy bounds rows p).1 <;> simp [scenarioBy,h]
  · intro mode found
    have output := read_selected bounds s rows p mode roster complete found
    have localSound : ∀ band, mode.read (scenarioBy bounds s rows p) = some band →
        Contains band (trueWeight rows p evidence mode) := by
      intro band accepted
      by_cases positive : 0 < (normalizerBy bounds rows p).1
      · have equal := Option.some.inj ((output positive).symm.trans accepted)
        rw [← equal]
        exact grouped_probability_encloses rows (fun r => mode.includes r.1)
          (fun r => weight p r.1) bounds (fun r => evidence r.1) valid rowBounds
          (full.positive_of_lower (by rw [total]; exact positive))
      · simp [Mode.read,scenarioBy,positive] at accepted
    refine ⟨fun positive => ⟨selectedBy bounds rows p mode,output (by rwa [total] at positive)⟩,localSound,?_⟩
    intro band accepted
    exact hull_preserves member accepted localSound

def PhysicalModeWeights (s : Reconstruction) (phase : Bool) : Prop :=
  ∀ rows views, s.phaseIntegrals phase = some rows → reports s phase = some views →
    ∀ name p, (name,p) ∈ s.priors → ∀ event other, PhysicalMasses s phase event other →
      ModeWeightsEnclose s rows views name p event

theorem physical_mode_weights (s : Reconstruction) (phase : Bool)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true)
    (weights : (s.phaseIntegrals phase).map (weightsOK s) = some true)
    (signs : (s.phaseIntegrals phase).map nonnegativeTargetMasses = some true)
    (complete : (s.phaseIntegrals phase).map (checks s) = some true) :
    PhysicalModeWeights s phase := by
  intro rows views opened projected name p registered event other actual
  have computed : onRows ageWindowMass s rows = views := by simpa [reports,opened] using projected
  have check : weightsOK s rows = true := by simpa [opened] using weights
  have unique : checks s rows = true := by simpa [opened] using complete
  have signed : nonnegativeTargetMasses rows = true := by simpa [opened] using signs
  have rowBounds := physical_mass_bounds s phase rows opened source geometry separation signed event other actual
  rw [← computed]
  exact mode_weights_from_bounds ageWindowMass s rows (s.phaseIntegrals_ids phase opened)
    unique check name p registered event (fun r h => (rowBounds r h).1)

#print axioms mode_weights_from_bounds
#print axioms physical_mode_weights
end
end SciCert.UQ.StratigraphicCalendarModes
