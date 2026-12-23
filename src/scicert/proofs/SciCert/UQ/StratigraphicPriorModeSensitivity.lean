import SciCert.UQ.StratigraphicCalendarModes
import SciCert.UQ.StratigraphicPredictivePosterior

/-! Mode probabilities use each mode's evidence and its disjoint complement in
the full original roster. The same realized likelihood is used at every
contamination vertex and every interior mixture. -/
namespace SciCert.UQ.StratigraphicPriorModeSensitivity

open SciCert.Wire
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound)
open CalibratedPolygonPosterior (Integrated)
open StratigraphicPosteriorOriginals (Reconstruction WorldId)
open StratigraphicPosteriorReports (Rows)
open StratigraphicPosteriorMeasure (PhysicalMasses)
open StratigraphicWorldWeights (archiveNames)
open StratigraphicCalendarModes (Mode)
open StratigraphicPriorSensitivity (Registration Vertices Reports WorldBounds FamilyEnclosures)

def authorized (request : Value) : Option Registration := do
  let enabled ← StratigraphicPriorSensitivity.retainsModes request
  guard (enabled = true)
  StratigraphicPriorSensitivity.read request

private def project (mode : Mode) (row : WorldId × Integrated) : WorldId × Integrated :=
  let m := row.2.masses
  let selected := mode.includes row.1
  (row.1,{row.2 with masses := {m with
    event := if selected then m.evidence else (0,0),
    complement := if selected then (0,0) else m.evidence}})

def modeRows (mode : Mode) (rows : Rows) : Rows :=
  rows.map (project mode)

structure Published where
  archives : List (String × Reports)
  worlds : List (WorldId × Reports)
  deriving DecidableEq

def reports (s : Reconstruction) (rows : Rows) (vs : Vertices) : Published :=
  let one := fun mode => StratigraphicPriorSensitivity.reports (modeRows mode rows) vs
  ⟨(archiveNames s).map (fun a => (a,one (.archive a))),
   s.worldIds.map (fun id => (id,one (.world id)))⟩

def replay (s : Reconstruction) (request : Value) (phase : Bool) : Option Published := do
  let q ← authorized request
  let rows ← s.phaseIntegrals phase
  let vs ← StratigraphicPriorSensitivity.vertices s q
  return reports s rows vs

def archiveHulls (out : Published) : Option (List (String × Band)) :=
  out.archives.mapM fun (name,vs) => (StratigraphicPriorSensitivity.hull vs).map (fun b => (name,b))

def worldHulls (out : Published) : Option (List (WorldId × Band)) :=
  out.worlds.mapM fun (id,vs) => (StratigraphicPriorSensitivity.hull vs).map (fun b => (id,b))

def resultKind (out : Published) : String :=
  let reports := out.archives.flatMap Prod.snd ++ out.worlds.flatMap Prod.snd
  StratigraphicPredictivePosterior.resultKind (reports.map fun (name,r) => (name,r.probability))

noncomputable section

def part (mode : Mode) (evidence : WorldId → ℝ) (selected : Bool) (id : WorldId) : ℝ :=
  if mode.includes id == selected then evidence id else 0

theorem partition (mode : Mode) (evidence : WorldId → ℝ) (id : WorldId) :
    part mode evidence true id + part mode evidence false id = evidence id := by
  cases h : mode.includes id <;> simp [part,h]

private theorem projected_checks (mode : Mode) (rows : Rows) (vs : Vertices) :
    StratigraphicPriorSensitivity.checks (modeRows mode rows) vs =
      StratigraphicPriorSensitivity.checks rows vs := by
  simp [StratigraphicPriorSensitivity.checks,modeRows,List.map_map,List.all_map,Function.comp_def,project]

private theorem projected_bounds (mode : Mode) (row : WorldId × Integrated) (evidence : WorldId → ℝ)
    (bounded : MassBound row.2.masses.evidence (evidence row.1)) :
    WorldBounds (project mode row) (part mode evidence true row.1) (part mode evidence false row.1) := by
  have zero : MassBound (0,0) 0 := by constructor <;> norm_num
  constructor
  · simpa [project,partition] using bounded
  · cases h : mode.includes row.1
    · simpa [project,part,h] using zero
    · simpa [project,part,h] using bounded
  · cases h : mode.includes row.1
    · simpa [project,part,h] using bounded
    · simpa [project,part,h] using zero

def FromEvidence (s : Reconstruction) (rows : Rows) (vs : Vertices) (evidence : WorldId → ℝ) : Prop :=
  ∀ mode, mode.Registered s → FamilyEnclosures (modeRows mode rows) vs
    (part mode evidence true) (part mode evidence false)

theorem modes_from_evidence (s : Reconstruction) (rows : Rows) (vs : Vertices) (evidence : WorldId → ℝ)
    (verified : StratigraphicPriorSensitivity.checks rows vs = true)
    (bounds : ∀ r ∈ rows, MassBound r.2.masses.evidence (evidence r.1)) :
    FromEvidence s rows vs evidence := by
  intro mode _
  apply StratigraphicPriorSensitivity.enclose_family
  · rwa [projected_checks]
  · intro r member
    change r ∈ rows.map (project mode) at member
    obtain ⟨original,used,rfl⟩ := List.mem_map.mp member
    exact projected_bounds mode original evidence (bounds original used)

def Sound (s : Reconstruction) (q : Registration) (phase : Bool) : Prop :=
  ∀ rows vs, s.phaseIntegrals phase = some rows → StratigraphicPriorSensitivity.vertices s q = some vs →
    ∀ a b : WorldId → ℝ, PhysicalMasses s phase a b →
      FromEvidence s rows vs (fun id => a id + b id)

theorem sound (s : Reconstruction) (q : Registration) (phase : Bool)
    (source : ∀ a ∈ s.archives, a.SourceSound) (geometry : s.geometry = true)
    (separation : s.datesSeparated = true)
    (checked : ∀ rows vs, s.phaseIntegrals phase = some rows → StratigraphicPriorSensitivity.vertices s q = some vs →
      StratigraphicPriorSensitivity.nonnegative rows = true ∧ StratigraphicPriorSensitivity.checks rows vs = true) :
    Sound s q phase := by
  intro rows vs opened registered a b actual
  obtain ⟨signs,weights⟩ := checked rows vs opened registered
  have enclosed := StratigraphicPriorSensitivity.world_bounds s phase rows opened source geometry separation
    signs a b actual
  exact modes_from_evidence s rows vs (fun id => a id + b id) weights (fun r used => (enclosed r used).evidence)

#print axioms partition
#print axioms modes_from_evidence
#print axioms sound
end
end SciCert.UQ.StratigraphicPriorModeSensitivity
