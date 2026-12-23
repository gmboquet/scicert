import SciCert.UQ.CoupledStratigraphicPosterior

/-! The forward, reverse and tie events in a coupled archive posterior use the
two registered event locations at one shared deposition coordinate. -/
namespace SciCert.UQ.StratigraphicPosteriorClock

open SciCert.Wire SciCert.Statistics MeasureTheory
open AffinePolygonMoments (Form)
open AffineTriangleFan (Region factorValue)
open ChronologyOriginals (EventAge)
open StratigraphicPosteriorOriginals (archiveLag lag? readRequest)
open CoupledStratigraphicPosterior (eventSeconds)

structure Clock where
  archive : String
  axis : String
  index : Fin 2
  first : EventAge
  second : EventAge
  deriving DecidableEq

def Clock.lag (c : Clock) := archiveLag c.index.val c.first c.second
def Clock.names (c : Clock) := (c.first.location.name, c.second.location.name)
noncomputable def Clock.firstSeconds (c : Clock) (x : Fin 2 → ℝ) := eventSeconds c.first (x c.index)
noncomputable def Clock.secondSeconds (c : Clock) (x : Fin 2 → ℝ) := eventSeconds c.second (x c.index)

abbrev Flow := CoupledStratigraphicOriginals.Reconstruction
abbrev Archive := CoupledStratigraphicOriginals.Archive
abbrev Posterior := StratigraphicPosteriorOriginals.Reconstruction

def sourceArchive (flow : Option Flow) (c : Clock) : Option Archive :=
  flow.bind (fun f => f.archives.find? (fun a => a.name == c.archive))

/-- Both location records and both affine BP-age laws are recovered from the archive. -/
def OriginalMatch (a : Archive) (c : Clock) : Prop :=
  a.name = c.archive ∧ a.binding.axes.length = 2 ∧
  a.binding.axes.get a.binding.deposition = c.axis ∧ a.binding.deposition.val = c.index.val ∧
  a.events.find? (fun e => e.location.name == c.first.location.name) = some c.first ∧
  a.events.find? (fun e => e.location.name == c.second.location.name) = some c.second ∧
  lag? a.events a.binding.deposition.val (some c.names) = some (some c.lag)

instance (a : Archive) (c : Clock) : Decidable (OriginalMatch a c) := by
  unfold OriginalMatch
  infer_instance

/-- The independent request chooses the two event names. The posterior archive
retains the form passed to both its fitted and held-out integrations. -/
def Registered (request : Value) (flow : Option Flow) (study : Option Posterior) (c : Clock) : Prop :=
  (readRequest request true).bind (·.order) = some c.names ∧
  (sourceArchive flow c).map (fun a => decide (OriginalMatch a c)) = some true ∧
  (study.bind (fun s => s.archives.find? (fun a => a.name == c.archive))).map (fun a => (a.name,a.lag)) =
    some (c.archive,some c.lag)

instance (request : Value) (flow : Option Flow) (study : Option Posterior) (c : Clock) :
    Decidable (Registered request flow study c) := by
  unfold Registered
  infer_instance

theorem original_events {request flow study c} (registered : Registered request flow study c) :
    ∃ a, sourceArchive flow c = some a ∧ OriginalMatch a c := by
  have checked := registered.2.1
  cases ha : sourceArchive flow c with
  | none => simp [ha] at checked
  | some a =>
    refine ⟨a,rfl,?_⟩
    simpa [ha] using checked

structure Meaning (c : Clock) : Prop where
  seconds : ∀ x, 31557600 * c.lag.realValue x = c.secondSeconds x - c.firstSeconds x
  before : ∀ x, 0 < c.lag.realValue x ↔ c.firstSeconds x < c.secondSeconds x
  after : ∀ x, 0 < c.lag.reverse.realValue x ↔ c.secondSeconds x < c.firstSeconds x
  tie : ∀ x, c.lag.realValue x = 0 ↔ c.firstSeconds x = c.secondSeconds x
  beforeIntegral : ∀ (r : Region) (fs : List Form), r.verified = true →
    (AffineEventIntegral.strictPlan r c.lag).valid = true →
    ((AffineEventIntegral.strictPlan r c.lag).evaluate r fs (some (r.integral fs)) : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows ∩ {x | c.firstSeconds x < c.secondSeconds x}, factorValue fs x
  afterIntegral : ∀ (r : Region) (fs : List Form), r.verified = true →
    (AffineEventIntegral.strictPlan r c.lag.reverse).valid = true →
    ((AffineEventIntegral.strictPlan r c.lag.reverse).evaluate r fs (some (r.integral fs)) : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows ∩ {x | c.secondSeconds x < c.firstSeconds x}, factorValue fs x
  tieIntegral : ∀ (r : Region) (fs : List Form), r.verified = true →
    (AffineEventIntegral.tieMass c.lag (r.integral fs) : ℝ) =
      ∫ x in AffineRegionBounds.domain r.rows ∩ {x | c.firstSeconds x = c.secondSeconds x}, factorValue fs x

theorem clock_meaning (c : Clock) : Meaning c := by
  have seconds (x : Fin 2 → ℝ) : 31557600 * c.lag.realValue x = c.secondSeconds x - c.firstSeconds x :=
    CoupledStratigraphicPosterior.original_lag_seconds c.index c.first c.second x
  have before (x : Fin 2 → ℝ) : 0 < c.lag.realValue x ↔ c.firstSeconds x < c.secondSeconds x :=
    CoupledStratigraphicPosterior.first_before_iff c.index c.first c.second x
  have after (x : Fin 2 → ℝ) : 0 < c.lag.reverse.realValue x ↔ c.secondSeconds x < c.firstSeconds x := by
    rw [AffineRegionBounds.reverse_value]
    constructor <;> intro h <;> linarith only [seconds x,h]
  have tie (x : Fin 2 → ℝ) : c.lag.realValue x = 0 ↔ c.firstSeconds x = c.secondSeconds x :=
    CoupledStratigraphicPosterior.tie_iff c.index c.first c.second x
  refine ⟨seconds,before,after,tie,?_,?_,?_⟩
  · intro r fs base valid
    have domain : AffineEventIntegral.strictDomain r c.lag =
        AffineRegionBounds.domain r.rows ∩ {x | c.firstSeconds x < c.secondSeconds x} := by
      ext x
      exact and_congr_right fun _ => before x
    rw [AffineEventIntegral.strict_integral r _ fs _ (fun _ h => (Option.some.inj h).symm) base valid,domain]
  · intro r fs base valid
    have domain : AffineEventIntegral.strictDomain r c.lag.reverse =
        AffineRegionBounds.domain r.rows ∩ {x | c.secondSeconds x < c.firstSeconds x} := by
      ext x
      exact and_congr_right fun _ => after x
    rw [AffineEventIntegral.strict_integral r _ fs _ (fun _ h => (Option.some.inj h).symm) base valid,domain]
  · intro r fs base
    have line : AffineRegionBounds.line c.lag = {x | c.firstSeconds x = c.secondSeconds x} := by
      ext x
      exact tie x
    rw [AffineEventIntegral.tie_integral r _ fs base,line]

#print axioms original_events
#print axioms clock_meaning
end SciCert.UQ.StratigraphicPosteriorClock
