import SciCert.UQ.CoupledStratigraphicPosterior
import SciCert.UQ.StratigraphicPosteriorMeasure

/-! Posterior probability of an original event's calendar age. Only the
integrated event changes. The likelihood still uses the original fitted readings,
the same calibrated channels, dated cells, and uniform physical prior. -/
namespace SciCert.UQ.StratigraphicCalendarPosterior

open SciCert.Wire SciCert.Wire.Fields SciCert.Statistics
open AffineMeasurementOriginals (label?)
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open ChronologyOriginals (EventAge)
open CalibratedPolygonPosterior (Response Integrated)
open StratigraphicPosteriorOriginals (Request Reconstruction ArchiveSource WorldIntegrals ArchiveIntegrals
  WorldId integrateStudy integrateStudy_origins integrateStudy_sources mapM_output)
open StratigraphicPosteriorMixture (scenarios ScenarioReport)

abbrev Flow := CoupledStratigraphicOriginals.Reconstruction
abbrev Archive := CoupledStratigraphicOriginals.Archive

structure Window where
  event : String
  interval : Band
  includeTarget : Bool := false
  retainModes : Bool := false
  deriving DecidableEq

def readWindow (request : Value) : Option Window := do
  let .object fields := request | none
  literal? "scicert-stratigraphic-history-posterior-request/2" (← field? fields "format")
  let .object window ← field? fields "calendar_age_window" | none
  let optional := ["include_target","retain_modes"].filter (fun field => (window.lookup field).isSome)
  let q ← object? (["event","years_bp"] ++ optional) (.object window)
  let event ← label? (← field? q "event")
  let .array [a,b] ← field? q "years_bp" | none
  let lo ← rational? 96 a
  let hi ← rational? 96 b
  guard (lo ≤ hi)
  let flag (field : String) := match q.lookup field with
    | none => some false
    | some (.bool enabled) => some enabled
    | _ => none
  let includeTarget ← flag "include_target"
  let retainModes ← flag "retain_modes"
  return ⟨event,(lo,hi),includeTarget,retainModes⟩

def ageForm (i : Fin 2) (e : EventAge) : Form :=
  ⟨e.yearsBP.1, if i.val = 0 then e.yearsBP.2 else 0, if i.val = 1 then e.yearsBP.2 else 0⟩

def ageResponse (i : Fin 2) (e : EventAge) : Response := ⟨ageForm i e,0,0⟩

theorem age_value (i : Fin 2) (e : EventAge) (x : Fin 2 → ℝ) :
    (ageForm i e).realValue x = (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i := by
  fin_cases i <;> simp [ageForm,Form.realValue]

theorem window_iff (i : Fin 2) (e : EventAge) (b : Band) (x : Fin 2 → ℝ) :
    x ∈ CalibratedPosteriorMeasure.targetEvent (ageForm i e).realValue b ↔
      (b.1 : ℝ) ≤ (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ∧
      (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ≤ (b.2 : ℝ) := by
  change (b.1 : ℝ) ≤ (ageForm i e).realValue x ∧ (ageForm i e).realValue x ≤ (b.2 : ℝ) ↔ _
  rw [age_value]

theorem realized_window {a : ArchiveIntegrals} {w : WorldIntegrals} {regions : List Region}
    (m : StratigraphicPosteriorMeasure.WorldRealization a w regions) {i : Fin 2} {e : EventAge} {band : Band}
    (response : w.target = ageResponse i e) (interval : a.inputs.event = band)
    {d : Region} (used : d ∈ regions) (x : Fin 2 → ℝ) (inside : x ∈ AffineRegionBounds.domain d.rows) :
    x ∈ CalibratedPosteriorMeasure.targetEvent m.target a.inputs.event ↔
      (band.1 : ℝ) ≤ (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ∧
      (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ≤ (band.2 : ℝ) := by
  have zero : |m.target x - (ageForm i e).realValue x| ≤ 0 := by
    simpa [response,ageResponse,Response.radius] using m.within d used x inside
  have exactAge := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm zero (abs_nonneg _)))
  change ProxyCalibration.inside a.inputs.event (m.target x) ↔ _
  rw [interval,exactAge]
  exact window_iff i e band x

def ageWorld {n : Nat} (w : CoupledHistoryOriginals.World n) (withheld : List String)
    (i : Fin 2) (e : EventAge) : StratigraphicPosteriorOriginals.PhysicalWorld :=
  { CoupledStratigraphicPosterior.physicalWorld w withheld with target := ageResponse i e }

def ageRecord (a : Archive) (withheld : List String) (base : Region) (i : Fin 2) (e : EventAge) : ArchiveSource :=
  { CoupledStratigraphicPosterior.archiveRecord a withheld base with
    worlds := a.worlds.map fun row => (row.1,ageWorld row.2 withheld i e) }

def source (a : Archive) (withheld : List String) (event : String) : Option ArchiveSource := do
  let physical ← CoupledStratigraphicPosterior.archiveSource a withheld
  let e ← a.events.find? (fun r => r.location.name == event)
  if hi : a.binding.deposition.val < 2 then
    return ageRecord a withheld physical.base ⟨a.binding.deposition.val,hi⟩ e
  else none

theorem source_original {a : Archive} {withheld event out} (opened : source a withheld event = some out) :
    ∃ (physical : ArchiveSource) (i : Fin 2) (e : EventAge),
      CoupledStratigraphicPosterior.archiveSource a withheld = some physical ∧
      a.events.find? (fun r => r.location.name == event) = some e ∧
      i.val = a.binding.deposition.val ∧ out = ageRecord a withheld physical.base i e := by
  unfold source at opened
  obtain ⟨physical,bound,rest⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨e,selected,result⟩ := Option.bind_eq_some_iff.mp rest
  split at result
  · rename_i valid
    exact ⟨physical,⟨_,valid⟩,e,bound,selected,rfl,(Option.some.inj result).symm⟩
  · simp at result

def integrateFlow (q : Request) (window : Window) (flow : Flow) : Option Reconstruction := do
  let inputs ← flow.archives.mapM (fun a => source a q.withheld window.event)
  integrateStudy {q with event := window.interval, order := none} inputs (!flow.heldout.isEmpty)

def reconstruct (request : Value) (flow : Option Flow) : Option Reconstruction := do
  let q ← StratigraphicPosteriorOriginals.readRequest request true
  let window ← readWindow request
  let originals ← flow
  integrateFlow q window originals

theorem reconstructed_integrals {request flow study} (opened : reconstruct request flow = some study) :
    ∃ q window originals, StratigraphicPosteriorOriginals.readRequest request true = some q ∧
      readWindow request = some window ∧ flow = some originals ∧ integrateFlow q window originals = some study := by
  unfold reconstruct at opened
  obtain ⟨q,parsed,rest⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨window,adopted,body⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨originals,selected,result⟩ := Option.bind_eq_some_iff.mp body
  exact ⟨q,window,originals,parsed,adopted,selected,result⟩

theorem reconstructed_sources {request flow study} (opened : reconstruct request flow = some study) :
    ∀ a ∈ study.archives, a.SourceSound := by
  obtain ⟨q,window,originals,_,_,_,completed⟩ := reconstructed_integrals opened
  unfold integrateFlow at completed
  obtain ⟨inputs,_,built⟩ := Option.bind_eq_some_iff.mp completed
  exact integrateStudy_sources {q with event := window.interval, order := none} inputs (!originals.heldout.isEmpty) built

/-- The age target is reconstructed on the original deposition coordinate.
The original physical sensor registration is identical, including fitted roles,
calibration curves, and error envelopes. -/
def BoundToOriginals (request : Value) (flow : Option Flow) (study : Reconstruction) : Prop :=
  ∃ q window originals, StratigraphicPosteriorOriginals.readRequest request true = some q ∧
    readWindow request = some window ∧ flow = some originals ∧
    ∀ a ∈ study.archives, ∃ archive ∈ originals.archives, ∃ (i : Fin 2) (e : EventAge),
      archive.events.find? (fun r => r.location.name == window.event) = some e ∧
      i.val = archive.binding.deposition.val ∧
      a.Original (ageRecord archive q.withheld a.inputs.prior i e) window.interval none (!originals.heldout.isEmpty) ∧
      ∀ w ∈ a.worlds, ∃ row ∈ archive.worlds, w.name = row.1 ∧
        w.target = ageResponse i e ∧
        w.registered = (CoupledStratigraphicPosterior.physicalWorld row.2 q.withheld).registered ∧
        CalibratedPosteriorStudy.physicalDomain row.2.box row.2.restrictions = some a.inputs.prior ∧
        ∀ regions (m : StratigraphicPosteriorMeasure.WorldRealization a w regions) d, d ∈ regions →
          ∀ x ∈ AffineRegionBounds.domain d.rows,
            x ∈ CalibratedPosteriorMeasure.targetEvent m.target a.inputs.event ↔
              (window.interval.1 : ℝ) ≤ (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ∧
              (e.yearsBP.1 : ℝ) + (e.yearsBP.2 : ℝ) * x i ≤ (window.interval.2 : ℝ)

theorem reconstructed_originals {request flow study} (opened : reconstruct request flow = some study) :
    BoundToOriginals request flow study := by
  obtain ⟨q,window,originals,parsed,adopted,selected,completed⟩ := reconstructed_integrals opened
  unfold integrateFlow at completed
  obtain ⟨inputs,prepared,built⟩ := Option.bind_eq_some_iff.mp completed
  have archives := (integrateStudy_origins {q with event := window.interval, order := none}
    inputs (!originals.heldout.isEmpty) built).2
  refine ⟨q,window,originals,parsed,adopted,selected,?_⟩
  intro a used
  obtain ⟨src,recorded,origin⟩ := archives a used
  obtain ⟨original,present,checked⟩ := mapM_output _ originals.archives prepared recorded
  obtain ⟨physical,i,e,bound,event,index,same⟩ := source_original checked
  obtain ⟨_,domains⟩ := CoupledStratigraphicPosterior.archiveSource_original bound
  subst src
  have prior : a.inputs.prior = physical.base :=
    congrArg StratigraphicPosteriorOriginals.ArchivePhaseInputs.prior origin.inputs
  refine ⟨original,present,i,e,event,index,by simpa only [prior] using origin,?_⟩
  intro w registered
  obtain ⟨entry,sourceWorld,retained⟩ := origin.worlds w registered
  obtain ⟨row,sourceRow,rfl⟩ := List.mem_map.mp (show entry ∈ original.worlds.map
    (fun r => (r.1,ageWorld r.2 q.withheld i e)) from sourceWorld)
  have interval : a.inputs.event = window.interval :=
    congrArg StratigraphicPosteriorOriginals.ArchivePhaseInputs.event origin.inputs
  refine ⟨row,sourceRow,retained.1,retained.2.1,retained.2.2.1,
    by simpa only [prior] using domains row sourceRow,?_⟩
  intro regions realization d member x inside
  exact realized_window realization retained.2.1 interval member x inside

def probabilities (study : Reconstruction) (followup : Bool) : Option (List (String × Option Band)) :=
  (scenarios study followup).map fun reports =>
    reports.map fun (name,record) => (name,record.conditional.map (·.target))

def probabilityHull (study : Reconstruction) (followup : Bool) : Option (Option Band) :=
  (scenarios study followup).map (StratigraphicPosteriorReports.enclosure none)

def evidence (study : Reconstruction) (followup : Bool) : Option (List (WorldId × Band)) :=
  (study.phaseIntegrals followup).map (List.map fun (id,m) => (id,m.masses.evidence))

#print axioms age_value
#print axioms window_iff
#print axioms realized_window
#print axioms reconstructed_sources
#print axioms reconstructed_originals
end SciCert.UQ.StratigraphicCalendarPosterior
