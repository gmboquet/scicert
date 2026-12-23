import SciCert.UQ.CoupledStratigraphicOriginals
import SciCert.UQ.CoupledPosteriorOriginals
import SciCert.UQ.StratigraphicPosteriorOriginals

/-! A named archive and its original coupled flow define likelihoods on the
same dated polygons before and after the selected held-out controls. Sampling
uncertainty and numerical flow error retain distinct physical origins. -/
namespace SciCert.UQ.CoupledStratigraphicPosterior

open SciCert.Wire SciCert.Statistics
open AffineMeasurementOriginals (Fields)
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open CalibratedPolygonPosterior (PreparedCurve branchOutput)
open CoupledHistoryOriginals (World Channel signal)
open StratigraphicPosteriorOriginals (Request Split PhysicalWorld ArchiveSource ArchiveIntegrals WorldIntegrals
  Reconstruction mapM_output sharedPhysicalDomain sharedPhysicalDomain_sound)

def splitOf {n : Nat} (w : World n) : Split :=
  ((w.targetProbe.solverError,w.targetProbe.chronologyError),
    (w.channels.map fun c => (c.name,(c.probe.solverError,c.probe.chronologyError))).mergeSort
      (fun a b => a.1 ≤ b.1))

def physicalWorld {n : Nat} (w : World n) (withheld : List String) : PhysicalWorld :=
  let channels := w.channels.map fun c => CoupledPosteriorOriginals.sensorOf c (!(withheld.contains c.name))
  ⟨CalibratedPosteriorSensors.response w.target,channels,w.zeroDefect,some (splitOf w)⟩

def archiveRecord (archive : CoupledStratigraphicOriginals.Archive) (withheld : List String)
    (base : Region) : ArchiveSource :=
  ⟨archive.name,archive.binding,archive.cells,archive.events,base,
    archive.worlds.map (fun (name,w) => (name,physicalWorld w withheld))⟩

def archiveSource (archive : CoupledStratigraphicOriginals.Archive) (withheld : List String) :
    Option ArchiveSource := do
  let base ← sharedPhysicalDomain archive.worlds (fun w => CalibratedPosteriorStudy.physicalDomain w.2.box w.2.restrictions)
  return archiveRecord archive withheld base

theorem archiveSource_original {archive : CoupledStratigraphicOriginals.Archive} {withheld src}
    (completed : archiveSource archive withheld = some src) :
    src = archiveRecord archive withheld src.base ∧
      ∀ row ∈ archive.worlds, CalibratedPosteriorStudy.physicalDomain row.2.box row.2.restrictions = some src.base := by
  unfold archiveSource at completed
  obtain ⟨base,checked,same⟩ := Option.bind_eq_some_iff.mp completed
  cases Option.some.inj same
  exact ⟨rfl,sharedPhysicalDomain_sound checked⟩

private def recoverInputs (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option (Request × CoupledStratigraphicOriginals.Reconstruction) := do
  let q ← StratigraphicPosteriorOriginals.readRequest request true
  guard (q.admitsRelease released)
  let decoded ← CoupledStratigraphicOriginals.reconstructValues q.setRequest chronology dating physics chronologyPin supports released
  return (q,decoded)

def recoverFlow (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) :
    Option CoupledStratigraphicOriginals.Reconstruction :=
  (recoverInputs request chronology dating physics chronologyPin supports released).map Prod.snd

def integrateFlow (q : Request) (flow : CoupledStratigraphicOriginals.Reconstruction) : Option Reconstruction := do
  let sources ← flow.archives.mapM fun a => archiveSource a q.withheld
  StratigraphicPosteriorOriginals.integrateStudy q sources (!flow.heldout.isEmpty)

def reconstructValues (request chronology : Value) (dating physics : Fields) (chronologyPin : String)
    (supports : List (String × String)) (released : Option (String × String)) : Option Reconstruction := do
  let (q,flow) ← recoverInputs request chronology dating physics chronologyPin supports released
  integrateFlow q flow

theorem original_flow_integrals {request chronology dating physics pin supports released result}
    (stored : reconstructValues request chronology dating physics pin supports released = some result) :
    ∃ q flow, StratigraphicPosteriorOriginals.readRequest request true = some q ∧
      CoupledStratigraphicOriginals.reconstructValues q.setRequest chronology dating physics pin supports released = some flow ∧
      recoverFlow request chronology dating physics pin supports released = some flow ∧
      integrateFlow q flow = some result := by
  unfold reconstructValues at stored
  obtain ⟨⟨q,flow⟩,opened,integrated⟩ := Option.bind_eq_some_iff.mp stored
  have retained : recoverFlow request chronology dating physics pin supports released = some flow := by
    simp [recoverFlow,opened]
  unfold recoverInputs at opened
  obtain ⟨read,adopted,checked⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨_,_,decoded⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨worlds,recovered,built⟩ := Option.bind_eq_some_iff.mp decoded
  have same : (read,worlds) = (q,flow) := Option.some.inj built
  obtain ⟨requestEq,worldsEq⟩ := Prod.mk.inj same
  subst read
  subst worlds
  exact ⟨q,flow,adopted,recovered,retained,integrated⟩

theorem reconstructValues_sources {request chronology dating physics pin supports released result}
    (stored : reconstructValues request chronology dating physics pin supports released = some result) :
    ∀ a ∈ result.archives, a.SourceSound := by
  obtain ⟨q, flow, _, _, _, run⟩ := original_flow_integrals stored
  unfold integrateFlow at run
  obtain ⟨sources, _, integrated⟩ := Option.bind_eq_some_iff.mp run
  exact StratigraphicPosteriorOriginals.integrateStudy_sources q sources (!flow.heldout.isEmpty) integrated

/-- Each numerical row retains its original joint-world identifier, registered
sensor roster, dated cells, and constrained physical prior. -/
def OriginalRoster (s : Reconstruction) (flow : CoupledStratigraphicOriginals.Reconstruction)
    (q : Request) : Prop :=
  s.withheld = q.withheld.mergeSort (fun a b => a ≤ b) ∧
    ∀ a ∈ s.archives, ∃ original ∈ flow.archives,
      a.Original (archiveRecord original q.withheld a.inputs.prior) q.event q.order (!flow.heldout.isEmpty) ∧
      ∀ w ∈ a.worlds, ∃ row ∈ original.worlds,
        w.Original (row.1,physicalWorld row.2 q.withheld) ∧
          CalibratedPosteriorStudy.physicalDomain row.2.box row.2.restrictions = some a.inputs.prior

theorem integrateFlow_roster {q : Request} {flow : CoupledStratigraphicOriginals.Reconstruction}
    {s : Reconstruction} (computed : integrateFlow q flow = some s) : OriginalRoster s flow q := by
  unfold integrateFlow at computed
  obtain ⟨sources,decoded,replayed⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨withheld,archived⟩ := StratigraphicPosteriorOriginals.integrateStudy_origins q sources
    (!flow.heldout.isEmpty) replayed
  refine ⟨withheld,?_⟩
  intro a used
  obtain ⟨src,recorded,origin⟩ := archived a used
  obtain ⟨original,present,prepared⟩ := mapM_output _ flow.archives decoded recorded
  obtain ⟨same,commonPrior⟩ := archiveSource_original prepared
  have base : a.inputs.prior = src.base := congrArg StratigraphicPosteriorOriginals.ArchivePhaseInputs.prior origin.inputs
  refine ⟨original,present,?_,?_⟩
  · simpa only [base, ← same] using origin
  · intro w registered
    obtain ⟨entry,sourceWorld,retained⟩ := origin.worlds w registered
    rw [same] at sourceWorld
    obtain ⟨row,inOriginal,rfl⟩ := List.mem_map.mp sourceWorld
    exact ⟨row,inOriginal,retained,by simpa only [base] using commonPrior row inOriginal⟩

theorem reconstructed_roster {request chronology dating physics pin supports released result flow}
    (stored : reconstructValues request chronology dating physics pin supports released = some result)
    (opened : recoverFlow request chronology dating physics pin supports released = some flow) :
    ∃ q, StratigraphicPosteriorOriginals.readRequest request true = some q ∧ OriginalRoster result flow q := by
  obtain ⟨q,decoded,read,_,recovered,computed⟩ := original_flow_integrals stored
  have same := Option.some.inj (recovered.symm.trans opened)
  subst decoded
  exact ⟨q,read,integrateFlow_roster computed⟩

private theorem physical_coordinates (r : ContinuousForwardOriginals.Response) (x : Fin 2 → ℝ) :
    (CalibratedPosteriorSensors.form r).realValue x = AffineProjection.value 2 r.base r.coefficients x := by
  simp only [CalibratedPosteriorSensors.form,Form.realValue,AffineProjection.value,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  ring

theorem original_target_error (w : World 2) (x : Fin 2 → ℝ) (Y : ℝ → Fin w.states.length → ℝ)
    (inBox : ContinuousForwardOriginals.InBox w.box x) (physical : w.law.Physical w.h w.steps x Y)
    (d : ℝ) (hd : |d| ≤ (w.targetProbe.structural : ℝ)) :
    |signal w.targetProbe x Y d - (CalibratedPosteriorSensors.form w.target).realValue x| ≤
      ((w.targetProbe.solverError+w.targetProbe.chronologyError+w.targetProbe.structural : ℚ) : ℝ) := by
  rw [physical_coordinates]
  exact CoupledHistoryOriginals.probe_enclosed w.targetProbe x Y inBox physical d hd

theorem original_sensor_error {m : Nat} {law : CoupledHistoryFlow.Law 2 m} {box start h steps region fitted}
    (c : Channel law box start h steps) (p : PreparedCurve region (CoupledPosteriorOriginals.sensorOf c fitted))
    (x : Fin 2 → ℝ) (Y : ℝ → Fin m → ℝ) (hr : x ∈ AffineRegionBounds.domain region.rows)
    (hz : ContinuousForwardOriginals.InBox box x) (flow : law.Physical h steps x Y)
    (s t : ProxyCalibration.Segment) (nominalBranch : s ∈ p.branches) (actualBranch : t ∈ c.calibration.segments)
    (nominalPosition : ProxyCalibration.inside (s.x0,s.x1) ((CalibratedPosteriorSensors.form c.response).realValue x))
    (d v : ℝ) (hd : |d| ≤ (c.probe.structural : ℝ))
    (actualPosition : ProxyCalibration.inside (t.x0,t.x1) (signal c.probe x Y d))
    (calibrated : |v - t.value (signal c.probe x Y d)| ≤ (c.calibration.discrepancy : ℝ)) :
    |v - (branchOutput (CalibratedPosteriorSensors.form c.response) s).realValue x| ≤ (p.radius : ℝ) :=
  CoupledPosteriorOriginals.original_sensor_error c p x x Y hr hz flow (physical_coordinates c.response x)
    s t nominalBranch actualBranch nominalPosition d v hd actualPosition calibrated

theorem original_sensor_split {n m law box start h steps region fitted}
    (c : @Channel n m law box start h steps) (p : PreparedCurve region (CoupledPosteriorOriginals.sensorOf c fitted)) :
    p.errors.reduction = p.errors.slope*c.probe.solverError + p.errors.slope*c.probe.chronologyError := by
  change p.errors.slope*(c.probe.solverError+c.probe.chronologyError) = _
  ring

theorem original_flow_exists {n} (w : World n) (x : Fin n → ℝ) (inBox : ContinuousForwardOriginals.InBox w.box x)
    (zero : w.zeroDefect = true) : ∃ Y, w.law.Physical w.h w.steps x Y := by
  apply w.law.exact_trajectory w.box w.h w.steps x inBox w.positiveStep
  intro k hk
  exact beq_iff_eq.mp (List.all_eq_true.mp zero k (List.mem_range.mpr hk))

export StratigraphicPosteriorOriginals (eventSeconds original_lag_seconds first_before_iff tie_iff)

#print axioms original_flow_integrals
#print axioms reconstructValues_sources
#print axioms reconstructed_roster
#print axioms original_target_error
#print axioms original_sensor_error
#print axioms original_sensor_split
#print axioms original_flow_exists
#print axioms original_lag_seconds
#print axioms first_before_iff
#print axioms tie_iff
end SciCert.UQ.CoupledStratigraphicPosterior
