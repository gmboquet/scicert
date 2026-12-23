import SciCert.UQ.CoupledPosteriorPredictive

/-! Original instrument registrations for a prospective measurement. -/
namespace SciCert.UQ.CoupledPlannedOriginals

open SciCert.Wire SciCert.Wire.Fields SciCert.Scientific
open CoupledPosteriorPredictive (Registration)
open CoupledHistoryOriginals (World)
open ProxyCalibrationOriginals (PlannedInstrument readPlannedInstrument)

private def acceptsChart (q : Registration) (d : PlannedInstrument) : Option Unit := do
  literal? q.channel (← field? d.fields "channel")
  let chart ← MeasureSource.unit? 256 q.chart
  guard (d.unit.type = chart.type)

/-- The scale is read from the planned instrument in its original unit. -/
def designWidth (q : Registration) (doc : Value) : Option ℚ := do
  let d ← readPlannedInstrument doc
  let _ ← acceptsChart q d
  return d.width

private def «matches» (docs : String → Option Value) (q : Registration) : Bool :=
  ((docs q.source).bind (designWidth q)).isSome

private def decode (request wrapper model : Value) : Option (List Registration) := do
  let entries ← CoupledPosteriorOriginals.plannedReadings? request
  let .object fs := request | none
  let .string fmt ← field? fs "format" | none
  if fmt = CoupledPosteriorOriginals.plannedComparisonFormat then
    let _ ← CoupledPosteriorOriginals.comparisonRegistration request model
    pure ()
  entries.mapM fun row => do
    let f ← object? ["channel","unit","lower","upper"] row
    CoupledPosteriorPredictive.readInstrument f wrapper model

def registration (request wrapper model : Value) (docs : String → Option Value) :
    Option (List Registration) := do
  let qs ← decode request wrapper model
  if qs.all («matches» docs) then some qs else none

theorem registration_designs {request wrapper model docs qs}
    (ok : registration request wrapper model docs = some qs) (q : Registration) (used : q ∈ qs) :
    ∃ doc d, docs q.source = some doc ∧ readPlannedInstrument doc = some d ∧
      designWidth q doc = some d.width ∧ 0 < d.width := by
  unfold registration at ok
  obtain ⟨entries,_,finish⟩ := Option.bind_eq_some_iff.mp ok
  split at finish
  · rename_i accepted
    cases Option.some.inj finish
    have good := List.all_eq_true.mp accepted q used
    cases h : docs q.source with
    | none => simp [«matches»,h] at good
    | some doc =>
      cases width : designWidth q doc with
      | none => simp [«matches»,h,width] at good
      | some v =>
        have source := width
        unfold designWidth at source
        obtain ⟨d,raw,more⟩ := Option.bind_eq_some_iff.mp source
        obtain ⟨_,_,equal⟩ := Option.bind_eq_some_iff.mp more
        have same : d.width = v := Option.some.inj equal
        exact ⟨doc,d,rfl,raw,by simpa only [same] using width,d.positive⟩
  · contradiction

/-- Each selected sensor occurs exactly once as a design. All remaining
sources are point observations. The design envelope covers its whole graph. -/
def plannedRolesOK {n : Nat} (w : World n) (qs : List Registration) : Bool :=
  let names := qs.map Registration.channel
  (qs.all fun q => ((w.channels.filter fun c => c.name == q.channel).map
    (fun c => c.calibration.isPlanned)) == [true]) &&
  (w.channels.all fun c =>
    (c.calibration.reportedInterval.isNone && (c.calibration.isPlanned == names.contains c.name)) &&
      (!c.calibration.isPlanned || c.calibration.designSupportOK))

theorem planned_roles {n : Nat} (w : World n) (qs : List Registration)
    (ok : plannedRolesOK w qs = true) :
    (∀ q ∈ qs, ((w.channels.filter fun c => c.name == q.channel).map
      (fun c => c.calibration.isPlanned)) = [true]) ∧
    (∀ c ∈ w.channels, c.calibration.reportedInterval = none ∧
      c.calibration.isPlanned = (qs.map Registration.channel).contains c.name ∧
      (c.calibration.isPlanned = true → c.calibration.designSupportOK = true)) := by
  simp only [plannedRolesOK,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  refine ⟨ok.1,?_⟩
  intro c member
  obtain ⟨⟨point,role⟩,support⟩ := ok.2 c member
  refine ⟨by simpa using point,role,?_⟩
  intro h
  simpa [h] using support

def reconstructWorld (wrapper model law request : Value) (curves readings : List (String × Value))
    (wrapperPin physicalPin lawPin targetId world : String) (axes constraints channels : List String) :
    Option (World axes.length) := do
  let qs ← registration request wrapper model (fun pin => readings.lookup pin)
  let mesh ← CoupledPosteriorOriginals.meshRequest? request
  let w ← CoupledHistoryOriginals.reconstructWithInstrumentRoles (qs.map Registration.channel) []
    wrapper model law mesh curves readings wrapperPin physicalPin lawPin targetId world axes constraints channels
  if plannedRolesOK w qs then some w else none

theorem reconstructed_roles {wrapper model law request curves readings wrapperPin physicalPin lawPin
    targetId world axes constraints channels w}
    (source : reconstructWorld wrapper model law request curves readings wrapperPin physicalPin lawPin
      targetId world axes constraints channels = some w) :
    ∃ qs, registration request wrapper model (fun pin => readings.lookup pin) = some qs ∧
      plannedRolesOK w qs = true := by
  unfold reconstructWorld at source
  obtain ⟨qs,registered,more⟩ := Option.bind_eq_some_iff.mp source
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨recovered,_,finish⟩ := Option.bind_eq_some_iff.mp more
  split at finish
  · rename_i accepted
    cases Option.some.inj finish
    exact ⟨qs,registered,accepted⟩
  · contradiction

#print axioms registration_designs
#print axioms planned_roles
#print axioms reconstructed_roles
end SciCert.UQ.CoupledPlannedOriginals
