import SciCert.UQ.CalibrationChronologySources
import SciCert.UQ.CalibrationChronologyOriginals
import SciCert.UQ.CoupledPosteriorRefinement

/-! Compare normalized window integrals only after identifying their original
canonical physical law, instrument curves, dated support and likelihood. -/
namespace SciCert.UQ.CalibrationChronologyRefinement

open SciCert.Statistics SciCert.Wire SciCert.Wire.Fields MeasureTheory Set
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (MassBound meetBand)
open CalibratedPosteriorMeasure (fittedReadings registeredLikelihood_from_readings)
open CalibrationChronologyCells (Cell Inputs)
open CalibrationChronologyMixture (Mass Row Roster band RowBounds)
open CalibrationChronologySources (physicalMass Realizes canonicalForecast)
open CoupledHistoryOriginals (World)
open CoupledHistoryFlow (Law Input)
open CoupledPosteriorMeasure (registeredSensors physicalLikelihood)
open CoupledPosteriorRefinement (clockForms? clockForms_eq)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledChronologyPrior (conditionalPrior)
open CoupledLagWindowMeasure (targetSet)

def requests (value : Value) (protocol target : String) : Option (Value × Value) := do
  let .object raw := value | none
  let optional := ["future_reading","report_temporal_order","prior_family","probability_range_query"].filter
    (fun key => (raw.lookup key).isSome)
  let fields ← object? (["format","protocol_digest","target_id","coarse_steps","fine_steps","law","joint_priors","event",
    "withheld_channels","chronology"] ++ optional) value
  literal? "scicert-coupled-calibration-mixture-posterior-request/5" (← field? fields "format")
  literal? protocol (← field? fields "protocol_digest")
  literal? target (← field? fields "target_id")
  let coarse ← natural? 4096 (← field? fields "coarse_steps")
  let fine ← natural? 4096 (← field? fields "fine_steps")
  guard (0 < coarse ∧ coarse < fine ∧ fine % coarse = 0)
  let kept := fields.filter (fun (key,_) => key != "format" && key != "coarse_steps" && key != "fine_steps")
  let child (steps : Nat) := CalibrationChronologyOriginals.orderedValue 12 (.object
    (("format",.string "scicert-coupled-calibration-mixture-posterior-request/4") ::
      ("steps",.integer (Int.ofNat steps)) :: kept))
  return (child coarse,child fine)

structure PhysicalState (n d : Nat) where
  start : ℚ
  law : Law n d
  target : Input d
  instruments : List (String × (Input d × List Band))
  deriving DecidableEq

abbrev State (n : Nat) := Σ d, PhysicalState n d

def state {n} (w : World n) : State n :=
  ⟨w.states.length,⟨w.start,w.law,w.targetProbe.input,
    w.channels.map (fun c => (c.name,c.probe.input,c.calibration.knots))⟩⟩

def aligned {n} (a b : Inputs n) (left right : Cell) : Bool :=
  decide (state a.world = state b.world ∧ a.world.prior = b.world.prior ∧
    fittedReadings (registeredSensors a.world a.held) = fittedReadings (registeredSensors b.world b.held) ∧
    a.held = b.held ∧ a.event = b.event ∧ a.first = b.first ∧ a.second = b.second ∧ a.window = b.window ∧
    clockForms? a.world a.first a.second = clockForms? b.world b.first b.second ∧
    a.forecast = b.forecast ∧ a.ordered = b.ordered ∧ left.volume = right.volume ∧
    left.fitted.isNone = right.fitted.isNone)

noncomputable section

private def target {n} (s : State n) (event : Band) : Set (Fin n → ℝ) :=
  {z | ProxyCalibration.inside event (CoupledCalibrationSensitivity.signal s.2.target s.2.start z (s.2.law.trajectory z) 0)}

private def calibrated {n} (s : State n) (name : String) (z : Fin n → ℝ) : ℝ :=
  match s.2.instruments.find? (fun c => c.1 == name) with
  | none => 0
  | some (_,p,knots) => CoupledPosteriorCanonical.transfer knots
      (CoupledCalibrationSensitivity.signal p s.2.start z (s.2.law.trajectory z) 0)

private theorem find_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    (xs.map f).find? p = (xs.find? (fun x => p (f x))).map f := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    by_cases yes : p (f head) = true <;> simp [List.find?,yes,ih]

private theorem calibrated_state {n} (w : World n) (name : String) (z : Fin n → ℝ) :
    calibrated (state w) name z = CoupledPosteriorCanonical.byName w name z := by
  unfold calibrated state CoupledPosteriorCanonical.byName
  simp only [find_map]
  cases w.channels.find? (fun c => c.name == name) <;> rfl

/-- A single sequence of canonical masses realizes the two checked cells. -/
theorem common_masses {n} {a b : Inputs n} {left right : Cell} (hn : n = 1 ∨ n = 2)
    (coarse : a.Sound left) (fine : b.Sound right) (same : aligned a b left right = true) :
    ∃ values, Realizes a left values ∧ Realizes b right values := by
  obtain ⟨states,priors,readings,_,event,_,_,window,clocks,forecast,ordered,_,null⟩ := of_decide_eq_true same
  obtain ⟨first,second,heldA,readyA,namedA,coarseMass⟩ :=
    CalibrationChronologySources.canonical_original_model a hn left coarse
  obtain ⟨firstB,secondB,heldB,readyB,namedB,fineMass⟩ :=
    CalibrationChronologySources.canonical_original_model b hn right fine
  have clockEqual := Option.some.inj ((clockForms_eq.mpr namedA).symm.trans (clocks.trans (clockForms_eq.mpr namedB)))
  obtain ⟨sameFirst,sameSecond⟩ := Prod.mk.inj clockEqual
  subst firstB
  subst secondB
  let ma := canonicalForecast a hn heldA readyA
  let mb := canonicalForecast b hn heldB readyB
  have curve : ma.calibrated = mb.calibrated := by
    funext name z
    change CoupledPosteriorCanonical.byName a.world name z = CoupledPosteriorCanonical.byName b.world name z
    rw [← calibrated_state a.world,← calibrated_state b.world,states]
  have likelihood : physicalLikelihood ma.toWorldModel = physicalLikelihood mb.toWorldModel := by
    funext z
    unfold physicalLikelihood
    simp only [registeredLikelihood_from_readings,readings]
    change CalibratedPosteriorMeasure.fittedLikelihood _ ma.calibrated z =
      CalibratedPosteriorMeasure.fittedLikelihood _ mb.calibrated z
    rw [curve]
  have eventSet : targetSet ma.toWorldModel a.event = targetSet mb.toWorldModel b.event := by
    change target (state a.world) a.event = target (state b.world) b.event
    rw [states,event]
  have prior : conditionalPrior a.world first second a.window = conditionalPrior b.world first second b.window := by
    simp only [conditionalPrior,CoupledPosteriorPrior.originalPrior,CoupledPosteriorPrior.originalSupport,priors,window]
  have predictive name width interval yes (μ : Measure (Fin n → ℝ)) :
      CoupledChronologyPredictiveMeasure.readingMass ma name width interval yes μ =
      CoupledChronologyPredictiveMeasure.readingMass mb name width interval yes μ := by
    simp only [CoupledChronologyPredictiveMeasure.readingMass,CoupledChronologyPredictiveMeasure.integrand,
      CoupledChronologyPredictiveMeasure.chance,curve,likelihood]
  have equal : physicalMass a left first second ma = physicalMass b right first second mb := by
    funext quantity
    cases quantity <;> simp only [physicalMass,null,prior,likelihood,eventSet,forecast,ordered,predictive]
  exact ⟨physicalMass a left first second ma,coarseMass,equal.symm ▸ fineMass⟩

end

def fields : List Mass := [.evidence,.event,.complement,.future,.futureComplement,
  .order .before,.order .after,.order .tie,.orderComplement .before,.orderComplement .after,.orderComplement .tie]

theorem field_mem (kind : Mass) : kind ∈ fields := by
  cases kind with
  | evidence => simp [fields]
  | event => simp [fields]
  | complement => simp [fields]
  | future => simp [fields]
  | futureComplement => simp [fields]
  | order d => cases d <;> simp [fields]
  | orderComplement d => cases d <;> simp [fields]

def «matches» (coarse fine output : Row) : Bool :=
  decide (coarse.1 = output.1 ∧ fine.1 = output.1 ∧ coarse.2.volume = output.2.volume ∧
    coarse.2.fitted.isNone = output.2.fitted.isNone ∧ coarse.2.future.isNone = output.2.future.isNone ∧
    coarse.2.order.isNone = output.2.order.isNone ∧
    ∀ kind ∈ fields, band output kind = meetBand (band coarse kind) (band fine kind))

theorem joined_row {n} (hn : n = 1 ∨ n = 2) {a b : Inputs n} {left right out : Row} (roster : Roster)
    (coarse : a.Sound left.2) (fine : b.Sound right.2) (same : aligned a b left.2 right.2 = true)
    (fit : «matches» left right out = true) (aForecast : a.forecast.isSome = roster.predictive)
    (bForecast : b.forecast.isSome = roster.predictive) (aOrder : a.ordered = roster.ordered)
    (bOrder : b.ordered = roster.ordered) :
    ∃ values, Realizes a left.2 values ∧ Realizes b right.2 values ∧
      (∀ kind, MassBound (band out kind) (values kind)) ∧ values .evidence = values .event + values .complement ∧
      (roster.predictive = true → values .evidence = values .future + values .futureComplement) ∧
      (roster.ordered = true → ∀ d, values .evidence = values (.order d) + values (.orderComplement d)) := by
  obtain ⟨values,realA,realB⟩ := common_masses hn coarse fine same
  obtain ⟨l,partition,forecast,orders⟩ := CalibrationChronologySources.original_bounds a left roster coarse aForecast aOrder values realA
  have r := (CalibrationChronologySources.original_bounds b right roster fine bForecast bOrder values realB).1
  have bands : ∀ kind ∈ fields, band out kind = meetBand (band left kind) (band right kind) :=
    (of_decide_eq_true fit).2.2.2.2.2.2
  refine ⟨values,realA,realB,?_,partition,forecast,orders⟩
  intro kind
  rw [bands kind (field_mem kind)]
  exact (l kind).meet (r kind)

def pick (rows : List Row) (out : Row) : Row :=
  (rows.find? (fun r => decide (r.1 = out.1))).getD out

def checked {n} (left right : Row → Option (Inputs n)) (coarse fine : List Row) (out : Row) : Bool :=
  let l := pick coarse out
  let r := pick fine out
  decide (l ∈ coarse ∧ r ∈ fine ∧ «matches» l r out = true) &&
    match left l, right r with
    | some a, some b => aligned a b l.2 r.2
    | _, _ => false

noncomputable section

def Paired {n} (left right : Row → Option (Inputs n)) (coarse fine rows : List Row)
    (measure : CalibrationChronologyMixture.Masses) : Prop :=
  ∀ out ∈ rows, ∃ a b, left (pick coarse out) = some a ∧ right (pick fine out) = some b ∧
    Realizes a (pick coarse out).2 (measure out) ∧ Realizes b (pick fine out).2 (measure out)

theorem joined {n} (hn : n = 1 ∨ n = 2) (left right : Row → Option (Inputs n))
    (roster : Roster) (coarse fine rows : List Row)
    (originalA : ∀ r ∈ coarse, ∃ a, left r = some a ∧ a.Sound r.2 ∧
      a.forecast.isSome = roster.predictive ∧ a.ordered = roster.ordered)
    (originalB : ∀ r ∈ fine, ∃ b, right r = some b ∧ b.Sound r.2 ∧
      b.forecast.isSome = roster.predictive ∧ b.ordered = roster.ordered)
    (compatible : ∀ r ∈ rows, checked left right coarse fine r = true) :
    ∃ measure, Paired left right coarse fine rows measure ∧ RowBounds roster rows measure := by
  classical
  have perRow : ∀ out ∈ rows, ∃ (values : Mass → ℝ), ∃ a b,
      left (pick coarse out) = some a ∧ right (pick fine out) = some b ∧
      Realizes a (pick coarse out).2 values ∧ Realizes b (pick fine out).2 values ∧
      (∀ kind, MassBound (band out kind) (values kind)) ∧ values .evidence = values .event + values .complement ∧
      (roster.predictive = true → values .evidence = values .future + values .futureComplement) ∧
      (roster.ordered = true → ∀ d, values .evidence = values (.order d) + values (.orderComplement d)) := by
    intro out member
    have ok := Bool.and_eq_true_iff.mp (compatible out member)
    have fits : pick coarse out ∈ coarse ∧ pick fine out ∈ fine ∧
        «matches» (pick coarse out) (pick fine out) out = true := of_decide_eq_true ok.1
    obtain ⟨a,ha,sourceA,forecastA,orderA⟩ := originalA _ fits.1
    obtain ⟨b,hb,sourceB,forecastB,orderB⟩ := originalB _ fits.2.1
    have alignment : aligned a b (pick coarse out).2 (pick fine out).2 = true := by
      simpa only [ha,hb] using ok.2
    obtain ⟨values,ra,rb,bounds⟩ := joined_row hn roster sourceA sourceB alignment fits.2.2 forecastA forecastB orderA orderB
    exact ⟨values,a,b,ha,hb,ra,rb,bounds⟩
  let measure : CalibrationChronologyMixture.Masses := fun out =>
    if member : out ∈ rows then Classical.choose (perRow out member) else fun _ => 0
  refine ⟨measure,?_,?_⟩
  · intro out member
    obtain ⟨a,b,ha,hb,ra,rb,_⟩ := Classical.choose_spec (perRow out member)
    exact ⟨a,b,ha,hb,by simpa [measure,member] using ra,by simpa [measure,member] using rb⟩
  · intro out member
    obtain ⟨_,_,_,_,_,_,bounds⟩ := Classical.choose_spec (perRow out member)
    simp only [measure,dif_pos member]
    exact bounds

end

#print axioms common_masses
#print axioms joined_row
#print axioms joined
end SciCert.UQ.CalibrationChronologyRefinement
