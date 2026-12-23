import SciCert.UQ.CalibrationChronologySources
import SciCert.UQ.CoupledChronologyJointPredictiveMeasure
import SciCert.UQ.CoupledJointPredictionWitness

/-! The fitted target, temporal order and joint rectangle use the same
conditional window measure and fitted likelihood in every original cell. -/
namespace SciCert.UQ.CalibrationChronologyJointSources

open CalibrationChronologyCells (Cell)
open CalibrationChronologyMixture (Row Roster Mass Masses band RowBounds)
open CalibrationChronologySources (canonicalForecast named_second_clock physicalMass)
open CalibratedPosteriorBounds (MassBound)
open CalibratedForecastInstruments (Instrument)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledChronologyPrior (Component component conditionalPrior)
open CoupledChronologyJointPredictiveMeasure
  (InstrumentsOK ComponentSound component? component_sound rectangleMass)
open CoupledJointPredictionLaw (Coupling)

structure Inputs (n : Nat) where
  fit : CalibrationChronologyCells.Inputs n
  rectangle : List Instrument

private def fitOnly (out : Cell) : Cell := {out with future := none}

private def Inputs.originalComponent {n} (x : Inputs n) : Option Component :=
  component x.fit.world x.fit.held x.fit.event x.fit.first x.fit.second x.fit.window

def Inputs.checked {n} (x : Inputs n) (out : Cell) : Bool :=
  (decide (x.fit.forecast = none ∧ InstrumentsOK x.fit.world x.fit.held x.rectangle ∧
    out.future.map (·.evidence) = out.fitted.map (·.evidence)) && x.fit.checked (fitOnly out)) &&
  match x.originalComponent with
  | none => false
  | some c => decide (component? x.fit.world x.fit.held x.fit.first x.fit.second c 0 x.rectangle = some out.future)

noncomputable section

def Inputs.Sound {n} (x : Inputs n) (out : Cell) : Prop :=
  x.fit.forecast = none ∧ InstrumentsOK x.fit.world x.fit.held x.rectangle ∧
  x.fit.Sound (fitOnly out) ∧
  out.future.map (·.evidence) = out.fitted.map (·.evidence) ∧
  ∃ c a b, c.band = x.fit.window ∧ NamedClocks x.fit.world x.fit.first x.fit.second a b ∧
    ∀ (m : ForecastModel x.fit.world x.fit.held) (j : Coupling x.rectangle m.calibrated),
      ComponentSound m j a b c 0 out.future

theorem Inputs.certify {n} (x : Inputs n) (dim : n = 1 ∨ n = 2) (out : Cell)
    (checked : x.checked out = true) : x.Sound out := by
  unfold Inputs.checked at checked
  have ready := Bool.and_eq_true_iff.mp checked
  have fit := Bool.and_eq_true_iff.mp ready.1
  have adopted : x.fit.forecast = none ∧ InstrumentsOK x.fit.world x.fit.held x.rectangle ∧
      out.future.map (·.evidence) = out.fitted.map (·.evidence) := of_decide_eq_true fit.1
  obtain ⟨absent,instruments,sameEvidence⟩ := adopted
  have old := x.fit.certify dim (fitOnly out) fit.2
  have geometry := old
  obtain ⟨w,c,a,b,world,calculated,window,_,_,named,_⟩ := geometry
  cases Option.some.inj world
  have run : component? x.fit.world x.fit.held x.fit.first x.fit.second c 0 x.rectangle = some out.future := by
    have accepted := ready.2
    change (match x.originalComponent with
      | none => false
      | some original => decide (component? x.fit.world x.fit.held x.fit.first x.fit.second
          original 0 x.rectangle = some out.future)) = true at accepted
    simpa [Inputs.originalComponent,calculated] using accepted
  exact ⟨absent,instruments,old,sameEvidence,c,a,b,window,named,fun m j =>
    component_sound dim x.fit.first x.fit.second c 0 m j a b named run⟩

def rectangleMasses {n} (x : Inputs n) (out : Cell) (a b : Clock)
    (m : ForecastModel x.fit.world x.fit.held) (j : Coupling x.rectangle m.calibrated) : Mass → ℝ
  | .future => rectangleMass m j (conditionalPrior x.fit.world a b x.fit.window) true
  | .futureComplement => rectangleMass m j (conditionalPrior x.fit.world a b x.fit.window) false
  | field => physicalMass x.fit (fitOnly out) a b m field

def Realizes {n} (x : Inputs n) (out : Cell) (mass : Mass → ℝ) : Prop :=
  ∃ (a b : Clock) (m : ForecastModel x.fit.world x.fit.held) (j : Coupling x.rectangle m.calibrated),
    NamedClocks x.fit.world x.fit.first x.fit.second a b ∧
    CoupledPosteriorCanonical.IsCanonical x.fit.world x.fit.held m.toWorldModel ∧
    mass = rectangleMasses x out a b m j

theorem canonical_original {n} (x : Inputs n) (out : Cell) (dim : n = 1 ∨ n = 2)
    (certified : x.Sound out) : ∃ mass, Realizes x out mass := by
  obtain ⟨_,instruments,fit,_,_⟩ := certified
  obtain ⟨w,c,a,b,world,_,_,_,_,named,_,held,ready,_,_,_,_⟩ := fit
  cases Option.some.inj world
  let m := canonicalForecast x.fit dim held ready
  obtain ⟨_,_,distinct,registered,_⟩ := instruments
  let j := CoupledJointPredictionWitness.commonNoiseCoupling x.rectangle m.calibrated
    (fun q used => (registered q used).2.1.1) distinct
    (fun q used => m.withheldMeasurable q.name (registered q used).1)
  exact ⟨rectangleMasses x out a b m j,a,b,m,j,named,
    ⟨fun _ => rfl,fun c member => CoupledPosteriorCanonical.named_input ready c member⟩,rfl⟩

theorem original_bounds {n} (x : Inputs n) (r : Row) (roster : Roster)
    (certified : x.Sound r.2) (ordered : x.fit.ordered = roster.ordered)
    (mass : Mass → ℝ) (realized : Realizes x r.2 mass) :
    (∀ k, MassBound (band r k) (mass k)) ∧
    mass .evidence = mass .event + mass .complement ∧
    (roster.predictive = true → mass .evidence = mass .future + mass .futureComplement) ∧
    (roster.ordered = true → ∀ d, mass .evidence = mass (.order d) + mass (.orderComplement d)) := by
  obtain ⟨absent,_,fit,evidenceLink,c,a,b,window,named,rectangle⟩ := certified
  obtain ⟨a',b',m,j,clock,canonical,rfl⟩ := realized
  obtain ⟨sameA,sameB⟩ := named_second_clock named clock
  subst a'
  subst b'
  let plain : Row := (r.1,fitOnly r.2)
  let fittedRoster : Roster := {roster with predictive := false}
  have underlying : CalibrationChronologySources.Realizes x.fit plain.2
      (physicalMass x.fit plain.2 a b m) := ⟨a,b,m,named,canonical,rfl⟩
  obtain ⟨bounds,partition,_,orderSplit⟩ :=
    CalibrationChronologySources.original_bounds x.fit plain fittedRoster fit
      (by simp [fittedRoster,absent]) ordered _ underlying
  have joint := rectangle m j
  refine ⟨?_,partition,fun _ => ?_,orderSplit⟩
  · intro k
    cases k with
    | future => simpa [band,rectangleMasses,window,CoupledChronologyPredictiveMeasure.zero] using joint.event
    | futureComplement => simpa [band,rectangleMasses,window,CoupledChronologyPredictiveMeasure.zero] using joint.complement
    | evidence => exact bounds .evidence
    | event => exact bounds .event
    | complement => exact bounds .complement
    | order d => exact bounds (.order d)
    | orderComplement d => exact bounds (.orderComplement d)
  · cases fitted : r.2.fitted with
    | some report =>
      simpa [rectangleMasses,physicalMass,fitOnly,fitted,window] using joint.partition
    | none =>
      have noFuture : r.2.future = none := by
        cases fresh : r.2.future <;> simp [fresh,fitted] at evidenceLink ⊢
      have zero {v : ℝ} (h : MassBound (0,0) v) : v = 0 := by
        have low := h.lower
        have high := h.upper
        norm_num at low high
        exact le_antisymm high low
      have hit := zero (by simpa [noFuture,CoupledChronologyPredictiveMeasure.zero] using joint.event)
      have miss := zero (by simpa [noFuture,CoupledChronologyPredictiveMeasure.zero] using joint.complement)
      rw [window] at hit miss
      simp [rectangleMasses,physicalMass,fitOnly,fitted,hit,miss]

def Represents {n} (lookup : Row → Option (Inputs n)) (rows : List Row) (mass : Masses) : Prop :=
  ∀ r ∈ rows, ∃ x, lookup r = some x ∧ Realizes x r.2 (mass r)

theorem all_original {n} (lookup : Row → Option (Inputs n)) (rows : List Row) (dim : n = 1 ∨ n = 2)
    (source : ∀ r ∈ rows, ∃ x, lookup r = some x ∧ x.Sound r.2) :
    ∃ mass, Represents lookup rows mass := by
  classical
  have perRow : ∀ r ∈ rows, ∃ v x, lookup r = some x ∧ Realizes x r.2 v := by
    intro r member
    obtain ⟨x,found,solid⟩ := source r member
    obtain ⟨v,realized⟩ := canonical_original x r.2 dim solid
    exact ⟨v,x,found,realized⟩
  let mass : Masses := fun r => if member : r ∈ rows then Classical.choose (perRow r member) else fun _ => 0
  refine ⟨mass,?_⟩
  intro r member
  simpa [mass,member] using Classical.choose_spec (perRow r member)

theorem row_bounds {n} (lookup : Row → Option (Inputs n)) (roster : Roster) (rows : List Row)
    (source : ∀ r ∈ rows, ∃ x, lookup r = some x ∧ x.Sound r.2 ∧ x.fit.ordered = roster.ordered)
    (mass : Masses) (represents : Represents lookup rows mass) : RowBounds roster rows mass := by
  intro r member
  obtain ⟨x,found,certified,order⟩ := source r member
  obtain ⟨other,linked,realized⟩ := represents r member
  rw [found] at linked
  cases Option.some.inj linked
  exact original_bounds x r roster certified order (mass r) realized

#print axioms Inputs.certify
#print axioms all_original
#print axioms row_bounds
end
end SciCert.UQ.CalibrationChronologyJointSources
