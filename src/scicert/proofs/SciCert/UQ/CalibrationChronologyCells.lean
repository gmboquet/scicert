import SciCert.UQ.CoupledChronologyPredictiveMeasure
import SciCert.UQ.CoupledPosteriorCanonical

/-! Exact registry and integrals for a single calibration, physical world and
lag window. Fitted and forecast enclosures use the same restricted prior. -/
namespace SciCert.UQ.CalibrationChronologyCells

open MeasureTheory Set
open scoped ENNReal
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Direction MassBound scaleBand)
open CoupledHistoryOriginals (World)
open CoupledChronologyPrior (Component component conditionalBands conditionalPrior)
open CoupledChronologyPredictiveMeasure (ComponentSound)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks clockEvent)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood)
open CoupledLagWindowMeasure (Bands OrderBands lagSet targetSet readOrderBands orderTableOK)
open CoupledPosteriorPrior (originalPrior)

structure Forecast where
  channel : String
  width : ℚ
  interval : Band
  deriving DecidableEq

structure Cell where
  volume : ℚ
  fitted : Option Bands
  future : Option CalibratedPredictiveMeasure.Masses
  order : Option OrderBands
  deriving DecidableEq

private def fittedBands (c : Component) : Option Bands :=
  if 0 < c.probability then some (conditionalBands c) else none

private def lowerOK (c : Component) : Prop :=
  0 ≤ c.masses.evidence.1 ∧ 0 ≤ c.masses.event.1 ∧ 0 ≤ c.masses.complement.1

private instance (c : Component) : Decidable (lowerOK c) := by
  unfold lowerOK
  infer_instance

private def forecastOK {n} (w : World n) (held : List String) (first second : String)
    (c : Component) (q : Option Forecast) (out : Cell) : Bool :=
  match q with
  | none => decide (out.future = none)
  | some f =>
    decide (CoupledChronologyPredictiveMeasure.component? w held first second c 0 f.channel f.width f.interval =
      some out.future ∧ out.future.map (·.evidence) = out.fitted.map (·.evidence))

private def normalizeOrder (c : Component) (raw : OrderBands) : OrderBands :=
  let pair := fun direction =>
    let bands := raw.byDirection direction
    (scaleBand (1 / c.probability) bands.1,scaleBand (1 / c.probability) bands.2)
  ⟨pair .before,pair .after,pair .tie⟩

private def checkedOrder {n} (w : World n) (held : List String) (event : Band)
    (first second : String) (window : Band) (requested : Bool) (c : Component) : Option (Option OrderBands) := do
  if requested && decide (0 < c.probability) then
    let raw ← readOrderBands w held event first second window
    guard (orderTableOK w held event first second [window] [(window,raw)])
    return some (normalizeOrder c raw)
  else return none

def checked {n} (source : Option (World n)) (held : List String) (event : Band)
    (first second : String) (window : Band) (query : Option Forecast) (ordered : Bool) (out : Cell) : Bool :=
  match source with
  | none => false
  | some w =>
    match component w held event first second window with
    | none => false
    | some c =>
      CoupledPosteriorCanonical.ready w &&
        (decide ((∀ k ∈ held, k ∈ w.channels.map (·.name)) ∧ out.volume = c.probability ∧ 0 ≤ c.probability ∧ c.probability ≤ 1 ∧
          out.fitted = fittedBands c ∧ lowerOK c) && (forecastOK w held first second c query out &&
          decide (checkedOrder w held event first second window ordered c = some out.order)))

noncomputable section

/-- Positive-volume fitted integrals describe the law conditional on the original
window. A null window has no conditional result. -/
def FittedSound {n : Nat} {w : World n} {held} (m : WorldModel w held)
    (event : Band) (a b : Clock) (window : Band) (out : Cell) : Prop :=
  (out.fitted = none ↔ out.volume = 0) ∧
  ∀ bands, out.fitted = some bands →
    let μ := conditionalPrior w a b window
    let target := targetSet m event
    let e := ∫ z, physicalLikelihood m z ∂μ
    let y := ∫ z in target, physicalLikelihood m z ∂μ
    let o := ∫ z in targetᶜ, physicalLikelihood m z ∂μ
    IsProbabilityMeasure μ ∧ MassBound bands.evidence e ∧ MassBound bands.event y ∧
      MassBound bands.complement o ∧ e = y + o

def ForecastSound {n : Nat} {w : World n} {held : List String} (a b : Clock)
    (c : Component) (q : Option Forecast) (out : Cell) : Prop :=
  match q with
  | none => out.future = none
  | some f => (out.future.map (·.evidence) = out.fitted.map (·.evidence)) ∧
      ∀ m : ForecastModel w held, ComponentSound m a b c 0 f.channel f.width f.interval out.future

def OrderSound {n : Nat} {w : World n} {held : List String} (a b : Clock) (window : Band) (ordered : Bool)
    (out : Cell) : Prop :=
  out.order.isSome = (ordered && decide (0 < out.volume)) ∧
  ∀ m : WorldModel w held, ∀ bands, out.order = some bands → ∀ d : Direction,
    let μ := conditionalPrior w a b window
    let selection := clockEvent (n := n) d a b
    let y := ∫ z in selection, physicalLikelihood m z ∂μ
    let o := ∫ z in selectionᶜ, physicalLikelihood m z ∂μ
    MassBound (bands.byDirection d).1 y ∧ MassBound (bands.byDirection d).2 o ∧
      (∫ z, physicalLikelihood m z ∂μ) = y + o

private theorem order_sound {n} (w : World n) (hn : n = 1 ∨ n = 2) (held : List String) (event : Band)
    (first second : String) (window : Band) (a b : Clock) (named : NamedClocks w first second a b)
    {c : Component} (run : component w held event first second window = some c)
    (ordered : Bool) (out : Cell) (volume : out.volume = c.probability)
    (check : checkedOrder w held event first second window ordered c = some out.order) :
    OrderSound (w := w) (held := held) a b window ordered out := by
  unfold checkedOrder at check
  split at check
  · rename_i enabled
    obtain ⟨raw,_,rest⟩ := Option.bind_eq_some_iff.mp check
    have accepts : orderTableOK w held event first second [window] [(window,raw)] = true := by
      by_cases valid : orderTableOK w held event first second [window] [(window,raw)] = true
      · exact valid
      · simp [guard,valid] at rest
    have published : out.order = some (normalizeOrder c raw) :=
      (Option.some.inj (by simpa [guard,accepts] using rest)).symm
    have positive : 0 < c.probability := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    refine ⟨by simp [published,volume,enabled],?_⟩
    intro m bands present d
    have equal : bands = normalizeOrder c raw := Option.some.inj (present.symm.trans published)
    subst bands
    have bounds := CoupledChronologyPrior.conditional_order_bounds w hn held event first second window
      m a b named run positive [(window,raw)] accepts d
    cases d <;> simpa [normalizeOrder,CoupledLagWindowMeasure.orderPair,OrderBands.byDirection] using bounds
  · rename_i disabled
    have absent : out.order = none := (Option.some.inj check).symm
    refine ⟨by cases flag : (ordered && decide (0 < c.probability)) <;>
      simp_all [volume,absent],?_⟩
    intro m bands present
    simp [absent] at present

def Sound {n} (source : Option (World n)) (held : List String) (event : Band)
    (first second : String) (window : Band) (query : Option Forecast) (ordered : Bool) (out : Cell) : Prop :=
  ∃ w c a b, source = some w ∧
    component w held event first second window = some c ∧
    c.band = window ∧ c.probability = out.volume ∧ 0 ≤ out.volume ∧ NamedClocks w first second a b ∧
    originalPrior w (lagSet a b window) = ENNReal.ofReal (out.volume : ℝ) ∧
    (∀ k ∈ held, k ∈ w.channels.map (·.name)) ∧ CoupledPosteriorCanonical.ready w = true ∧
    (∃ m, CoupledPosteriorCanonical.IsCanonical w held m) ∧
    (∀ m : WorldModel w held, FittedSound m event a b window out) ∧
    ForecastSound (w := w) (held := held) a b c query out ∧
    OrderSound (w := w) (held := held) a b window ordered out

theorem certify {n} (source : Option (World n)) (hn : n = 1 ∨ n = 2)
    (held : List String) (event : Band) (first second : String) (window : Band)
    (query : Option Forecast) (ordered : Bool) (out : Cell)
    (ok : checked source held event first second window query ordered out = true) :
    Sound source held event first second window query ordered out := by
  cases source with
  | none => simp [checked] at ok
  | some w =>
    cases run : component w held event first second window with
    | none => simp [checked,run] at ok
    | some c =>
      simp only [checked,run,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨ready,⟨covered,volume,nonneg,_,fitted,lower⟩,fresh,orders⟩ := ok
      obtain ⟨a,b,named⟩ := CoupledChronologyPrior.component_clocks w held event first second window run
      have geometry := CoupledChronologyPrior.component_probability w hn held event first second window a b named run
      have same := CoupledChronologyPrior.component_band run
      refine ⟨w,c,a,b,rfl,run,same,volume.symm,volume.symm ▸ nonneg,named,by rw [volume]; exact geometry,
        covered,ready,CoupledPosteriorCanonical.exists_canonical w hn held ready,?_,?_,
        order_sound w hn held event first second window a b named run ordered out volume orders⟩
      · intro m
        constructor
        · by_cases pos : 0 < c.probability
          · simp [fitted,fittedBands,pos,volume,ne_of_gt pos]
          · have zero : c.probability = 0 := le_antisymm (le_of_not_gt pos) nonneg
            simp [fitted,fittedBands,volume,zero]
        · intro bands issued
          by_cases pos : 0 < c.probability
          · have eq : conditionalBands c = bands :=
              Option.some.inj (by simpa [fitted,fittedBands,pos] using issued)
            subst bands
            refine ⟨CoupledChronologyPrior.conditional_probability w hn held event first second window a b named run pos,?_⟩
            simpa only [same] using CoupledChronologyPrior.conditional_bounds w hn held event first second window
              m a b named run pos lower
          · simp [fitted,fittedBands,pos] at issued
      · cases query with
        | none => simpa [ForecastSound,forecastOK] using fresh
        | some f =>
          have admissible :
              CoupledChronologyPredictiveMeasure.component? w held first second c 0 f.channel f.width f.interval =
                some out.future ∧ out.future.map (·.evidence) = out.fitted.map (·.evidence) :=
            of_decide_eq_true fresh
          refine ⟨admissible.2,fun m => ?_⟩
          exact CoupledChronologyPredictiveMeasure.component_sound w hn held first second c 0 f.channel f.width
            f.interval m a b named admissible.1

/-- One original registration resolved to the world, clock window and
optional forecast instrument. -/
structure Inputs (n : Nat) where
  world : World n
  held : List String
  event : Band
  first : String
  second : String
  window : Band
  forecast : Option Forecast
  ordered : Bool

def Inputs.checked {n} (original : Inputs n) (out : Cell) : Bool :=
  CalibrationChronologyCells.checked (some original.world) original.held original.event original.first original.second original.window
    original.forecast original.ordered out

def Inputs.Sound {n} (original : Inputs n) (out : Cell) : Prop :=
  CalibrationChronologyCells.Sound (some original.world) original.held original.event original.first original.second original.window
    original.forecast original.ordered out

theorem Inputs.certify {n} (original : Inputs n) (hn : n = 1 ∨ n = 2) (out : Cell)
    (ok : original.checked out = true) : original.Sound out :=
  CalibrationChronologyCells.certify _ hn _ _ _ _ _ _ _ _ ok

#print axioms certify
#print axioms Inputs.certify
end
end SciCert.UQ.CalibrationChronologyCells
