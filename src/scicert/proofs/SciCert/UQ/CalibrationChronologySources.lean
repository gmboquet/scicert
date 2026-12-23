import SciCert.UQ.CalibrationChronologyMixture

/-! Lift the original window laws into the common joint-calibration mass
calculus. A null-volume entry has neutral mass and receives zero prior weight. -/
namespace SciCert.UQ.CalibrationChronologySources

open MeasureTheory Set
open CalibrationChronologyCells (Cell Inputs)
open CalibrationChronologyMixture (Row Roster Mass band RowBounds)
open CalibratedPosteriorBounds (Direction MassBound)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks clockEvent)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorMeasure (physicalLikelihood)
open CoupledChronologyPrior (conditionalPrior)
open CoupledLagWindowMeasure (targetSet)

noncomputable section

def physicalMass {n} (input : Inputs n) (out : Cell) (a b : Clock)
    (model : ForecastModel input.world input.held) (quantity : Mass) : ℝ :=
  if out.fitted.isNone then 0 else
    let prior := conditionalPrior input.world a b input.window
    match quantity with
    | .evidence => ∫ z, physicalLikelihood model.toWorldModel z ∂prior
    | .event => ∫ z in targetSet model.toWorldModel input.event, physicalLikelihood model.toWorldModel z ∂prior
    | .complement => ∫ z in (targetSet model.toWorldModel input.event)ᶜ, physicalLikelihood model.toWorldModel z ∂prior
    | .future | .futureComplement =>
      match input.forecast with
      | none => 0
      | some f => CoupledChronologyPredictiveMeasure.readingMass model f.channel f.width f.interval
          (decide (quantity = .future)) prior
    | .order d =>
      if input.ordered then ∫ z in clockEvent (n := n) d a b, physicalLikelihood model.toWorldModel z ∂prior
      else 0
    | .orderComplement d =>
      if input.ordered then ∫ z in (clockEvent (n := n) d a b)ᶜ, physicalLikelihood model.toWorldModel z ∂prior
      else 0

/-- One row of the physical mixture uses an original clock pair and the
canonical forward model for the selected calibration. -/
def Realizes {n} (input : Inputs n) (out : Cell) (mass : Mass → ℝ) : Prop :=
  ∃ (a b : Clock) (m : ForecastModel input.world input.held),
    NamedClocks input.world input.first input.second a b ∧
    CoupledPosteriorCanonical.IsCanonical input.world input.held m.toWorldModel ∧
    mass = physicalMass input out a b m

theorem named_second_clock {n} {input : Inputs n} {a b a' b' : Clock}
    (u : NamedClocks input.world input.first input.second a b)
    (v : NamedClocks input.world input.first input.second a' b') : a = a' ∧ b = b' := by
  obtain ⟨p,q,hp,hq,_,_,rfl,rfl⟩ := u
  obtain ⟨s,t,hs,ht,_,_,rfl,rfl⟩ := v
  rw [hp] at hs
  rw [hq] at ht
  cases Option.some.inj hs
  cases Option.some.inj ht
  exact ⟨rfl,rfl⟩

def canonicalForecast {n} (input : Inputs n) (hn : n = 1 ∨ n = 2)
    (held : ∀ name ∈ input.held, name ∈ input.world.channels.map (·.name))
    (ready : CoupledPosteriorCanonical.ready input.world = true) : ForecastModel input.world input.held where
    toWorldModel := CoupledPosteriorCanonical.worldModel input.world hn input.held ready
    withheldMeasurable := by
      intro name member
      obtain ⟨c,original,eq⟩ := List.mem_map.mp (held name member)
      change Measurable (CoupledPosteriorCanonical.byName input.world name)
      rw [← eq,CoupledPosteriorCanonical.named_input ready c original]
      exact CoupledPosteriorCanonical.calibratedInput_measurable _ c
    withheldPhysical := by
      intro c original _ z fits
      change CoupledPosteriorMeasure.ReadingAt input.world c z (CoupledPosteriorCanonical.byName input.world c.name z)
      rw [CoupledPosteriorCanonical.named_input ready c original]
      exact CoupledPosteriorCanonical.calibratedInput_physical _ hn ready c original z fits

theorem canonical_original_model {n} (input : Inputs n) (hn : n = 1 ∨ n = 2) (out : Cell)
    (certified : input.Sound out) : ∃ a b held ready,
    NamedClocks input.world input.first input.second a b ∧
    Realizes input out (physicalMass input out a b (canonicalForecast input hn held ready)) := by
  obtain ⟨w,_,a,b,same,_,_,_,_,named,_,held,ready,_,_,_,_⟩ := certified
  cases Option.some.inj same
  refine ⟨a,b,held,ready,named,a,b,canonicalForecast input hn held ready,named,?_,rfl⟩
  exact ⟨fun _ => rfl,fun c member => CoupledPosteriorCanonical.named_input ready c member⟩

theorem original_model {n} (input : Inputs n) (hn : n = 1 ∨ n = 2) (out : Cell)
    (certified : input.Sound out) : ∃ mass, Realizes input out mass := by
  obtain ⟨a,b,held,ready,_,original⟩ := canonical_original_model input hn out certified
  exact ⟨physicalMass input out a b (canonicalForecast input hn held ready),original⟩

theorem original_bounds {n} (input : Inputs n) (r : Row) (roster : Roster)
    (issued : input.Sound r.2) (hasForecast : input.forecast.isSome = roster.predictive)
    (hasOrder : input.ordered = roster.ordered)
    (values : Mass → ℝ) (realizes : Realizes input r.2 values) :
    (∀ m, MassBound (band r m) (values m)) ∧
    values .evidence = values .event + values .complement ∧
    (roster.predictive = true → values .evidence = values .future + values .futureComplement) ∧
    (roster.ordered = true → ∀ d, values .evidence = values (.order d) + values (.orderComplement d)) := by
  obtain ⟨w,c,a,b,world,_,window,volume,nonneg,named,_,_,_,_,fitted,fresh,orders⟩ := issued
  cases Option.some.inj world
  obtain ⟨a',b',m,original,_,rfl⟩ := realizes
  obtain ⟨sameA,sameB⟩ := named_second_clock named original
  subst a'
  subst b'
  have signed := fitted m.toWorldModel
  cases calculated : r.2.fitted with
  | none =>
    have noFuture : r.2.future = none := by
      cases query : input.forecast with
      | none => simpa [CalibrationChronologyCells.ForecastSound,query] using fresh
      | some f =>
        have bound : CalibrationChronologyCells.ForecastSound (w := input.world) (held := input.held)
            a b c (some f) r.2 := by simpa only [query] using fresh
        have known := bound.2 m
        exact known.null.mpr (volume.trans (signed.1.mp calculated))
    have noOrder : r.2.order = none := by
      have missing := orders.1
      rw [signed.1.mp calculated] at missing
      cases h : r.2.order <;> simp [h] at missing ⊢
    refine ⟨?_,by simp [physicalMass,calculated],fun _ => by simp [physicalMass,calculated],
      fun _ _ => by simp [physicalMass,calculated]⟩
    intro kind
    cases kind <;> exact ⟨by simp [band,calculated,noFuture,noOrder],by simp [band,physicalMass,calculated,noFuture,noOrder],
      by simp [band,physicalMass,calculated,noFuture,noOrder]⟩
  | some v =>
    obtain ⟨_,e,y,o,partition⟩ := signed.2 v calculated
    have forForecast : (MassBound (band r .future) (physicalMass input r.2 a b m .future) ∧
        MassBound (band r .futureComplement) (physicalMass input r.2 a b m .futureComplement)) ∧
        (roster.predictive = true → physicalMass input r.2 a b m .evidence =
          physicalMass input r.2 a b m .future + physicalMass input r.2 a b m .futureComplement) := by
      cases query : input.forecast with
      | none =>
        have none : r.2.future = none := by simpa [CalibrationChronologyCells.ForecastSound,query] using fresh
        have disabled : roster.predictive = false := by simpa [query] using hasForecast.symm
        refine ⟨⟨?_,?_⟩,fun enabled => by simp [disabled] at enabled⟩
        · exact ⟨by simp [band,none],by simp [band,physicalMass,calculated,none,query],
            by simp [band,physicalMass,calculated,none,query]⟩
        · exact ⟨by simp [band,none],by simp [band,physicalMass,calculated,none,query],
            by simp [band,physicalMass,calculated,none,query]⟩
      | some f =>
        have bound : CalibrationChronologyCells.ForecastSound (w := input.world) (held := input.held)
            a b c (some f) r.2 := by simpa only [query] using fresh
        have s := bound.2 m
        refine ⟨⟨?_,?_⟩,fun _ => ?_⟩
        · simpa [band,physicalMass,calculated,query,← window,CoupledChronologyPredictiveMeasure.zero] using s.event
        · simpa [band,physicalMass,calculated,query,← window,CoupledChronologyPredictiveMeasure.zero] using s.complement
        · simpa [physicalMass,calculated,query,← window] using s.partition
    have forOrder (d : Direction) :
        (MassBound (band r (.order d)) (physicalMass input r.2 a b m (.order d)) ∧
          MassBound (band r (.orderComplement d)) (physicalMass input r.2 a b m (.orderComplement d))) ∧
        (roster.ordered = true → physicalMass input r.2 a b m .evidence =
          physicalMass input r.2 a b m (.order d) + physicalMass input r.2 a b m (.orderComplement d)) := by
      cases enabled : input.ordered with
      | false =>
        have missing : r.2.order = none := by
          have stated := orders.1
          cases h : r.2.order <;> simp [h,enabled] at stated ⊢
        have disabled : roster.ordered = false := hasOrder.symm.trans enabled
        refine ⟨⟨?_,?_⟩,fun yes => by simp [disabled] at yes⟩ <;>
          exact ⟨by simp [band,missing],by simp [band,physicalMass,calculated,missing,enabled],
            by simp [band,physicalMass,calculated,missing,enabled]⟩
      | true =>
        have pos : 0 < r.2.volume := by
          refine lt_of_le_of_ne nonneg ?_
          intro zero
          have absent := signed.1.mpr zero.symm
          simp [calculated] at absent
        have present : r.2.order.isSome = true := by simpa [enabled,pos] using orders.1
        cases declared : r.2.order with
        | none => simp [declared] at present
        | some bounds =>
          obtain ⟨before,otherwise,total⟩ := orders.2 m.toWorldModel bounds declared d
          exact ⟨⟨by simpa [band,physicalMass,calculated,declared,enabled] using before,
            by simpa [band,physicalMass,calculated,declared,enabled] using otherwise⟩,
            fun _ => by simpa [physicalMass,calculated,enabled] using total⟩
    refine ⟨?_,by simpa [physicalMass,calculated] using partition,forForecast.2,fun enabled d => (forOrder d).2 enabled⟩
    intro kind
    cases kind with
    | evidence => simpa [band,physicalMass,calculated] using e
    | event => simpa [band,physicalMass,calculated] using y
    | complement => simpa [band,physicalMass,calculated] using o
    | future => exact forForecast.1.1
    | futureComplement => exact forForecast.1.2
    | order d => exact (forOrder d).1.1
    | orderComplement d => exact (forOrder d).1.2

/-- The same resolved row supplies its fitted and withheld likelihoods. -/
def Represents {n} (lookup : Row → Option (Inputs n)) (rows : List Row)
    (measure : CalibrationChronologyMixture.Masses) : Prop :=
  ∀ r ∈ rows, ∃ input, lookup r = some input ∧ Realizes input r.2 (measure r)

theorem all_original {n} (lookup : Row → Option (Inputs n)) (rows : List Row) (hn : n = 1 ∨ n = 2)
    (source : ∀ r ∈ rows, ∃ input, lookup r = some input ∧ input.Sound r.2) :
    ∃ measure, Represents lookup rows measure := by
  classical
  have perRow : ∀ r ∈ rows, ∃ mass input, lookup r = some input ∧ Realizes input r.2 mass := by
    intro r member
    obtain ⟨input,found,certified⟩ := source r member
    obtain ⟨mass,model⟩ := original_model input hn r.2 certified
    exact ⟨mass,input,found,model⟩
  let measure : CalibrationChronologyMixture.Masses := fun r =>
    if member : r ∈ rows then Classical.choose (perRow r member) else fun _ => 0
  refine ⟨measure,?_⟩
  intro r member
  simpa [measure,member] using Classical.choose_spec (perRow r member)

theorem row_bounds {n} (lookup : Row → Option (Inputs n)) (roster : Roster) (rows : List Row)
    (source : ∀ r ∈ rows, ∃ input, lookup r = some input ∧ input.Sound r.2 ∧
      input.forecast.isSome = roster.predictive ∧ input.ordered = roster.ordered)
    (measure : CalibrationChronologyMixture.Masses) (existsOriginal : Represents lookup rows measure) :
    RowBounds roster rows measure := by
  intro r member
  obtain ⟨input,found,certified,forecast,ordered⟩ := source r member
  obtain ⟨same,bound,model⟩ := existsOriginal r member
  rw [found] at bound
  cases Option.some.inj bound
  exact original_bounds input r roster certified forecast ordered (measure r) model

#print axioms all_original
#print axioms row_bounds
end
end SciCert.UQ.CalibrationChronologySources
