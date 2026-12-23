import SciCert.UQ.CoupledChronologyComponentMeasure
import SciCert.UQ.CalibratedReadingEnvelope
import SciCert.UQ.CoupledPosteriorReadingLaw

/-! A fresh measurement on an original withheld instrument, conditional on a
registered chronology draw. The polygon prior is normalized separately inside
each non-null lag window. Exactly the same calibrated physical trajectory
supplies the fitted likelihood and the center of the independent future noise. -/
namespace SciCert.UQ.CoupledChronologyPredictiveMeasure

open MeasureTheory Set
open scoped ENNReal
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open AffineEventIntegral (clipBand)
open CoupledHistoryOriginals (World)
open CoupledChronologyOriginals (Registration)
open CoupledChronologyMixture (Entry components)
open CoupledChronologyComponentMeasure (Item componentWeight)
open CoupledChronologyPrior (Component conditionalPrior priorMeasure)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorPhysicalMoments (ForecastModel)
open CoupledPosteriorMeasure (registeredSensors physicalLikelihood likelihood_measurable)
open CoupledPosteriorOriginals (ageLag clocks orderLag?)
open CoupledLagWindowMeasure (lagSet)
open CoupledPosteriorPrior (originalPrior)
open CalibratedPosteriorStudy (physicalDomain)
open CalibratedPosteriorMeasure (uniformPrior)
open CalibratedPredictiveMeasure (Masses)
open CalibratedPosteriorBounds (MassBound weightedBand weightedMass)
open TriangularReadingPrediction (probability noise)

abbrev Slots := List (String × Option Masses)
def zero : Masses := ⟨(0,0),(0,0),(0,0)⟩
def reported (ls : Slots) (key : String) := ((ls.lookup key).join).getD zero

def clipped? {n} (w : World n) (first second : String) (c : Component) : Option (Region × Region) := do
  let base ← physicalDomain w.box w.restrictions
  let lag ← (orderLag? w (some (first,second))).bind id
  let cut := clipBand base lag c.band
  if base.verified = true ∧ cut.verified = true ∧ 0 < base.integral [] ∧ 0 ≤ cut.integral [] ∧
      c.band.1 ≤ c.band.2 ∧ c.probability = cut.integral [] / base.integral [] then
    return (base,cut)
  else none

private def instrument {n} (w : World n) (held : List String) (name : String) (width : ℚ) (band : Band) :=
  let ss := registeredSensors w held
  decide (name ∈ held ∧ 0 < width ∧ band.1 ≤ band.2 ∧
    ((ss.filter fun s => s.name == name).map fun s => (s.fitted,s.instrumentWidth)) =
      [(false,width)]) &&
    ss.all fun s => !s.fitted || decide (s.reading.1 < s.reading.2)

/-- The inner option records whether the conditional sampling law is defined.
An original label of zero weight still has a forecast if its window is non-null. -/
def component? {n} (w : World n) (withheld : List String) (first second : String)
    (c : Component) (weight : ℚ) (name : String) (width : ℚ) (band : Band) : Option (Option Masses) := do
  let (_,cut) ← clipped? w first second c
  if instrument w withheld name width band = true ∧ 0 ≤ weight then
    if cut.integral [] = 0 then
      if weight = 0 then return none else none
    else
      let raw ← CalibratedPredictiveMeasure.replay cut (registeredSensors w withheld) name width band
        CalibratedReadingEnvelope.cellMasses
      if 0 ≤ raw.evidence.1 ∧ 0 ≤ raw.event.1 ∧ 0 ≤ raw.complement.1 then return some raw else none
  else none

def world? {n} (w : World n) (q : Registration) (r : Entry) (ls : Slots)
    (name : String) (width : ℚ) (band : Band) : Option (Band × Band) :=
  if (ls.map Prod.fst = r.2.components.map Prod.fst ∧ (ls.map Prod.fst).Nodup ∧
      CoupledChronologyPrior.worldBands (components q r) = some r.2.bands ∧
      r.2.components ≠ []) ∧
      (r.2.components.all fun v => match ls.lookup v.1 with
        | none => false
        | some output => decide (component? w q.withheld q.first q.second v.2
            (componentWeight q r v) name width band = some output)) = true then
    some (weightedBand r.2.components (componentWeight q r) (fun v => (reported ls v.1).event),
      weightedBand r.2.components (componentWeight q r) (fun v => (reported ls v.1).complement))
  else none

noncomputable section

variable {n : Nat} {w : World n} {held : List String}

def chance (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band) (z : Fin n → ℝ) : ℝ :=
  probability width band.1 band.2 (m.calibrated name z)

def integrand (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band) (yes : Bool) (z : Fin n → ℝ) : ℝ :=
  (if yes then chance m name width band z else 1 - chance m name width band z) * physicalLikelihood m.toWorldModel z

def readingMass (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band) (yes : Bool)
    (μ : Measure (Fin n → ℝ)) : ℝ := ∫ z, integrand m name width band yes z ∂μ

def eventMass (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band) (μ : Measure (Fin n → ℝ)) :=
  ((μ.withDensity (fun z => ENNReal.ofReal (physicalLikelihood m.toWorldModel z))).prod (noise width))
    {p | (band.1 : ℝ) ≤ m.calibrated name p.1 + p.2 ∧ m.calibrated name p.1 + p.2 ≤ (band.2 : ℝ)}

structure ComponentSound (m : ForecastModel w held) (a b : Clock) (c : Component) (weight : ℚ)
    (name : String) (width : ℚ) (band : Band) (out : Option Masses) : Prop where
  geometry : originalPrior w (lagSet a b c.band) = ENNReal.ofReal (c.probability : ℝ)
  admitted : 0 ≤ weight ∧ (weight = 0 ∨ 0 < c.probability)
  null : out = none ↔ c.probability = 0
  finite : IsFiniteMeasure (conditionalPrior w a b c.band)
  evidence : MassBound (out.getD zero).evidence (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band)
  event : MassBound (out.getD zero).event (readingMass m name width band true (conditionalPrior w a b c.band))
  complement : MassBound (out.getD zero).complement (readingMass m name width band false (conditionalPrior w a b c.band))
  partition : (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band) =
    readingMass m name width band true (conditionalPrior w a b c.band) +
    readingMass m name width band false (conditionalPrior w a b c.band)
  independent : eventMass m name width band (conditionalPrior w a b c.band) =
    ENNReal.ofReal (readingMass m name width band true (conditionalPrior w a b c.band))

/-- The forecast's local evidence is the fitted measure of the same labelled slot. -/
theorem component_fitted_mass {m : ForecastModel w held} {a b c weight name width band out}
    (certified : ComponentSound m a b c weight name width band out) :
    (weight : ℝ) * (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band) =
      ((weight / c.probability : ℚ) : ℝ) *
        CoupledLagWindowMeasure.physicalMass m.toWorldModel (lagSet a b c.band) := by
  have hw : (0 : ℝ) ≤ weight := by exact_mod_cast certified.admitted.1
  have hf : (0 : ℝ) ≤ ((weight / c.probability : ℚ) : ℝ) := by
    rcases certified.admitted.2 with zero | positive
    · simp [zero]
    · exact_mod_cast div_nonneg certified.admitted.1 positive.le
  let part := CoupledChronologyPrior.partMeasure w a b (weight,c)
  have eq : part = ENNReal.ofReal (weight : ℝ) • conditionalPrior w a b c.band :=
    CoupledChronologyPrior.conditional_component w a b (weight,c) certified.geometry certified.admitted.2
  have weighted : (∫ z, physicalLikelihood m.toWorldModel z ∂part) =
      (weight : ℝ) * (∫ z, physicalLikelihood m.toWorldModel z ∂conditionalPrior w a b c.band) := by
    rw [eq,integral_smul_measure,ENNReal.toReal_ofReal hw,smul_eq_mul]
  rw [← weighted]
  change (∫ z, physicalLikelihood m.toWorldModel z ∂(ENNReal.ofReal ((weight / c.probability : ℚ) : ℝ) •
      (originalPrior w).restrict (lagSet a b c.band))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal hf,smul_eq_mul]
  unfold CoupledLagWindowMeasure.physicalMass CoupledPosteriorPhysicalOrder.physicalMass
  rw [integral_indicator (CoupledLagWindowMeasure.lagSet_measurable _ _ _ _)]

theorem clipped_inputs {first second c base cut} (hn : n = 1 ∨ n = 2) (a b : Clock)
    (named : NamedClocks w first second a b) (parsed : clipped? w first second c = some (base,cut)) :
    physicalDomain w.box w.restrictions = some base ∧ base.verified = true ∧ cut.verified = true ∧
    0 < base.integral [] ∧ 0 ≤ cut.integral [] ∧ c.probability = cut.integral [] / base.integral [] ∧
    domain cut.rows = domain base.rows ∩ clocks ⁻¹' lagSet (n := n) a b c.band := by
  unfold clipped? at parsed
  obtain ⟨r,built,rest⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨lag,registered,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨o,found,eq⟩ := Option.bind_eq_some_iff.mp registered
  have oeq : o = some lag := eq
  rw [oeq] at found
  dsimp only at rest
  split at rest
  · rename_i valid
    cases Option.some.inj rest
    obtain ⟨ne,_,_,_⟩ := CoupledPosteriorPhysicalOrder.clock_pair found
    have same : lag = ageLag n a b := by
      obtain ⟨p,q,hp,hq,dp,dq,rfl,rfl⟩ := named
      simpa [orderLag?,ne,hp,hq,dp,dq] using found.symm
    subst lag
    obtain ⟨hb,hc,hp,hz,_,ratio⟩ := valid
    refine ⟨built,hb,hc,hp,hz,ratio,?_⟩
    rw [AffineEventIntegral.clipBand_domain]
    ext x
    change (_ ∧ ProxyCalibration.inside c.band ((ageLag n a b).realValue x)) ↔
      (_ ∧ ProxyCalibration.inside c.band (b.value (clocks x : Fin n → ℝ) - a.value (clocks x)))
    rw [CoupledPosteriorOriginals.original_lag_value hn]
  · cases rest

theorem measure_transport (hn : n = 1 ∨ n = 2) (a b : Clock) (c : Component)
    (base cut : Region) (built : physicalDomain w.box w.restrictions = some base)
    (hb : base.verified = true) (hc : cut.verified = true) (pos : 0 < base.integral [])
    (ratio : c.probability = cut.integral [] / base.integral [])
    (source : domain cut.rows = domain base.rows ∩ clocks ⁻¹' lagSet (n := n) a b c.band) :
    originalPrior w (lagSet a b c.band) = ENNReal.ofReal (c.probability : ℝ) ∧
    Measure.map (clocks (n := n)) (uniformPrior cut) = conditionalPrior w a b c.band := by
  let B := (volume : Measure (Fin 2 → ℝ)) (domain base.rows)
  let C := (volume : Measure (Fin 2 → ℝ)) (domain cut.rows)
  let s := lagSet (n := n) a b c.band
  have hm := (CoupledPosteriorDomain.clocks_continuous n).measurable
  have hs : MeasurableSet s := CoupledLagWindowMeasure.lagSet_measurable n a b c.band
  have B0 : B ≠ 0 := by
    intro h
    have eq := Region.area_sound hb
    change (base.integral [] : ℝ) = B.toReal at eq
    rw [h,ENNReal.toReal_zero] at eq
    exact (ne_of_gt pos) (by exact_mod_cast eq)
  have Bf : B ≠ ∞ := Region.area_finite hb
  have restricted : (originalPrior w).restrict s =
      B⁻¹ • Measure.map clocks (volume.restrict (domain cut.rows)) := by
    rw [← CoupledPosteriorPrior.mapped_uniform_prior w hn built,Measure.restrict_map hm hs,uniformPrior,
      Measure.restrict_smul,Measure.restrict_restrict (hm hs),inter_comm (clocks ⁻¹' s),← source,Measure.map_smul]
  have size : originalPrior w s = B⁻¹*C := by
    rw [← Measure.restrict_apply_univ,restricted,Measure.smul_apply,Measure.map_apply hm MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ,smul_eq_mul]
  letI := CoupledPosteriorMeasure.prior_is_probability w hn built hb pos
  have geo : (originalPrior w).real s = (c.probability : ℝ) := by
    rw [Measure.real,size,ENNReal.toReal_mul,ENNReal.toReal_inv,ratio,Rat.cast_div]
    change (volume.real (domain base.rows))⁻¹ * volume.real (domain cut.rows) = _
    rw [← Region.area_sound hb,← Region.area_sound hc,div_eq_mul_inv,mul_comm]
  refine ⟨(ENNReal.ofReal_toReal (measure_ne_top (originalPrior w) s)).symm.trans (congrArg ENNReal.ofReal geo),?_⟩
  change Measure.map clocks (C⁻¹ • volume.restrict (domain cut.rows)) = (originalPrior w s)⁻¹ • (originalPrior w).restrict s
  rw [Measure.map_smul,size,restricted,smul_smul,ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr Bf))
    (Or.inl (ENNReal.inv_ne_top.mpr B0)),inv_inv,mul_comm B (C⁻¹),ENNReal.mul_inv_cancel_right B0 Bf]

theorem transported_integral (cut : Region) (μ : Measure (Fin n → ℝ))
    (transport : Measure.map clocks (uniformPrior cut) = μ) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    (∫ x in domain cut.rows, g (clocks x) ∂uniformPrior cut) = ∫ z, g z ∂μ := by
  have supported : (uniformPrior cut).restrict (domain cut.rows) = uniformPrior cut := by
    unfold uniformPrior
    rw [Measure.restrict_smul,Measure.restrict_restrict_of_subset Subset.rfl]
  rw [supported,← transport]
  exact (integral_map (CoupledPosteriorDomain.clocks_continuous n).measurable.aemeasurable hg.aestronglyMeasurable).symm

private theorem independent_law (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band)
    (μ : Measure (Fin n → ℝ)) (fi : Integrable (physicalLikelihood m.toWorldModel) μ)
    (member : name ∈ held) (hw : 0 < width) (ordered : band.1 ≤ band.2) :
    eventMass m name width band μ = ENNReal.ofReal (readingMass m name width band true μ) :=
  TriangularReadingPrediction.weighted_independent_reading_event μ (physicalLikelihood m.toWorldModel)
    (m.calibrated name) fi (Filter.Eventually.of_forall (CoupledChronologyPrior.likelihood_nonnegative m.toWorldModel))
    (m.withheldMeasurable name member) (by exact_mod_cast hw) (by exact_mod_cast ordered)

theorem component_sound (w : World n) (hn : n = 1 ∨ n = 2) (held : List String) (first second : String)
    (c : Component) (weight : ℚ) (name : String) (width : ℚ) (band : Band)
    (m : ForecastModel w held) (a b : Clock) (named : NamedClocks w first second a b) {out : Option Masses}
    (run : component? w held first second c weight name width band = some out) :
    ComponentSound m a b c weight name width band out := by
  unfold component? at run
  obtain ⟨⟨base,cut⟩,built,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨source,hb,hc,pos,cut0,ratio,region⟩ := clipped_inputs hn a b named built
  obtain ⟨geo,transport⟩ := measure_transport hn a b c base cut source hb hc pos ratio region
  dsimp only at rest
  split at rest
  · rename_i valid
    have instr := Bool.and_eq_true_iff.mp valid.1
    obtain ⟨member,hw,ordered,_⟩ := of_decide_eq_true instr.1
    have positive : ∀ s ∈ registeredSensors w held, s.fitted = true → s.reading.1 < s.reading.2 := by
      intro s used fit
      simpa [fit] using List.all_eq_true.mp instr.2 s used
    split at rest
    · rename_i empty
      split at rest
      · rename_i weight0
        cases Option.some.inj rest
        have null : c.probability = 0 := by simp [ratio,empty]
        have μ0 : conditionalPrior w a b c.band = 0 := by
          have zeroSet : originalPrior w (lagSet a b c.band) = 0 := by simp [geo,null]
          simp [conditionalPrior,Measure.restrict_eq_zero.mpr zeroSet]
        refine ⟨geo,⟨valid.2,Or.inl weight0⟩,by simp [null],by rw [μ0]; infer_instance,?_,?_,?_,?_,?_⟩ <;>
          simp [μ0,zero,readingMass,eventMass,Measure.zero_prod] <;>
          exact ⟨le_rfl,by norm_num,by norm_num⟩
      · cases rest
    · rename_i nonempty
      have gp : 0 < c.probability := by
        rw [ratio]
        exact div_pos (lt_of_le_of_ne cut0 (Ne.symm nonempty)) pos
      obtain ⟨raw,replayed,rest⟩ := Option.bind_eq_some_iff.mp rest
      split at rest
      · rename_i endpoints
        cases Option.some.inj rest
        let μ := conditionalPrior w a b c.band
        letI : IsProbabilityMeasure μ := by
          constructor
          rw [show μ = conditionalPrior w a b c.band from rfl,conditionalPrior,Measure.smul_apply,
            Measure.restrict_apply_univ,smul_eq_mul,geo]
          exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast gp))) ENNReal.ofReal_ne_top
        have sub : domain cut.rows ⊆ domain base.rows := by
          rw [region]
          exact inter_subset_left
        have key : some name ∈ none :: held.map some := by simp [member]
        let target := CalibratedPosteriorSensors.response w.target
        have represents := CoupledPosteriorPhysicalMoments.represents m hn source (some name) key
        have fitted : CalibratedPosteriorMeasure.FittedReadings cut (registeredSensors w held) m.toWorldModel.reading :=
          (ae_mono (Measure.restrict_mono sub le_rfl)) (m.toWorldModel.fittedReadings hn source)
        have bounds := CalibratedPredictiveMeasure.replay_sound_with CalibratedReadingEnvelope.cellMasses
          CalibratedReadingEnvelope.cell_sound cut _ name width band replayed m.toWorldModel.reading (m.observable (some name))
          target positive fitted (fun s hs fit => (m.toWorldModel.reading_measurable s hs fit).aemeasurable)
          ((m.original_measurable key).comp (CoupledPosteriorDomain.clocks_continuous n).measurable)
          (fun x hx => represents x (sub hx))
        have hm : Measurable (chance m name width band) :=
          (TriangularReadingPrediction.probability_continuous (by exact_mod_cast hw) (band.1 : ℝ) band.2).measurable.comp
            (m.withheldMeasurable _ member)
        have hl := likelihood_measurable m.toWorldModel
        have e := transported_integral cut μ transport _ hl
        have y := transported_integral cut μ transport _ (hm.mul hl)
        have o := transported_integral cut μ transport _
          (((measurable_const : Measurable (fun _ : Fin n → ℝ => (1 : ℝ))).sub hm).mul hl)
        obtain ⟨eb,yb,ob,partition⟩ := bounds
        change _ = readingMass m name width band true μ at y
        change _ = readingMass m name width band false μ at o
        refine ⟨geo,⟨valid.2,Or.inr gp⟩,by simp [ne_of_gt gp],inferInstance,?_,?_,?_,?_,
          independent_law m name width band μ (CoupledChronologyPrior.likelihood_integrable m.toWorldModel μ) member hw ordered⟩
        · rw [← e]
          exact ⟨endpoints.1,eb.1,eb.2⟩
        · rw [← y]
          exact ⟨endpoints.2.1,yb.1,yb.2⟩
        · rw [← o]
          exact ⟨endpoints.2.2,ob.1,ob.2⟩
        · rw [← e,← y,← o]
          exact partition
      · cases rest
  · cases rest

private theorem instrument_of_run {first second c weight name width band out}
    (run : component? w held first second c weight name width band = some out) :
    name ∈ held ∧ 0 < width ∧ band.1 ≤ band.2 := by
  unfold component? at run
  obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp run
  dsimp only at rest
  split at rest
  · rename_i valid
    obtain ⟨member,hw,ordered,_⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp valid.1).1
    exact ⟨member,hw,ordered⟩
  · cases rest

private theorem integrable_chance (m : ForecastModel w held) (name : String) (width : ℚ) (band : Band)
    (μ : Measure (Fin n → ℝ)) (fi : Integrable (physicalLikelihood m.toWorldModel) μ)
    (member : name ∈ held) (hw : 0 < width) (ordered : band.1 ≤ band.2) (yes : Bool) :
    Integrable (integrand m name width band yes) μ := by
  let p := chance m name width band
  let h := fun z => if yes then p z else 1-p z
  have hm : Measurable p := (TriangularReadingPrediction.probability_continuous (by exact_mod_cast hw)
      (band.1 : ℝ) band.2).measurable.comp (m.withheldMeasurable _ member)
  have hh : Measurable h := by cases yes <;> simp [h,hm,measurable_const.sub hm]
  have unit (z : Fin n → ℝ) : 0 ≤ h z ∧ h z ≤ 1 := by
    have u : 0 ≤ p z ∧ p z ≤ 1 := TriangularReadingPrediction.probability_mem_unit
      (by exact_mod_cast hw) (by exact_mod_cast ordered) _
    cases yes <;> simp only [h,Bool.false_eq_true,if_pos rfl,if_false,if_true] <;> constructor <;> linarith
  apply fi.mono (hh.aestronglyMeasurable.mul fi.aestronglyMeasurable)
  filter_upwards [] with z
  change ‖h z * _‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs (h z),abs_of_nonneg (unit z).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (unit z).2

theorem roster_integral (w : World n) (a b : Clock) (weight : Item → ℚ) (xs : List Item)
    (g : (Fin n → ℝ) → ℝ)
    (parts : ∀ v ∈ xs, CoupledChronologyPrior.partMeasure w a b (weight v,v.2) =
      ENNReal.ofReal (weight v : ℝ) • conditionalPrior w a b v.2.band)
    (nonnegative : ∀ v ∈ xs, 0 ≤ weight v)
    (fi : ∀ v ∈ xs, Integrable g (conditionalPrior w a b v.2.band)) :
    let μ := priorMeasure w a b (xs.map fun v => (weight v,v.2))
    Integrable g μ ∧ (∫ z, g z ∂μ) =
      weightedMass xs weight (fun v => ∫ z, g z ∂conditionalPrior w a b v.2.band) := by
  induction xs with
  | nil => simp [priorMeasure,weightedMass]
  | cons v xs ih =>
    obtain ⟨it,tail⟩ := ih (fun k hk => parts k (by simp [hk])) (fun k hk => nonnegative k (by simp [hk]))
      (fun k hk => fi k (by simp [hk]))
    have part := parts v (by simp)
    have sign : (0 : ℝ) ≤ weight v := by exact_mod_cast nonnegative v (by simp)
    have ihd : Integrable g (CoupledChronologyPrior.partMeasure w a b (weight v,v.2)) := by
      rw [part]
      exact (fi v (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨ihd.add_measure it,?_⟩
    simp only [List.map_cons, priorMeasure]
    rw [integral_add_measure ihd it, part, integral_smul_measure, ENNReal.toReal_ofReal sign, smul_eq_mul, tail]
    rfl

structure WorldSound (q : Registration) (r : Entry) (ls : Slots) (name : String) (width : ℚ)
    (band : Band) {w : World n} (m : ForecastModel w q.withheld) (a b : Clock) (out : Band × Band) : Prop where
  components : ∀ v ∈ r.2.components, ∃ output, ls.lookup v.1 = some output ∧
    ComponentSound m a b v.2 (componentWeight q r v) name width band output
  event : MassBound out.1 (readingMass m name width band true (priorMeasure w a b (CoupledChronologyMixture.components q r)))
  complement : MassBound out.2 (readingMass m name width band false (priorMeasure w a b (CoupledChronologyMixture.components q r)))
  partition : (∫ z, physicalLikelihood m.toWorldModel z ∂priorMeasure w a b (CoupledChronologyMixture.components q r)) =
    readingMass m name width band true (priorMeasure w a b (CoupledChronologyMixture.components q r)) +
    readingMass m name width band false (priorMeasure w a b (CoupledChronologyMixture.components q r))
  independent : eventMass m name width band (priorMeasure w a b (CoupledChronologyMixture.components q r)) =
    ENNReal.ofReal (readingMass m name width band true (priorMeasure w a b (CoupledChronologyMixture.components q r)))

theorem world_sound (w : World n) (hn : n = 1 ∨ n = 2) (q : Registration) (r : Entry) (ls : Slots)
    (name : String) (width : ℚ) (band : Band) (m : ForecastModel w q.withheld) (a b : Clock)
    (named : NamedClocks w q.first q.second a b) {out : Band × Band}
    (run : world? w q r ls name width band = some out) : WorldSound q r ls name width band m a b out := by
  unfold world? at run
  split at run
  · rename_i valid
    cases Option.some.inj run
    let wt := componentWeight q r
    let cells := r.2.components
    let μ := fun v : Item => conditionalPrior w a b v.2.band
    let original := priorMeasure w a b (components q r)
    have checks (v : Item) (hv : v ∈ cells) : ∃ o, ls.lookup v.1 = some o ∧
        component? w q.withheld q.first q.second v.2 (wt v) name width band = some o := by
      have hv' := List.all_eq_true.mp valid.2 v hv
      cases eq : ls.lookup v.1 with
      | none => simp [eq] at hv'
      | some o => exact ⟨o,rfl,by simpa [eq,wt] using hv'⟩
    have certified (v : Item) (hv : v ∈ cells) :
        ∃ o, ls.lookup v.1 = some o ∧ ComponentSound m a b v.2 (wt v) name width band o := by
      obtain ⟨o,ho,hr⟩ := checks v hv
      exact ⟨o,ho,component_sound w hn q.withheld q.first q.second v.2 (wt v) name width band m a b named hr⟩
    obtain ⟨v,hv⟩ : ∃ v, v ∈ cells := by
      cases hs : cells with
      | nil => exact False.elim (valid.1.2.2.2 hs)
      | cons k tail => exact ⟨k,List.Mem.head _⟩
    obtain ⟨_,_,sample⟩ := checks v hv
    obtain ⟨member,hw,ordered⟩ := instrument_of_run sample
    have item (v : Item) (hv : v ∈ cells) :=
      component_sound w hn q.withheld q.first q.second v.2 (wt v) name width band m a b named
        (checks v hv).choose_spec.2
    have weight0 (v : Item) (hv : v ∈ cells) := (item v hv).admitted.1
    have part (v : Item) (hv : v ∈ cells) := CoupledChronologyPrior.conditional_component w a b (wt v,v.2)
      (item v hv).geometry (item v hv).admitted.2
    have baseI (v : Item) (hv : v ∈ cells) : Integrable (physicalLikelihood m.toWorldModel) (μ v) := by
      letI := (item v hv).finite
      exact CoupledChronologyPrior.likelihood_integrable m.toWorldModel _
    have wl (g : (Fin n → ℝ) → ℝ) (hi : ∀ v ∈ cells, Integrable g (μ v)) :
        Integrable g original ∧ (∫ z, g z ∂original) = weightedMass cells wt (fun v => ∫ z, g z ∂μ v) := by
      have eq : components q r = cells.map (fun v => (wt v,v.2)) := by
        unfold components
        apply List.map_congr_left
        intro v _
        cases v
        rfl
      dsimp only [original]
      rw [eq]
      exact roster_integral w a b wt cells g part weight0 hi
    have full := wl _ baseI
    have forYes (yes : Bool) :
        readingMass m name width band yes original =
          weightedMass cells wt (fun v => readingMass m name width band yes (μ v)) :=
      (wl _ (fun v hv => integrable_chance m name width band _ (baseI v hv) member hw ordered yes)).2
    refine ⟨certified,?_,?_,?_,independent_law m name width band original full.1 member hw ordered⟩
    · rw [forYes true]
      apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ weight0
      intro k hk
      obtain ⟨o,ho,ok⟩ := certified k hk
      simpa [reported,ho] using ok.event
    · rw [forYes false]
      apply CalibratedPosteriorBounds.weighted_mass_enclosed _ _ _ _ weight0
      intro k hk
      obtain ⟨o,ho,ok⟩ := certified k hk
      simpa [reported,ho] using ok.complement
    · rw [full.2,forYes true,forYes false,← CalibratedPosteriorBounds.weightedMass_add]
      unfold weightedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro k hk
      exact congrArg ((wt k : ℝ) * ·) (item k hk).partition
  · cases run

#print axioms component_sound
#print axioms component_fitted_mass
#print axioms world_sound
end
end SciCert.UQ.CoupledChronologyPredictiveMeasure
