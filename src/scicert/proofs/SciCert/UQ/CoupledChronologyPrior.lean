import SciCert.UQ.CoupledLagWindowMeasure

/-! A registered finite mixture of chronology windows on one original world.
Each component draws the shared physical nuisance from the original uniform
prior conditioned on its two inclusive elapsed-clock boundaries. -/
namespace SciCert.UQ.CoupledChronologyPrior

open MeasureTheory Set
open AffinePolygonMoments (Band Form)
open AffineTriangleFan (Region)
open AffineRegionBounds (domain)
open AffineEventIntegral (clipBand)
open CalibratedPosteriorStudy (physicalDomain)
open CalibratedPosteriorBounds (weightedBand Direction MassBound)
open CoupledHistoryOriginals (World)
open CoupledPosteriorPrior (originalPrior)
open CoupledPosteriorOriginals (ageLag clocks orderLag?)
open CoupledPosteriorPhysicalOrder (Clock NamedClocks)
open CoupledPosteriorMeasure (WorldModel physicalLikelihood)
open CoupledLagWindowMeasure (Bands worldMasses lagSet targetSet physicalMass OrderTable orderPair orderTableOK)

structure Component where
  band : Band
  probability : ℚ
  masses : Bands
  deriving DecidableEq

def component {n} (w : World n) (withheld : List String) (event : Band) (first second : String)
    (band : Band) : Option Component := do
  let masses ← worldMasses w withheld event first second band
  let base ← physicalDomain w.box w.restrictions
  let lag ← (orderLag? w (some (first,second))).bind id
  return ⟨band,(clipBand base lag band).integral [] / base.integral [],masses⟩

abbrev Row := ℚ × Component
private def factor (r : Row) := r.1 / r.2.probability
private def eligible (r : Row) : Bool := decide (0 ≤ r.1 ∧ 0 ≤ r.2.probability ∧
  r.2.probability ≤ 1 ∧ (r.1 = 0 ∨ 0 < r.2.probability))

private def total (rs : List Row) (get : Bands → Band) :=
  weightedBand rs factor fun r => get r.2.masses

def worldBands (rs : List Row) : Option Bands :=
  if (rs.map Prod.fst).sum = 1 ∧ rs.all eligible = true then
    some ⟨total rs Bands.evidence,total rs Bands.event,total rs Bands.complement⟩
  else none

private theorem dataOf {n} {w : World n} {withheld event first second band c}
    (run : component w withheld event first second band = some c) :
    ∃ base lag, physicalDomain w.box w.restrictions = some base ∧ base.verified = true ∧
      0 < base.integral [] ∧ orderLag? w (some (first,second)) = some (some lag) ∧
      (clipBand base lag band).verified = true ∧ c.band = band ∧
      c.probability = (clipBand base lag band).integral [] / base.integral [] ∧
      worldMasses w withheld event first second band = some c.masses := by
  unfold component at run
  obtain ⟨m,issued,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨base,lag,out,built,ok,registered,integrated,verified,_⟩ := CoupledLagWindowMeasure.inputs issued
  have result : (⟨band,(clipBand base lag band).integral [] / base.integral [],m⟩ : Component) = c := by
    simpa [built,registered] using rest
  subst c
  have clipped := List.all_eq_true.mp verified (clipBand base lag band)
    (CalibratedPolygonPosterior.integrate_records integrated (by simp))
  exact ⟨base,lag,built,ok,(CalibratedPolygonPosterior.integrate_valid integrated).1,registered,
    clipped,rfl,rfl,issued⟩

theorem component_band {n} {w : World n} {withheld event first second band c}
    (run : component w withheld event first second band = some c) : c.band = band := by
  obtain ⟨_,_,_,_,_,_,_,same,_,_⟩ := dataOf run
  exact same

theorem component_clocks {n} (w : World n) (withheld : List String) (event : Band)
    (first second : String) (band : Band) {c : Component}
    (run : component w withheld event first second band = some c) : ∃ a b, NamedClocks w first second a b := by
  obtain ⟨_,_,_,_,_,found,_⟩ := dataOf run
  obtain ⟨_,a,b,named,_⟩ := CoupledPosteriorPhysicalOrder.clock_pair found
  exact ⟨a,b,named⟩

noncomputable section

theorem component_masses {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (band : Band) (m : WorldModel w withheld)
    (a b : Clock) (named : NamedClocks w first second a b) {c : Component}
    (run : component w withheld event first second band = some c) :
    CoupledLagWindowMeasure.PhysicalMasses m event a b band c.masses := by
  obtain ⟨_,_,_,_,_,_,_,_,_,issued⟩ := dataOf run
  exact CoupledLagWindowMeasure.named_world_masses w hn withheld event first second band m a b named issued

/-- The geometric fraction is the actual prior probability, including for a
singleton lag with positive mass and a lower-dimensional section with zero mass. -/
theorem component_probability {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (band : Band) (a b : Clock)
    (named : NamedClocks w first second a b) {c : Component}
    (run : component w withheld event first second band = some c) :
    originalPrior w (lagSet a b band) = ENNReal.ofReal (c.probability : ℝ) := by
  obtain ⟨base,lag,built,ok,pos,found,verified,_,ratio,_⟩ := dataOf run
  obtain ⟨ne,_,_,_⟩ := CoupledPosteriorPhysicalOrder.clock_pair found
  have same : lag = ageLag n a b := by
    obtain ⟨p,q,hp,hq,dp,dq,rfl,rfl⟩ := named
    simpa [orderLag?,ne,hp,hq,dp,dq] using found.symm
  subst lag
  let cut := clipBand base (ageLag n a b) band
  let s := lagSet (n := n) a b band
  have hm : MeasurableSet s := CoupledLagWindowMeasure.lagSet_measurable n a b band
  have region : domain cut.rows = domain base.rows ∩ clocks ⁻¹' s := by
    rw [show cut = clipBand base (ageLag n a b) band from rfl,AffineEventIntegral.clipBand_domain]
    ext x
    change (x ∈ domain base.rows ∧ ProxyCalibration.inside band ((ageLag n a b).realValue x)) ↔
      (x ∈ domain base.rows ∧ ProxyCalibration.inside band (b.value (clocks x : Fin n → ℝ) - a.value (clocks x)))
    rw [CoupledPosteriorOriginals.original_lag_value hn]
  letI := CoupledPosteriorMeasure.prior_is_probability w hn built ok pos
  have value : (originalPrior w).real s = (c.probability : ℝ) := by
    rw [ratio,Rat.cast_div,Measure.real,← CoupledPosteriorPrior.mapped_uniform_prior w hn built,
      Measure.map_apply (CoupledPosteriorDomain.clocks_continuous n).measurable hm,
      CalibratedPosteriorMeasure.uniformPrior,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply ((CoupledPosteriorDomain.clocks_continuous n).measurable hm),
      inter_comm (clocks ⁻¹' s) (domain base.rows),← region,ENNReal.toReal_mul,ENNReal.toReal_inv]
    change (volume.real (domain base.rows))⁻¹ * volume.real (domain cut.rows) = _ / _
    rw [← Region.area_sound ok,← Region.area_sound verified,div_eq_mul_inv,mul_comm]
  calc
    originalPrior w s = ENNReal.ofReal ((originalPrior w).real s) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = _ := congrArg ENNReal.ofReal value

def conditionalPrior {n} (w : World n) (a b : Clock) (band : Band) : Measure (Fin n → ℝ) :=
  (originalPrior w (lagSet a b band))⁻¹ • (originalPrior w).restrict (lagSet a b band)

theorem conditional_probability {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (band : Band) (a b : Clock)
    (named : NamedClocks w first second a b) {c : Component}
    (run : component w withheld event first second band = some c) (positive : 0 < c.probability) :
    IsProbabilityMeasure (conditionalPrior w a b band) := by
  have prob := component_probability w hn withheld event first second band a b named run
  constructor
  rw [conditionalPrior,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,prob]
  exact ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (by exact_mod_cast positive)))
    ENNReal.ofReal_ne_top

/-- One component's fitted masses under its normalized original lag-window prior. -/
def conditionalBands (c : Component) : Bands :=
  let scale := CalibratedPosteriorBounds.scaleBand (1 / c.probability)
  ⟨scale c.masses.evidence,scale c.masses.event,scale c.masses.complement⟩

theorem conditional_integral {n} {w : World n} (a b : Clock) (c : Component)
    (volume : originalPrior w (lagSet a b c.band) = ENNReal.ofReal (c.probability : ℝ))
    (positive : 0 < c.probability) (g : (Fin n → ℝ) → ℝ) {s : Set (Fin n → ℝ)}
    (measured : MeasurableSet s) :
    (∫ z in s, g z ∂conditionalPrior w a b c.band) =
      ((1 / c.probability : ℚ) : ℝ) * ∫ z in lagSet a b c.band ∩ s, g z ∂originalPrior w := by
  have hp : (0 : ℝ) ≤ c.probability := by exact_mod_cast positive.le
  rw [conditionalPrior,Measure.restrict_smul,Measure.restrict_restrict measured,volume,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp,
    Rat.cast_div,Rat.cast_one,one_div,inter_comm s (lagSet a b c.band)]

theorem conditional_bounds {n} (w : World n) (hn : n = 1 ∨ n = 2) (held : List String)
    (event : Band) (first second : String) (band : Band) (m : WorldModel w held)
    (a b : Clock) (named : NamedClocks w first second a b) {c : Component}
    (run : component w held event first second band = some c)
    (positive : 0 < c.probability)
    (lower : 0 ≤ c.masses.evidence.1 ∧ 0 ≤ c.masses.event.1 ∧ 0 ≤ c.masses.complement.1) :
    let μ := conditionalPrior w a b c.band
    let target := targetSet m event
    let e := ∫ z, physicalLikelihood m z ∂μ
    let y := ∫ z in target, physicalLikelihood m z ∂μ
    let o := ∫ z in targetᶜ, physicalLikelihood m z ∂μ
    MassBound (conditionalBands c).evidence e ∧ MassBound (conditionalBands c).event y ∧
      MassBound (conditionalBands c).complement o ∧ e = y + o := by
  have same := component_band run
  have geom := component_probability w hn held event first second band a b named run
  have probability : originalPrior w (lagSet a b c.band) = ENNReal.ofReal (c.probability : ℝ) := by
    simpa only [same] using geom
  have mass := component_masses w hn held event first second band m a b named run
  obtain ⟨_,_,_,_,_,_,_,_,_,raw⟩ := dataOf run
  have partition := CoupledLagWindowMeasure.named_world_partition w hn held event first second band m a b named raw
  have scale : 0 ≤ 1 / c.probability := div_nonneg (by norm_num) positive.le
  have eBound := (show MassBound c.masses.evidence (physicalMass m (lagSet a b band)) from
    ⟨lower.1,mass.1.1,mass.1.2⟩).scale scale
  have yBound := (show MassBound c.masses.event (physicalMass m (lagSet a b band ∩ targetSet m event)) from
    ⟨lower.2.1,mass.2.1.1,mass.2.1.2⟩).scale scale
  have oBound := (show MassBound c.masses.complement (physicalMass m (lagSet a b band ∩ (targetSet m event)ᶜ)) from
    ⟨lower.2.2,mass.2.2.1,mass.2.2.2⟩).scale scale
  have measured := CoupledLagWindowMeasure.targetSet_measurable m event
  have eventMass := conditional_integral a b c probability positive (physicalLikelihood m) measured
  have otherMass := conditional_integral a b c probability positive (physicalLikelihood m) measured.compl
  have evidenceMass := conditional_integral a b c probability positive (physicalLikelihood m) MeasurableSet.univ
  simp only [Measure.restrict_univ,inter_univ] at evidenceMass
  dsimp only
  rw [evidenceMass,eventMass,otherMass]
  simp only [same]
  have window' := CoupledLagWindowMeasure.lagSet_measurable n a b band
  simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,integral_indicator window',
    integral_indicator (window'.inter measured),integral_indicator (window'.inter measured.compl)] at eBound yBound oBound partition
  refine ⟨eBound,yBound,oBound,?_⟩
  rw [partition,mul_add]

/-- Normalize a checked order event and its complement inside one original
window. The sum stays the fitted likelihood of that same window. -/
theorem conditional_order_bounds {n} (w : World n) (hn : n = 1 ∨ n = 2) (held : List String)
    (event : Band) (first second : String) (band : Band) (m : WorldModel w held)
    (a b : Clock) (named : NamedClocks w first second a b) {c : Component}
    (run : component w held event first second band = some c) (positive : 0 < c.probability)
    (table : OrderTable) (ok : orderTableOK w held event first second [band] table = true) (d : Direction) :
    let μ := conditionalPrior w a b band
    let s := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
    let scale := CalibratedPosteriorBounds.scaleBand (1 / c.probability)
    let bands := orderPair table band d
    let y := ∫ z in s, physicalLikelihood m z ∂μ
    let o := ∫ z in sᶜ, physicalLikelihood m z ∂μ
    MassBound (scale bands.1) y ∧ MassBound (scale bands.2) o ∧ (∫ z, physicalLikelihood m z ∂μ) = y + o := by
  have same := component_band run
  have geom := component_probability w hn held event first second band a b named run
  have probability : originalPrior w (lagSet a b c.band) = ENNReal.ofReal (c.probability : ℝ) := by
    simpa only [same] using geom
  have rawBounds := CoupledLagWindowMeasure.checked_window_order w hn held event first second m a b named ok
    (by simp : band ∈ [band]) d
  obtain ⟨_,_,_,_,_,_,_,_,_,raw⟩ := dataOf run
  let s := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
  have measured := CoupledPosteriorPhysicalOrder.clockEvent_measurable n d a b
  have partition := CoupledLagWindowMeasure.window_partition w hn held event first second band m a b s measured raw
  have scale : 0 ≤ 1 / c.probability := div_nonneg (by norm_num) positive.le
  have yBound := rawBounds.1.scale scale
  have oBound := rawBounds.2.scale scale
  have eventMass := conditional_integral a b c probability positive (physicalLikelihood m) measured
  have otherMass := conditional_integral a b c probability positive (physicalLikelihood m) measured.compl
  have evidenceMass := conditional_integral a b c probability positive (physicalLikelihood m) MeasurableSet.univ
  simp only [Measure.restrict_univ,inter_univ] at evidenceMass
  simp only [same] at evidenceMass eventMass otherMass
  dsimp only
  rw [evidenceMass,eventMass,otherMass]
  have window := CoupledLagWindowMeasure.lagSet_measurable n a b band
  dsimp only [s] at partition
  simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,integral_indicator window,
    integral_indicator (window.inter measured),integral_indicator (window.inter measured.compl)] at yBound oBound partition
  refine ⟨yBound,oBound,?_⟩
  rw [partition,mul_add]

def partMeasure {n} (w : World n) (a b : Clock) (r : Row) : Measure (Fin n → ℝ) :=
  ENNReal.ofReal (factor r : ℝ) • (originalPrior w).restrict (lagSet a b r.2.band)

/-- The sum retains multiplicity when distinct registered windows overlap. -/
def priorMeasure {n} (w : World n) (a b : Clock) : List Row → Measure (Fin n → ℝ)
  | [] => 0
  | r :: rs => partMeasure w a b r + priorMeasure w a b rs

/-- Interval integrations stored in these records have no effect on the prior. -/
def sameWindow (a b : Row) : Prop :=
  a.1 = b.1 ∧ a.2.band = b.2.band ∧ a.2.probability = b.2.probability

theorem priorMeasure_same_inputs {n} {a b : World n} (original : originalPrior a = originalPrior b)
    (first second : Clock) {left right : List Row} (windows : List.Forall₂ sameWindow left right) :
    priorMeasure a first second left = priorMeasure b first second right := by
  induction windows with
  | nil => rfl
  | cons matched _ tail =>
    obtain ⟨weight,band,area⟩ := matched
    simp only [priorMeasure,partMeasure,factor,original,weight,band,area,tail]

theorem conditional_component {n} (w : World n) (a b : Clock) (r : Row)
    (registered : originalPrior w (lagSet a b r.2.band) = ENNReal.ofReal (r.2.probability : ℝ))
    (admitted : r.1 = 0 ∨ 0 < r.2.probability) :
    partMeasure w a b r = ENNReal.ofReal (r.1 : ℝ) • conditionalPrior w a b r.2.band := by
  rcases admitted with hz | hp
  · simp [partMeasure,factor,hz]
  · have positive : (0 : ℝ) < r.2.probability := by exact_mod_cast hp
    rw [partMeasure,conditionalPrior,factor,Rat.cast_div,ENNReal.ofReal_div_of_pos positive,div_eq_mul_inv,
      registered,smul_smul]

private theorem weights {rs out} (ok : worldBands rs = some out) :
    (rs.map Prod.fst).sum = 1 ∧ (∀ r ∈ rs, eligible r = true) ∧
    (⟨total rs Bands.evidence,total rs Bands.event,total rs Bands.complement⟩ : Bands) = out := by
  unfold worldBands at ok
  split at ok
  · rename_i valid
    exact ⟨valid.1,List.all_eq_true.mp valid.2,Option.some.inj ok⟩
  · cases ok

private theorem factor_nonnegative {r : Row} (ok : eligible r = true) : 0 ≤ factor r := by
  have legal : 0 ≤ r.1 ∧ 0 ≤ r.2.probability ∧ r.2.probability ≤ 1 ∧ (r.1 = 0 ∨ 0 < r.2.probability) :=
    of_decide_eq_true ok
  exact div_nonneg legal.1 legal.2.1

private theorem total_univ {n} (w : World n) (a b : Clock) (rs : List Row)
    (admitted : ∀ r ∈ rs, eligible r = true)
    (registered : ∀ r ∈ rs, originalPrior w (lagSet a b r.2.band) = ENNReal.ofReal (r.2.probability : ℝ)) :
    priorMeasure w a b rs univ = ENNReal.ofReal (((rs.map Prod.fst).sum : ℚ) : ℝ) := by
  induction rs with
  | nil => simp [priorMeasure]
  | cons r rs ih =>
    have valid (q : Row) (hq : q ∈ r :: rs) : 0 ≤ q.1 ∧ 0 ≤ q.2.probability ∧ q.2.probability ≤ 1 ∧
        (q.1 = 0 ∨ 0 < q.2.probability) := of_decide_eq_true (admitted q hq)
    have head := valid r (by simp)
    have sign : (0 : ℝ) ≤ factor r := by exact_mod_cast factor_nonnegative (admitted r (by simp))
    have hhead : (partMeasure w a b r) univ = ENNReal.ofReal (r.1 : ℝ) := by
      rw [partMeasure,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,registered r (by simp),
        ← ENNReal.ofReal_mul sign]
      congr 1
      rcases head.2.2.2 with h | h
      · simp [factor,h]
      · change (((r.1 / r.2.probability : ℚ) : ℝ) * (r.2.probability : ℝ)) = (r.1 : ℝ)
        exact_mod_cast div_mul_cancel₀ r.1 (ne_of_gt h)
    have sumPos : (0 : ℚ) ≤ (rs.map Prod.fst).sum := List.sum_nonneg fun q hq => by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact (valid p (List.mem_cons_of_mem _ hp)).1
    have hr : (0 : ℝ) ≤ r.1 := by exact_mod_cast head.1
    have ht : (0 : ℝ) ≤ (rs.map Prod.fst).sum := by exact_mod_cast sumPos
    rw [priorMeasure,Measure.add_apply,hhead,ih (fun q h => admitted q (by simp [h]))
      (fun q h => registered q (by simp [h]))]
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,ENNReal.ofReal_add hr ht]

theorem world_probability {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (a b : Clock) (named : NamedClocks w first second a b)
    (rs : List Row) (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out : Bands} (ok : worldBands rs = some out) : IsProbabilityMeasure (priorMeasure w a b rs) := by
  obtain ⟨one,valid,_⟩ := weights ok
  constructor
  rw [total_univ w a b rs valid (fun r hr => component_probability w hn withheld event first second r.2.band
    a b named (recovered r hr)),one]
  simp

/-- The product of the registered fitted reading densities is nonnegative on every assignment. -/
theorem likelihood_nonnegative {n} {w : World n} {withheld : List String}
    (m : WorldModel w withheld) (z : Fin n → ℝ) : 0 ≤ physicalLikelihood m z :=
  CalibratedPosteriorMeasure.registeredLikelihood_nonnegative
    (CoupledPosteriorMeasure.registeredSensors w withheld) m.calibrated z

/-- The product of the instrument peaks dominates the physical likelihood globally. -/
theorem likelihood_integrable {n} {w : World n} {withheld : List String}
    (m : WorldModel w withheld) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] :
    Integrable (physicalLikelihood m) μ :=
  CalibratedPosteriorMeasure.registeredLikelihood_integrable_of_finite μ
    (CoupledPosteriorMeasure.registeredSensors w withheld) m.calibrated
    (CoupledPosteriorMeasure.likelihood_measurable m).aemeasurable

theorem world_likelihood_integrable {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (m : WorldModel w withheld) (a b : Clock)
    (named : NamedClocks w first second a b) (rs : List Row)
    (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out : Bands} (ok : worldBands rs = some out) : Integrable (physicalLikelihood m) (priorMeasure w a b rs) := by
  letI := world_probability w hn withheld event first second a b named rs recovered ok
  exact likelihood_integrable m _

private theorem integral_bounds {n} (w : World n) (a b : Clock) (rs : List Row)
    (get : Row → Band) (f : (Fin n → ℝ) → ℝ) (fi : Integrable f (originalPrior w))
    (admitted : ∀ r ∈ rs, eligible r = true)
    (inside : ∀ r ∈ rs, ProxyCalibration.inside (get r)
      (∫ z in lagSet a b r.2.band, f z ∂originalPrior w)) :
    Integrable f (priorMeasure w a b rs) ∧
      ProxyCalibration.inside (weightedBand rs factor get) (∫ z, f z ∂priorMeasure w a b rs) := by
  induction rs with
  | nil => simp [priorMeasure,total,weightedBand,ProxyCalibration.inside]
  | cons r rs ih =>
    obtain ⟨it,bt⟩ := ih (fun q h => admitted q (by simp [h])) (fun q h => inside q (by simp [h]))
    have ir : Integrable f (partMeasure w a b r) := fi.integrableOn.smul_measure ENNReal.ofReal_ne_top
    have sign : (0 : ℝ) ≤ factor r := by exact_mod_cast factor_nonnegative (admitted r (by simp))
    have bound := inside r (by simp)
    refine ⟨ir.add_measure it,?_⟩
    rw [priorMeasure,integral_add_measure ir it,partMeasure,integral_smul_measure,
      ENNReal.toReal_ofReal sign,smul_eq_mul]
    constructor
    · simpa [total,weightedBand] using add_le_add (mul_le_mul_of_nonneg_left bound.1 sign) bt.1
    · simpa [total,weightedBand] using add_le_add (mul_le_mul_of_nonneg_left bound.2 sign) bt.2

private theorem original_integrable {n} {w : World n} {withheld event first second}
    (m : WorldModel w withheld) (hn : n = 1 ∨ n = 2) {rs : List Row}
    (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out} (ok : worldBands rs = some out) : Integrable (physicalLikelihood m) (originalPrior w) := by
  cases rs with
  | nil => have impossible := (weights ok).1; norm_num at impossible
  | cons r rs =>
    obtain ⟨base,_,built,verified,positive,_⟩ := dataOf (recovered r (by simp))
    exact CoupledPosteriorMeasure.physical_likelihood_integrable m hn built verified positive

def orderBands (table : OrderTable) (rs : List Row) (d : Direction) : Band × Band :=
  let each := fun r : Row => orderPair table r.2.band d
  (weightedBand rs factor (fun r => (each r).1),weightedBand rs factor (fun r => (each r).2))

/-- Use the same registered component probabilities and window normalizers on
both sides of the original clock event. Coincident components remain separate
terms, even when their order integrals are identical. -/
theorem world_order_bands {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (m : WorldModel w withheld) (a b : Clock)
    (named : NamedClocks w first second a b) (rs : List Row)
    (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out : Bands} (ok : worldBands rs = some out) (table : OrderTable)
    (checked : orderTableOK w withheld event first second (rs.map fun r => r.2.band) table = true) (d : Direction) :
    let s := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
    let μ := priorMeasure w a b rs
    let bands := orderBands table rs d
    MassBound bands.1 (∫ z in s, physicalLikelihood m z ∂μ) ∧
      MassBound bands.2 (∫ z in sᶜ, physicalLikelihood m z ∂μ) := by
  let s := CoupledPosteriorPhysicalOrder.clockEvent (n := n) d a b
  let get := fun r : Row => orderPair table r.2.band d
  let f := physicalLikelihood m
  have admissible := (weights ok).2.1
  have fi := original_integrable m hn recovered ok
  have ms := CoupledPosteriorPhysicalOrder.clockEvent_measurable n d a b
  have localData (r : Row) (present : r ∈ rs) :
      MassBound (get r).1 (physicalMass m (lagSet a b r.2.band ∩ s)) ∧
      MassBound (get r).2 (physicalMass m (lagSet a b r.2.band ∩ sᶜ)) :=
    CoupledLagWindowMeasure.checked_window_order w hn withheld event first second m a b named checked
      (List.mem_map.mpr ⟨r,present,rfl⟩) d
  have side (t : Set (Fin n → ℝ)) (mt : MeasurableSet t) (field : Row → Band)
      (enclosed : ∀ r ∈ rs, MassBound (field r) (physicalMass m (lagSet a b r.2.band ∩ t))) :
      MassBound (weightedBand rs factor field) (∫ z in t, f z ∂priorMeasure w a b rs) := by
    have lo : 0 ≤ (weightedBand rs factor field).1 := List.sum_nonneg fun q hq => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact mul_nonneg (factor_nonnegative (admissible r hr)) (enclosed r hr).nonnegative
    have each (r : Row) (present : r ∈ rs) :
        ProxyCalibration.inside (field r) (∫ z in lagSet a b r.2.band, t.indicator f z ∂originalPrior w) := by
      rw [setIntegral_indicator mt]
      have bound := enclosed r present
      simp only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,
        integral_indicator ((CoupledLagWindowMeasure.lagSet_measurable n a b r.2.band).inter mt)] at bound
      exact ⟨bound.lower,bound.upper⟩
    rw [← integral_indicator (f := f) mt]
    have h := (integral_bounds w a b rs field (t.indicator f) (fi.indicator mt) admissible each).2
    exact ⟨lo,h.1,h.2⟩
  exact ⟨side s ms (fun r => (get r).1) (fun r hr => (localData r hr).1),
    side sᶜ ms.compl (fun r => (get r).2) (fun r hr => (localData r hr).2)⟩

theorem world_sound {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (m : WorldModel w withheld) (a b : Clock)
    (named : NamedClocks w first second a b) (rs : List Row)
    (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out : Bands} (ok : worldBands rs = some out) :
    IsProbabilityMeasure (priorMeasure w a b rs) ∧
      ProxyCalibration.inside out.evidence (∫ z, physicalLikelihood m z ∂priorMeasure w a b rs) ∧
      ProxyCalibration.inside out.event (∫ z in targetSet m event, physicalLikelihood m z ∂priorMeasure w a b rs) ∧
      ProxyCalibration.inside out.complement (∫ z in (targetSet m event)ᶜ, physicalLikelihood m z ∂priorMeasure w a b rs) := by
  obtain ⟨one,valid,rfl⟩ := weights ok
  have measured := CoupledLagWindowMeasure.targetSet_measurable m event
  have physical (r : Row) (hr : r ∈ rs) := component_masses w hn withheld event first second r.2.band
    m a b named (recovered r hr)
  have fi := original_integrable m hn recovered ok
  have localMass (r : Row) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
      (∫ z in lagSet a b r.2.band, s.indicator (physicalLikelihood m) z ∂originalPrior w) =
        physicalMass m (lagSet a b r.2.band ∩ s) := by
    rw [setIntegral_indicator hs]; exact (integral_indicator
      ((CoupledLagWindowMeasure.lagSet_measurable n a b r.2.band).inter hs)).symm
  refine ⟨world_probability w hn withheld event first second a b named rs recovered ok,?_,?_,?_⟩
  · refine (integral_bounds w a b rs (fun r => r.2.masses.evidence) (physicalLikelihood m) fi valid ?_).2
    intro r hr
    simpa only [physicalMass,CoupledPosteriorPhysicalOrder.physicalMass,
      integral_indicator (CoupledLagWindowMeasure.lagSet_measurable n a b r.2.band)] using (physical r hr).1
  · rw [← integral_indicator measured]
    exact (integral_bounds w a b rs (fun r => r.2.masses.event) _ (fi.indicator measured) valid
      (fun r hr => (localMass r _ measured).symm ▸ (physical r hr).2.1)).2
  · rw [← integral_indicator measured.compl]
    exact (integral_bounds w a b rs (fun r => r.2.masses.complement) _ (fi.indicator measured.compl) valid
      (fun r hr => (localMass r _ measured.compl).symm ▸ (physical r hr).2.2)).2

theorem world_partition {n} (w : World n) (hn : n = 1 ∨ n = 2) (withheld : List String)
    (event : Band) (first second : String) (m : WorldModel w withheld) (a b : Clock)
    (named : NamedClocks w first second a b) (rs : List Row)
    (recovered : ∀ r ∈ rs, component w withheld event first second r.2.band = some r.2)
    {out : Bands} (ok : worldBands rs = some out) :
    (∫ z, physicalLikelihood m z ∂priorMeasure w a b rs) =
      (∫ z in targetSet m event, physicalLikelihood m z ∂priorMeasure w a b rs) +
      ∫ z in (targetSet m event)ᶜ, physicalLikelihood m z ∂priorMeasure w a b rs := by
  have fi := world_likelihood_integrable w hn withheld event first second m a b named rs recovered ok
  exact (integral_add_compl (CoupledLagWindowMeasure.targetSet_measurable m event) fi).symm

#print axioms component_clocks
#print axioms component_probability
#print axioms component_masses
#print axioms conditional_probability
#print axioms conditional_bounds
#print axioms conditional_order_bounds
#print axioms conditional_component
#print axioms world_probability
#print axioms likelihood_nonnegative
#print axioms likelihood_integrable
#print axioms world_likelihood_integrable
#print axioms world_sound
#print axioms world_order_bands
#print axioms world_partition
end
end SciCert.UQ.CoupledChronologyPrior
