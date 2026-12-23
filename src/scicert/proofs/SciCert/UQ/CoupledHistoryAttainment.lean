import SciCert.UQ.CoupledHistorySignals
import SciCert.UQ.CoupledHistoryConflict
import SciCert.UQ.ProxyPrediction

/-! Sufficient conditions for actual simultaneous instrument readings along
one original ODE solution. Structural input offsets are existential choices;
solver and chronology errors enclose the physical signal at offset zero. -/
namespace SciCert.UQ.CoupledHistoryAttainment

open SciCert.Statistics
open AffineFeasibility (Fits PointOK point_sound)
open AffineProjection (value Interval covers normalize)
open ContinuousForwardOriginals (InBox)
open CoupledHistoryOriginals (World Channel signal canonical_signal_enclosed)
open CoupledHistoryConflict (SensorOf assignment)
open CoupledHistoryFlow (Law Box Probe)
open ProxyCalibration (inside widen)
open scoped BigOperators

variable {n m : Nat} {law : Law n m} {box : Box n} {start h : ℚ} {steps : Nat}

theorem canonical_reduction_enclosed (p : Probe law box start h steps) (z : Fin n → ℝ)
    (hz : InBox box z) (hs : 0 ≤ p.structural) :
    |signal p z (law.trajectory z) 0 - value n p.response.base p.response.coefficients z| ≤
      ((p.response.radius - p.structural : ℚ) : ℝ) := by
  have nonnegative : 0 ≤ (p.structural : ℝ) := by exact_mod_cast hs
  have plus := (abs_le.mp (canonical_signal_enclosed p z hz (p.structural : ℝ)
    (by rw [abs_of_nonneg nonnegative]))).2
  have minus := (abs_le.mp (canonical_signal_enclosed p z hz (-(p.structural : ℝ))
    (by rw [abs_neg,abs_of_nonneg nonnegative]))).1
  simp only [signal, add_zero, abs_le, Rat.cast_sub] at plus minus ⊢
  constructor <;> linarith

private def structuralBands (c : Channel law box start h steps) : List Interval :=
  normalize ((c.calibration.components.filter (fun p => decide (p.1 ≤ p.2))).map
    (fun p => widen p c.probe.structural))

private def erode (r : ℚ) (p : Interval) : Interval := (p.1+r,p.2-r)

/-- Merge after adding the selectable structural radius so a physical signal
may move between overlapping original inverse components as the solver
remainder varies. Erosion then works on each entire connected component. -/
def safeBands (c : Channel law box start h steps) : List Interval :=
  ((structuralBands c).map (erode (c.response.radius-c.probe.structural))).filter fun p => decide (p.1 ≤ p.2)

def safeSensor (c : Channel law box start h steps) : CalibratedProjection.Sensor :=
  ⟨c.response.base,c.response.coefficients,safeBands c⟩

def safeFits (c : Channel law box start h steps) (z : Fin n → ℝ) : Prop :=
  covers (value n c.response.base c.response.coefficients z) (safeBands c)

theorem safe_compatible (c : Channel law box start h steps) (z : Fin n → ℝ) (hz : InBox box z)
    (fit : safeFits c z) : c.compatible z (law.trajectory z) := by
  let nominal := value n c.response.base c.response.coefficients z
  let actual := signal c.probe z (law.trajectory z) 0
  have bound : |actual-nominal| ≤ ((c.response.radius-c.probe.structural : ℚ) : ℝ) :=
    canonical_reduction_enclosed c.probe z hz c.structuralNonnegative
  obtain ⟨band,member,position⟩ := (ProxyPrediction.covers_iff nominal (safeBands c)).mp fit
  obtain ⟨whole,hwhole,eq⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  subst band
  have inWhole : inside whole actual := by
    obtain ⟨low,high⟩ := position
    obtain ⟨left,right⟩ := abs_le.mp bound
    simp only [erode,Rat.cast_add,Rat.cast_sub] at low high left right
    exact ⟨by linarith,by linarith⟩
  have structural := (ProxyPrediction.covers_iff actual (structuralBands c)).mpr ⟨whole,hwhole,inWhole⟩
  rw [structuralBands,AffineProjection.covers_normalize,ProxyPrediction.covers_iff] at structural
  obtain ⟨wide,hwide,hit⟩ := structural
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp hwide
  have valid := List.mem_filter.mp member
  obtain ⟨input,insideInput,distance⟩ := (ProxyPrediction.widen_iff original c.probe.structural
    (of_decide_eq_true valid.2) c.structuralNonnegative actual).mp hit
  have inputCover := (ProxyPrediction.covers_iff input c.calibration.components).mpr ⟨original,valid.1,insideInput⟩
  have ages := ContinuousForwardOriginals.affine_age_bounds c.probe.age box z hz
  refine ⟨⟨(by exact_mod_cast c.ageLo : (c.calibration.ageBand.1 : ℝ) ≤
    ((c.probe.age.range n box).1 : ℝ)).trans ages.1, ages.2.trans (by exact_mod_cast c.ageHi)⟩,
    input-actual,by rw [abs_sub_comm]; exact distance,?_⟩
  have aligned : signal c.probe z (law.trajectory z) (input-actual) = input := by
    simp only [actual,signal,add_zero]
    ring
  rw [aligned]
  exact (ProxyCalibrationOriginals.components_reading_iff c.calibration input).mp inputCover

private def selected (b : Option Interval) (q : ℚ) : Bool :=
  match b with
  | some band => decide (band.1 ≤ q ∧ q ≤ band.2)
  | none => false

private theorem selected_sound {b : Option Interval} {q : ℚ} (h : selected b q = true) :
    ∃ p, b = some p ∧ inside p (q : ℝ) := by
  cases b with
  | none => simp [selected] at h
  | some p =>
    have bounds : p.1 ≤ q ∧ q ≤ p.2 := of_decide_eq_true h
    exact ⟨p,rfl,by exact_mod_cast bounds.1,by exact_mod_cast bounds.2⟩

def individualWitness (w : World n) (c : SensorOf w) (p : List ℚ) (index : Nat) (q : ℚ) : Bool :=
  WindowEvent.verifies n w.prior [] c.response.base c.response.coefficients p q &&
    selected (safeBands c)[index]? q

theorem individual_witness (w : World n) (c : SensorOf w) (p : List ℚ) (index : Nat) (q : ℚ)
    (hw : individualWitness w c p index q = true) :
    Fits n w.prior (assignment n p) ∧ w.law.Physical w.h w.steps (assignment n p) (w.law.trajectory (assignment n p)) ∧
      c.compatible (assignment n p) (w.law.trajectory (assignment n p)) := by
  have verify := Bool.and_eq_true_iff.mp hw
  have point := WindowEvent.verifies_sound verify.1
  obtain ⟨band,atIndex,hit⟩ := selected_sound verify.2
  refine ⟨point.1.1,(w.law.physical_iff_equation w.h w.steps _ _ w.positiveStep).mpr
    (w.law.trajectory_equation _ _),safe_compatible c _ (w.in_box _ point.1.1) ?_⟩
  apply (ProxyPrediction.covers_iff _ _).mpr
  rw [← point.2] at hit
  exact ⟨band,List.mem_of_getElem? atIndex,hit⟩

theorem individual_exists (w : World n) (c : SensorOf w) (p : List ℚ) (index : Nat) (q : ℚ)
    (hw : individualWitness w c p index q = true) : CoupledHistoryConflict.individual w c :=
  ⟨assignment n p,w.law.trajectory (assignment n p),individual_witness w c p index q hw⟩

private def branchBand (w : World n) (indices : List Nat) (j : Fin w.channels.length) : Option Interval := do
  let i ← indices[j.val]?
  (safeBands (w.channels.get j))[i]?

/-- A fixed index for each original channel makes the feasible restrictions
closed affine inequalities in the one nuisance assignment shared by all probes. -/
def branchFits (w : World n) (indices : List Nat) (z : Fin n → ℝ) : Prop :=
  Fits n w.prior z ∧ indices.length = w.channels.length ∧ ∀ j : Fin w.channels.length,
    ∃ p, branchBand w indices j = some p ∧
      inside p (value n (w.channels.get j).response.base (w.channels.get j).response.coefficients z)

def branchPointOK (w : World n) (indices : List Nat) (p : List ℚ) : Bool :=
  decide (PointOK n w.prior p ∧ indices.length = w.channels.length ∧ ∀ j : Fin w.channels.length,
    selected (branchBand w indices j)
      (WindowEvent.atPoint n (w.channels.get j).response.base (w.channels.get j).response.coefficients p) = true)

theorem branch_point_sound (w : World n) (indices : List Nat) (p : List ℚ)
    (pass : branchPointOK w indices p = true) : branchFits w indices (assignment n p) := by
  have ok := of_decide_eq_true pass
  refine ⟨point_sound ok.1,ok.2.1,?_⟩
  intro j
  obtain ⟨band,eq,hit⟩ := selected_sound (ok.2.2 j)
  rw [← WindowEvent.atPoint_real] at hit
  exact ⟨band,eq,hit⟩

theorem branch_compatible (w : World n) (indices : List Nat) (z : Fin n → ℝ) (hz : branchFits w indices z) :
    Fits n w.prior z ∧ w.law.Physical w.h w.steps z (w.law.trajectory z) ∧
      ∀ c ∈ w.channels, c.compatible z (w.law.trajectory z) := by
  refine ⟨hz.1,(w.law.physical_iff_equation w.h w.steps _ _ w.positiveStep).mpr (w.law.trajectory_equation _ _),?_⟩
  intro c member
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
  obtain ⟨band,chosen,hit⟩ := hz.2.2 j
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp chosen
  exact safe_compatible _ z (w.in_box _ hz.1) ((ProxyPrediction.covers_iff _ _).mpr
    ⟨band,List.mem_of_getElem? found,hit⟩)

private theorem mix_sum (c x y : Fin n → ℝ) (a b : ℝ) :
    (∑ j, c j * (a • x + b • y) j) = a * (∑ j, c j * x j) + b * (∑ j, c j * y j) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change c j * (a*x j+b*y j) = _
  ring

private theorem affine_mix (offset : ℚ) (c : List ℚ) (x y : Fin n → ℝ) (a b : ℝ) (one : a+b = 1) :
    value n offset c (a • x + b • y) = a * value n offset c x + b * value n offset c y := by
  simp only [value,mix_sum,mul_add]
  rw [add_add_add_comm,← add_mul,one,one_mul]

theorem branch_convex (w : World n) (indices : List Nat) : Convex ℝ {z | branchFits w indices z} := by
  intro x hx y hy a b ha hb one
  have mixUpper {l r bound : ℝ} (hl : l ≤ bound) (hr : r ≤ bound) : a*l+b*r ≤ bound := by
    calc
      _ ≤ a*bound+b*bound := add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hr hb)
      _ = _ := by rw [← add_mul,one,one_mul]
  have mixLower {l r bound : ℝ} (hl : bound ≤ l) (hr : bound ≤ r) : bound ≤ a*l+b*r := by
    calc
      _ = a*bound+b*bound := by rw [← add_mul,one,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hr hb)
  refine ⟨?_,hx.2.1,?_⟩
  · intro i
    rw [mix_sum]
    exact mixUpper (hx.1 i) (hy.1 i)
  · intro j
    obtain ⟨p,hp,xlow,xhigh⟩ := hx.2.2 j
    obtain ⟨q,hq,ylow,yhigh⟩ := hy.2.2 j
    have eq : p = q := Option.some.inj (hp.symm.trans hq)
    subst q
    refine ⟨p,hp,?_⟩
    rw [affine_mix _ _ x y a b one]
    exact ⟨mixLower xlow ylow,mixUpper xhigh yhigh⟩

#print axioms canonical_reduction_enclosed
#print axioms safe_compatible
#print axioms individual_witness
#print axioms branch_point_sound
#print axioms branch_compatible
#print axioms branch_convex
end SciCert.UQ.CoupledHistoryAttainment
