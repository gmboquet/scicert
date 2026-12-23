import SciCert.UQ.CoupledHistoryOriginals
import SciCert.UQ.CalibratedWorldUnion
import SciCert.UQ.WindowEvent

namespace SciCert.UQ.CoupledHistoryConflict

open SciCert.Statistics
open CoupledHistoryOriginals
open AffineFeasibility (Fits)
open AffineProjection (covers value Interval)

abbrev SensorOf {n} (w : World n) := Channel w.law w.box w.start w.h w.steps

def individual {n} (w : World n) (c : SensorOf w) : Prop :=
  ∃ z Y, Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧ c.compatible z Y

def coherent {n} (w : World n) : Prop :=
  ∃ z Y, Fits n w.prior z ∧ w.law.Physical w.h w.steps z Y ∧ ∀ c ∈ w.channels, c.compatible z Y

def individualExact {n} (w : World n) (c : SensorOf w) : Bool :=
  w.zeroDefect && (c.response.radius == 0)

def all_individuals {n} (w : World n) : Prop := ∀ c ∈ w.channels, individual w c

theorem all_individuals_of_indices {n} (w : World n)
    (each : ∀ j : Fin w.channels.length, individual w (w.channels.get j)) : all_individuals w := by
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
  exact each j

theorem coherent_iff {n} (w : World n) : coherent w ↔ ∃ y, w.realizable true y := by
  constructor
  · rintro ⟨z,Y,prior,flow,fit⟩
    refine ⟨signal w.targetProbe z Y 0,z,Y,prior,flow,fun _ => fit,0,?_,rfl⟩
    rw [abs_zero]
    exact_mod_cast w.targetStructuralNonnegative
  · rintro ⟨y,z,Y,prior,flow,fit,_⟩
    exact ⟨z,Y,prior,flow,fit rfl⟩

theorem coherent_individual {n} (w : World n) (c : SensorOf w) (inRoster : c ∈ w.channels) :
    coherent w → individual w c := by
  rintro ⟨z,Y,prior,flow,fit⟩
  exact ⟨z,Y,prior,flow,fit c inRoster⟩

/-- This exclusion uses the outer certificate only. The actual target can always be
read on any coherent physical history with zero additional target discrepancy. -/
theorem joint_excluded {n} (w : World n) (tree : CalibratedProjection.Tree)
    (ok : w.project true tree = some []) : ¬ coherent w := by
  intro viable
  obtain ⟨y,hy⟩ := (coherent_iff w).mp viable
  exact w.enclosed true tree [] ok y hy

theorem joint_inhabited {n} (w : World n) (tree : CalibratedProjection.Tree) (ranges : List Interval)
    (ok : w.project true tree = some ranges) (ex : w.exact = true)
    (occupied : CalibratedWorldUnion.occupied ranges = true) : coherent w := by
  obtain ⟨y,hy⟩ := (CalibratedWorldUnion.occupied_iff ranges).mp occupied
  exact (coherent_iff w).mpr ⟨y,(w.exact_range true tree ranges ok ex y).mpr hy⟩

theorem individual_fits_joint_conflict {n} (w : World n) (tree : CalibratedProjection.Tree)
    (ok : w.project true tree = some []) (each : all_individuals w) :
    (∀ c ∈ w.channels, individual w c) ∧ ¬ coherent w := ⟨each,joint_excluded w tree ok⟩

def nominalAt {n} (w : World n) (c : SensorOf w) (z : Fin n → ℝ) : Prop :=
  Fits n w.prior z ∧ covers (value n c.response.base c.response.coefficients z) c.sensor.bands

theorem individual_nominal {n} (w : World n) (c : SensorOf w) :
    individual w c → ∃ z, nominalAt w c z := by
  rintro ⟨z,Y,prior,flow,fit⟩
  exact ⟨z,prior,c.enclosed z Y (w.in_box z prior) flow fit⟩

/-- A specific nuisance assignment that fits this original sensor's nominal bands
is realizable at that very assignment when the registered Euler path solves the
ODE and the physical input radius is zero. Each original calibration segment
still admits precisely its registered output discrepancy. -/
theorem individual_at {n} (w : World n) (c : SensorOf w) (ex : individualExact w c = true)
    (z : Fin n → ℝ) (hz : nominalAt w c z) :
    ∃ Y, w.law.Physical w.h w.steps z Y ∧ c.compatible z Y := by
  have guard : (∀ k ∈ List.range w.steps, w.law.defect w.box w.h k = 0) ∧ c.response.radius = 0 := by
    simpa only [individualExact,World.zeroDefect,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] using ex
  have box := w.in_box z hz.1
  obtain ⟨Y,flow⟩ := w.law.exact_trajectory w.box w.h w.steps z box w.positiveStep
    (fun k hk => guard.1 k (List.mem_range.mpr hk))
  exact ⟨Y,flow,c.exact_fit z Y box flow guard.2 hz.2⟩

theorem individual_iff {n} (w : World n) (c : SensorOf w) (ex : individualExact w c = true) :
    individual w c ↔ ∃ z, nominalAt w c z := by
  refine ⟨individual_nominal w c, ?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨Y,flow,fit⟩ := individual_at w c ex z hz
  exact ⟨z,Y,hz.1,flow,fit⟩

/-- Original constrained prior projection of the single sensor's nominal input. -/
def nominalPrior {n} (w : World n) (c : SensorOf w) (tree : CalibratedProjection.Tree) :=
  CalibratedProjection.check n w.prior c.response.base c.response.coefficients 0 [] tree

def disjoint (extent : Interval) (bands : List Interval) : Bool :=
  bands.all fun b => decide (extent.2 < b.1 ∨ b.2 < extent.1)

private theorem disjoint_sound {extent : Interval} {bands : List Interval} (hd : disjoint extent bands = true)
    {x : ℝ} (hx : AffineProjection.inside x extent) : ¬ covers x bands := by
  induction bands with
  | nil => exact fun h => h
  | cons b bs ih =>
    have terms : (extent.2 < b.1 ∨ b.2 < extent.1) ∧ disjoint extent bs = true := by
      simpa only [disjoint,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] using hd
    rintro (hb | tail)
    · rcases terms.1 with before | after
      · exact (not_lt_of_ge (hb.1.trans hx.2)) (by exact_mod_cast before)
      · exact (not_lt_of_ge (hx.1.trans hb.2)) (by exact_mod_cast after)
    · exact ih terms.2 tail

theorem individual_excluded {n} (w : World n) (c : SensorOf w) (tree : CalibratedProjection.Tree)
    (extent : Interval) (hp : nominalPrior w c tree = some [extent])
    (hd : disjoint extent c.sensor.bands = true) : ¬ individual w c := by
  intro fit
  obtain ⟨z,prior,sensor⟩ := individual_nominal w c fit
  let x := value n c.response.base c.response.coefficients z
  have possible : CalibratedProjection.possible n w.prior c.response.base c.response.coefficients 0 [] x :=
    ⟨z,⟨prior,by simp⟩,by simp [x]⟩
  have covered := (CalibratedProjection.check_iff hp (le_refl 0) x).mpr possible
  have inside : AffineProjection.inside x extent := by simpa [covers] using covered
  exact disjoint_sound hd inside sensor

noncomputable def assignment (n : Nat) (p : List ℚ) : Fin n → ℝ := fun j => (AffineFeasibility.entry p j : ℝ)

private def selected (bands : List Interval) (j : Nat) (q : ℚ) : Bool :=
  match bands[j]? with
  | none => false
  | some b => decide (b.1 ≤ q ∧ q ≤ b.2)

/-- A witness includes the full shared nuisance vector, exact nominal input and the
index of a closed input component of the original calibrated reading. -/
def pointWitness {n} (w : World n) (c : SensorOf w) (p : List ℚ) (j : Nat) (q : ℚ) : Bool :=
  WindowEvent.verifies n w.prior [c.sensor] c.response.base c.response.coefficients p q &&
    selected c.sensor.bands j q

theorem point_band {n} (w : World n) (c : SensorOf w) (p : List ℚ) (j : Nat) (q : ℚ)
    (hw : pointWitness w c p j q = true) :
    ∃ b, c.sensor.bands[j]? = some b ∧ ProxyCalibration.inside b (q : ℝ) := by
  have sel := (Bool.and_eq_true_iff.mp hw).2
  cases hb : c.sensor.bands[j]? with
  | none => simp [selected,hb] at sel
  | some b =>
    have h : b.1 ≤ q ∧ q ≤ b.2 := by simpa [selected,hb] using sel
    exact ⟨b,rfl,by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem point_relaxed {n} (w : World n) (c : SensorOf w) (p : List ℚ) (j : Nat) (q : ℚ)
    (hw : pointWitness w c p j q = true) :
    nominalAt w c (assignment n p) ∧ value n c.response.base c.response.coefficients (assignment n p) = (q : ℝ) := by
  have facts := WindowEvent.verifies_sound (Bool.and_eq_true_iff.mp hw).1
  exact ⟨⟨facts.1.1,facts.1.2 c.sensor (by simp)⟩,facts.2⟩

theorem point_attained {n} (w : World n) (c : SensorOf w) (p : List ℚ) (j : Nat) (q : ℚ)
    (hw : pointWitness w c p j q = true) (ex : individualExact w c = true) :
    ∃ Y, Fits n w.prior (assignment n p) ∧ w.law.Physical w.h w.steps (assignment n p) Y ∧
      c.compatible (assignment n p) Y := by
  have fit := (point_relaxed w c p j q hw).1
  obtain ⟨Y,flow,sensor⟩ := individual_at w c ex _ fit
  exact ⟨Y,fit.1,flow,sensor⟩

theorem individual_point {n} (w : World n) (c : SensorOf w) (p : List ℚ) (j : Nat) (q : ℚ)
    (hw : pointWitness w c p j q = true) (ex : individualExact w c = true) : individual w c := by
  obtain ⟨Y,prior,flow,sensor⟩ := point_attained w c p j q hw ex
  exact ⟨assignment n p,Y,prior,flow,sensor⟩

#print axioms coherent_iff
#print axioms all_individuals_of_indices
#print axioms coherent_individual
#print axioms joint_excluded
#print axioms joint_inhabited
#print axioms individual_fits_joint_conflict
#print axioms individual_nominal
#print axioms individual_at
#print axioms individual_iff
#print axioms individual_excluded
#print axioms point_band
#print axioms point_relaxed
#print axioms point_attained
#print axioms individual_point

end SciCert.UQ.CoupledHistoryConflict
