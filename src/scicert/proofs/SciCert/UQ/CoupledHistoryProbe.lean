import SciCert.UQ.CoupledHistoryFlow
import SciCert.Statistics.AffineProjection

/-! A variable-age probe of a shared coupled trajectory. The discrepancy of its
single affine response from the Euler path is affine in time on each clipped
mesh segment for fixed nuisance coordinates. -/
namespace SciCert.UQ.CoupledHistoryFlow

open SciCert.Statistics
open ContinuousForwardOriginals (Form InBox Response)
open AffineFeasibility (entry)
open scoped BigOperators

structure Input (d : Nat) where
  state : Fin d
  age : Form
  calibration : Form
  structural : ℚ

def constant (v : ℚ) : Form := ⟨v,[]⟩
@[simp] theorem constant_value {n} (v : ℚ) (z : Fin n → ℝ) : (constant v).value z = v := by
  simp [constant,Form.value,entry]

def middle {n} (box : Box n) (f : Form) :=
  f.base + ∑ j : Fin n, entry f.coefficients j * (((box j).1+(box j).2)/2)

def stepAt (start h : ℚ) (steps : Nat) (t : ℚ) : Nat :=
  min (steps-1) ⌊(t-start)/h⌋₊

def origin (start h : ℚ) (k : Nat) := start+(k:ℚ)*h

structure Plan (n d : Nat) where
  input : Input d
  ages : ℚ × ℚ
  midpoint : ℚ
  step : Nat
  anchor : Form
  slope : ℚ
  solver : ℚ

def plan {n d} (l : Law n d) (box : Box n) (start h : ℚ) (steps : Nat) (p : Input d) : Plan n d :=
  let a := p.age.range n box
  let m := (a.1+a.2)/2
  let k := stepAt start h steps m
  let last := stepAt start h steps a.2
  ⟨p,a,m,k,l.candidate h k (m-origin start h k) p.state,middle box (l.derivative h k p.state),
    l.scale p.state * l.partialError box h last (a.2-origin start h last)⟩

def Plan.nominal {n d} (p : Plan n d) : Form :=
  let ageDelta := addScaled n p.input.age (-1) (constant p.midpoint)
  addScaled n (addScaled n p.anchor p.slope ageDelta) 1 p.input.calibration

def Plan.clip {n d} (p : Plan n d) (start h : ℚ) (k : Nat) :=
  (max p.ages.1 (origin start h k),min p.ages.2 (origin start h k+h))

def Plan.delta {n d} (p : Plan n d) (l : Law n d) (start h : ℚ) (k : Nat) (t : ℚ) :=
  addScaled n (addScaled n (l.candidate h k (t-origin start h k) p.input.state) (-1) p.anchor)
    1 (constant (-p.slope*(t-p.midpoint)))

def Plan.segmentError {n d} (p : Plan n d) (l : Law n d) (box : Box n) (start h : ℚ) (k : Nat) :=
  let c := p.clip start h k
  if c.1 ≤ c.2 then max (formBound box (p.delta l start h k c.1)) (formBound box (p.delta l start h k c.2))
  else 0

def Plan.chronology {n d} (p : Plan n d) (l : Law n d) (box : Box n) (start h : ℚ) (steps : Nat) :=
  maximum (List.ofFn fun k : Fin steps => p.segmentError l box start h k)

/-- The right-continuous step assignment permits the final horizon endpoint. -/
def Plan.upperStepOK {n d} (p : Plan n d) (start h : ℚ) (steps : Nat) : Prop :=
  let last := stepAt start h steps p.ages.2
  last < steps ∧ origin start h last ≤ p.ages.2 ∧ p.ages.2 ≤ origin start h last+h ∧
    (last+1=steps ∨ p.ages.2 < origin start h last+h)
instance {n d} (p : Plan n d) (start h : ℚ) (steps : Nat) : Decidable (p.upperStepOK start h steps) := by
  unfold Plan.upperStepOK; infer_instance

structure Probe {n d} (l : Law n d) (box : Box n) (start h : ℚ) (steps : Nat) where
  input : Input d
  step_pos : 0 < h
  horizon : 0 < steps
  stable : l.admissible h
  structural_nonneg : 0 ≤ input.structural
  low : start ≤ (input.age.range n box).1
  high : (input.age.range n box).2 ≤ start+(steps:ℚ)*h
  upperStep : (plan l box start h steps input).upperStepOK start h steps

def Law.reduceProbe? {n d} (l : Law n d) (box : Box n) (start h : ℚ) (steps : Nat)
    (i : Fin d) (age calibration : Form) (structural : ℚ) : Option (Probe l box start h steps) :=
  let p : Input d := ⟨i,age,calibration,structural⟩
  if ok : 0 < h ∧ 0 < steps ∧ l.admissible h ∧ 0 ≤ structural ∧
      start ≤ (age.range n box).1 ∧ (age.range n box).2 ≤ start+(steps:ℚ)*h ∧
      (plan l box start h steps p).upperStepOK start h steps then
    some ⟨p,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩
  else none

variable {n d : Nat} {l : Law n d} {box : Box n} {start h : ℚ} {steps : Nat}

def Probe.plan (p : Probe l box start h steps) := CoupledHistoryFlow.plan l box start h steps p.input
def Probe.state (p : Probe l box start h steps) := p.input.state
def Probe.age (p : Probe l box start h steps) := p.input.age
def Probe.calibration (p : Probe l box start h steps) := p.input.calibration
def Probe.structural (p : Probe l box start h steps) := p.input.structural
def Probe.ageMidpoint (p : Probe l box start h steps) := p.plan.midpoint
def Probe.midpointStep (p : Probe l box start h steps) := p.plan.step
def Probe.centerSlope (p : Probe l box start h steps) := p.plan.slope
def Probe.solverError (p : Probe l box start h steps) := p.plan.solver
def Probe.chronologyError (p : Probe l box start h steps) := p.plan.chronology l box start h steps
def Probe.response (p : Probe l box start h steps) : Response :=
  let f := p.plan.nominal
  ⟨f.base,f.coefficients,p.plan.ages.1,p.plan.ages.2,p.solverError+p.chronologyError,p.structural,none⟩

private theorem Probe.solver_bound (p : Probe l box start h steps) (k : Nat) (hk : k < steps)
    (nonempty : (p.plan.clip start h k).1 ≤ (p.plan.clip start h k).2) :
    l.scale p.state * l.partialError box h k ((p.plan.clip start h k).2-origin start h k) ≤ p.solverError := by
  let a := p.plan.ages.2
  let last := stepAt start h steps a
  let c := p.plan.clip start h k
  let u := c.2-origin start h k
  let v := a-origin start h last
  obtain ⟨lastOK,lo,hi,right⟩ := p.upperStep
  change origin start h last ≤ a at lo
  change a ≤ origin start h last+h at hi
  change last+1=steps ∨ a < origin start h last+h at right
  have lv : 0 ≤ v := sub_nonneg.mpr lo
  have hv : v ≤ h := by dsimp [v]; linarith
  have begins : origin start h k ≤ c.2 := (le_max_right _ _).trans nonempty
  have lu : 0 ≤ u := sub_nonneg.mpr begins
  have hu : u ≤ h := sub_le_iff_le_add.mpr (by simpa only [add_comm h] using
    (min_le_right p.plan.ages.2 (origin start h k+h)))
  change l.scale p.state*l.partialError box h k u ≤ l.scale p.state*l.partialError box h last v
  apply mul_le_mul_of_nonneg_left _ (l.scale_pos p.state).le
  rcases lt_trichotomy k last with before | same | after
  · calc
      l.partialError box h k u ≤ l.errors box h (k+1) :=
        l.partialError_mono box h k lu hu le_rfl p.stable
      _ ≤ l.errors box h last := l.errors_mono box h p.step_pos.le p.stable before
      _ ≤ l.partialError box h last v := by
        simpa only [l.partialError_zero box h last p.stable] using
          l.partialError_mono box h last le_rfl lv hv p.stable
  · subst k
    exact l.partialError_mono box h last lu (sub_le_sub_right (min_le_left _ _) _) hv p.stable
  · have lt : (last:ℚ)+1 ≤ k := by exact_mod_cast (show last+1 ≤ k from after)
    have horizon : origin start h last + h ≤ origin start h k := by
      unfold origin; nlinarith [mul_le_mul_of_nonneg_right lt p.step_pos.le]
    have stop : c.2 ≤ a := min_le_left _ _
    rcases right with endOfMesh | internal
    · omega
    · exact False.elim (by linarith)

theorem mesh_cover (h : ℝ) (hh : 0 < h) (N : Nat) (hn : 0 < N)
    (t : ℝ) (ht : t ∈ Set.Icc 0 ((N:ℝ)*h)) :
    ∃ k < N, (k:ℝ)*h ≤ t ∧ t ≤ (k:ℝ)*h+h := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases after : (k:ℝ)*h ≤ t
    · exact ⟨k,Nat.lt_succ_self _,after,by simpa only [Nat.cast_succ,add_mul,one_mul] using ht.2⟩
    · have pos : 0 < k := by
        by_contra! z
        have : k=0 := by omega
        subst k
        simp [ht.1] at after
      obtain ⟨j,hj,bounds⟩ := ih pos ⟨ht.1,le_of_not_ge after⟩
      exact ⟨j,Nat.lt_succ_of_lt hj,bounds⟩

private theorem Plan.delta_value (q : Plan n d) (k : Nat) (endpoint : ℚ) (z : Fin n → ℝ) :
    (q.delta l start h k endpoint).value z =
      ((l.nodes h k q.input.state).value z-(origin start h k:ℚ)*(l.derivative h k q.input.state).value z
        -q.anchor.value z+(q.midpoint:ℝ)*q.slope) +
        (endpoint:ℝ)*((l.derivative h k q.input.state).value z-q.slope) := by
  simp [Plan.delta,Law.candidate,addScaled_value] <;> ring

private theorem Probe.chronology_bound (p : Probe l box start h steps) (z : Fin n → ℝ) (hz : InBox box z)
    (k : Fin steps) (t : ℝ) (hc : t ∈ Set.Icc ((p.plan.clip start h k).1:ℝ) ((p.plan.clip start h k).2:ℝ)) :
    |((l.nodes h k p.state).value z + (t-origin start h k)*(l.derivative h k p.state).value z)
      -(p.plan.anchor.value z+(p.centerSlope:ℝ)*(t-p.ageMidpoint))| ≤ (p.chronologyError:ℝ) := by
  let q := p.plan
  let c := q.clip start h k
  have order : c.1 ≤ c.2 := by exact_mod_cast hc.1.trans hc.2
  have top : q.segmentError l box start h k ≤ p.chronologyError :=
    le_maximum (List.mem_ofFn.mpr ⟨k,rfl⟩)
  have endpoints : ∀ u ∈ [c.1,c.2], |(q.delta l start h k u).value z| ≤ (p.chronologyError:ℝ) := by
    intro u hm
    have each : formBound box (q.delta l start h k u) ≤ q.segmentError l box start h k := by
      change _ ≤ (if c.1 ≤ c.2 then
        max (formBound box (q.delta l start h k c.1)) (formBound box (q.delta l start h k c.2)) else 0)
      rw [if_pos order]
      rcases List.mem_cons.mp hm with rfl | tail
      · exact le_max_left _ _
      · have eq : u=c.2 := List.mem_singleton.mp tail
        subst u; exact le_max_right _ _
    exact (form_bound box _ z hz).trans (by exact_mod_cast each.trans top)
  have first := endpoints c.1 (by simp)
  have last := endpoints c.2 (by simp)
  rw [Plan.delta_value] at first last
  have between := CoupledFlowCalculus.affine_abs_endpoints _ _ _ _ t _ hc first last
  have identity : ((l.nodes h k p.state).value z + (t-origin start h k)*(l.derivative h k p.state).value z)
      -(p.plan.anchor.value z+(p.centerSlope:ℝ)*(t-p.ageMidpoint)) =
      ((l.nodes h k q.input.state).value z-(origin start h k:ℚ)*(l.derivative h k q.input.state).value z
        -q.anchor.value z+(q.midpoint:ℝ)*q.slope) + t*((l.derivative h k q.input.state).value z-q.slope) := by
    dsimp only [q,Probe.state,Probe.ageMidpoint,Probe.centerSlope,Probe.plan,CoupledHistoryFlow.plan]
    ring
  rw [identity]
  exact between

theorem Probe.enclosed (p : Probe l box start h steps) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (hz : InBox box z) (sol : l.Physical h steps z Y) (dlt : ℝ) (hd : |dlt| ≤ (p.structural:ℝ)) :
    |(Y (p.age.value z-start) p.state + p.calibration.value z + dlt) -
      AffineProjection.value n p.response.base p.response.coefficients z| ≤ (p.response.radius:ℝ) := by
  let t := p.age.value z
  have age := ContinuousForwardOriginals.affine_age_bounds p.age box z hz
  have lo : (start:ℝ) ≤ t := (by exact_mod_cast p.low : (start:ℝ) ≤ (p.age.range n box).1).trans age.1
  have high : t ≤ (start:ℝ)+(steps:ℝ)*h := age.2.trans (by exact_mod_cast p.high)
  obtain ⟨k,hk,beginning,ending⟩ := mesh_cover h (by exact_mod_cast p.step_pos) steps p.horizon (t-start)
    ⟨sub_nonneg.mpr lo,by linarith⟩
  let c := p.plan.clip start h k
  have clipped : t ∈ Set.Icc (c.1:ℝ) (c.2:ℝ) := by
    change (max (p.age.range n box).1 (origin start h k):ℚ) ≤ t ∧
      t ≤ (min (p.age.range n box).2 (origin start h k+h):ℚ)
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_add,origin,Rat.cast_mul,Rat.cast_natCast,max_le_iff,le_min_iff]
    exact ⟨⟨age.1,by linarith⟩,age.2,by linarith⟩
  have ordered : c.1 ≤ c.2 := by exact_mod_cast clipped.1.trans clipped.2
  have lowEnd : origin start h k ≤ c.2 := (le_max_right _ _).trans ordered
  have highEnd : c.2 ≤ origin start h k+h := min_le_right _ _
  let r := c.2-origin start h k
  have hr : 0 ≤ r := sub_nonneg.mpr lowEnd
  have rh : r ≤ h := by dsimp [r]; linarith
  have tc : (origin start h k:ℝ) = (start:ℝ)+(k:ℝ)*h := by simp [origin]
  have elapsed : t-(origin start h k:ℝ) ∈ Set.Icc 0 (r:ℝ) := by
    constructor
    · linarith
    · dsimp [r]; push_cast; exact sub_le_sub_right clipped.2 _
  have solver := l.partial_bound box h r steps k hr rh p.stable hk z hz Y sol p.state _ elapsed
  rw [show (k:ℝ)*h + (t - (origin start h k:ℝ)) = t-start by linarith] at solver
  have boundRat := p.solver_bound k hk ordered
  have solverFinal := solver.trans (by exact_mod_cast boundRat : (l.scale p.state:ℝ)*(l.partialError box h k r:ℝ) ≤ p.solverError)
  have chrono := p.chronology_bound z hz ⟨k,hk⟩ t clipped
  let anchor := p.plan.anchor.value z + (p.centerSlope:ℝ)*(t-p.ageMidpoint)
  let interpolated := (l.nodes h k p.state).value z + (t-(origin start h k:ℝ))*(l.derivative h k p.state).value z
  have error : |Y (t-start) p.state - anchor + dlt| ≤ (p.solverError:ℝ)+p.chronologyError+p.structural := by
    have pieces : |Y (t-start) p.state-anchor| ≤ (p.solverError:ℝ)+p.chronologyError :=
      calc
        _ = |(Y (t-start) p.state-interpolated)+(interpolated-anchor)| := by congr 1 <;> ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add solverFinal chrono)
    exact (abs_add_le _ _).trans (add_le_add pieces hd)
  change |(Y (t-start) p.state+p.calibration.value z+dlt)-p.plan.nominal.value z| ≤ _
  have fn : p.plan.nominal.value z = anchor + p.calibration.value z := by
    change (addScaled n (addScaled n p.plan.anchor p.centerSlope
      (addScaled n p.age (-1) (constant p.ageMidpoint))) 1 p.calibration).value z =
      (p.plan.anchor.value z + (p.centerSlope : ℝ) * (p.age.value z - p.ageMidpoint)) + p.calibration.value z
    simp only [addScaled_value, constant_value, Rat.cast_one, Rat.cast_neg, one_mul]
    ring
  rw [fn]
  have rearrange : (Y (t-start) p.state+p.calibration.value z+dlt)-(anchor+p.calibration.value z) =
      Y (t-start) p.state-anchor+dlt := by ring
  rw [rearrange]
  simpa only [Probe.response,Response.radius,Rat.cast_add] using error

#print axioms Probe.enclosed
end SciCert.UQ.CoupledHistoryFlow
