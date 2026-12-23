import SciCert.UQ.CoupledDissipation
import SciCert.UQ.CoupledFlowCalculus
import SciCert.Statistics.ContinuousForwardOriginals

/-! A rational Euler mesh and continuous integral-equation semantics in registered
physical coordinates. All affine forms use one shared nuisance assignment. -/
namespace SciCert.UQ.CoupledHistoryFlow

open SciCert.Statistics
open ContinuousForwardOriginals (Form InBox)
open AffineFeasibility (entry)
open scoped BigOperators

abbrev Box (n : Nat) := Fin n → ℚ × ℚ

def addScaled (n : Nat) (f : Form) (a : ℚ) (g : Form) : Form :=
  ⟨f.base+a*g.base,List.ofFn fun i : Fin n => entry f.coefficients i + a*entry g.coefficients i⟩

def linear (n : Nat) {m : Nat} (a : Fin m → ℚ) (f : Fin m → Form) : Form :=
  ⟨∑ i, a i*(f i).base,List.ofFn fun j : Fin n => ∑ i, a i*entry (f i).coefficients j⟩

theorem addScaled_value {n} (f : Form) (a : ℚ) (g : Form) (z : Fin n → ℝ) :
    (addScaled n f a g).value z = f.value z + (a:ℝ)*g.value z := by
  simp only [addScaled,Form.value,entry,List.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some,
    Rat.cast_add,Rat.cast_mul,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem linear_value {n m : Nat} (a : Fin m → ℚ) (f : Fin m → Form) (z : Fin n → ℝ) :
    (linear n a f).value z = ∑ i, (a i:ℝ)*(f i).value z := by
  simp only [linear,Form.value,entry,List.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some,
    Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,mul_assoc,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

def maximum : List ℚ → ℚ
  | [] => 0
  | a::xs => max a (maximum xs)

theorem max_nonneg (xs : List ℚ) : 0 ≤ maximum xs := by
  induction xs with | nil => exact le_rfl | cons a xs ih => exact ih.trans (le_max_right _ _)

theorem le_maximum {a : ℚ} {xs : List ℚ} (h : a ∈ xs) : a ≤ maximum xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

def formBound {n} (box : Box n) (f : Form) : ℚ :=
  let b := f.range n box
  max |b.1| |b.2|

theorem form_bound {n} (box : Box n) (f : Form) (z : Fin n → ℝ) (hz : InBox box z) :
    |f.value z| ≤ (formBound box f : ℝ) := by
  obtain ⟨lo,hi⟩ := ContinuousForwardOriginals.affine_age_bounds f box z hz
  simp only [formBound,Rat.cast_max,Rat.cast_abs]
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans lo),
    hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

structure Law (n d : Nat) where
  initial : Fin d → Form
  forcing : Fin d → Form
  matrix : Fin d → Fin d → ℚ
  scale : Fin d → ℚ
  scale_pos : ∀ i, 0 < scale i
  dissipative : Bool := false

def Law.rhs {n d} (l : Law n d) (U : Fin d → Form) (i : Fin d) :=
  addScaled n (l.forcing i) 1 (linear n (l.matrix i) U)
/-- Materialize a whole vector at each mesh node before the next matrix product. -/
def Law.nodeVector {n d} (l : Law n d) (h : ℚ) : Nat → Vector Form d
  | 0 => Vector.ofFn l.initial
  | k+1 =>
    let previous := l.nodeVector h k
    let node := fun i : Fin d => previous[i.val]
    Vector.ofFn fun i => addScaled n (node i) h (l.rhs node i)

def Law.nodes {n d} (l : Law n d) (h : ℚ) (k : Nat) : Fin d → Form :=
  let values := l.nodeVector h k
  fun i => values[i.val]

def Law.derivative {n d} (l : Law n d) (h : ℚ) (k : Nat) := l.rhs (l.nodes h k)

@[simp] theorem Law.nodes_zero {n d} (l : Law n d) (h : ℚ) (i : Fin d) : l.nodes h 0 i = l.initial i := by
  simp [Law.nodes,Law.nodeVector]
@[simp] theorem Law.nodes_succ {n d} (l : Law n d) (h : ℚ) (k : Nat) (i : Fin d) :
    l.nodes h (k+1) i = addScaled n (l.nodes h k i) h (l.derivative h k i) := by
  simp [Law.nodes,Law.nodeVector,Law.derivative]
def Law.candidate {n d} (l : Law n d) (h : ℚ) (k : Nat) (u : ℚ) (i : Fin d) :=
  addScaled n (l.nodes h k i) u (l.derivative h k i)

def Law.growth {n d} (l : Law n d) : ℚ :=
  maximum (List.ofFn fun i : Fin d => (∑ j, |l.matrix i j| * l.scale j)/l.scale i)

def Law.rowMargin {n d} (l : Law n d) (i : Fin d) : ℚ :=
  -l.matrix i i - (∑ j ∈ Finset.univ.erase i, |l.matrix i j| * l.scale j) / l.scale i

/-- Minimum signed scaled diagonal dominance margin across the original states. -/
def Law.margin {n d} (l : Law n d) : ℚ :=
  let rows := Finset.univ.image l.rowMargin
  if h : rows.Nonempty then rows.min' h else 0

theorem Law.margin_le_row {n d} (l : Law n d) (i : Fin d) : l.margin ≤ l.rowMargin i := by
  let rows := Finset.univ.image l.rowMargin
  have hi : l.rowMargin i ∈ rows := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩
  have nonempty : rows.Nonempty := ⟨_,hi⟩
  change (if h : rows.Nonempty then rows.min' h else 0) ≤ l.rowMargin i
  rw [dif_pos nonempty]
  exact rows.min'_le _ hi

theorem Law.dissipative_row_bound {n d} (l : Law n d) (i : Fin d) :
    (l.matrix i i : ℝ) * l.scale i +
      (∑ j ∈ Finset.univ.erase i, |(l.matrix i j : ℝ)| * (l.scale j : ℝ)) ≤
      -(l.margin : ℝ) * (l.scale i : ℝ) := by
  let off := ∑ j ∈ Finset.univ.erase i, |l.matrix i j| * l.scale j
  have hm : l.margin ≤ -l.matrix i i - off / l.scale i := l.margin_le_row i
  have rat := (div_le_iff₀ (l.scale_pos i)).mp (show off / l.scale i ≤ -l.matrix i i - l.margin by linarith)
  have result : l.matrix i i * l.scale i + off ≤ -l.margin * l.scale i := by
    rw [sub_mul,neg_mul] at rat
    linarith
  dsimp only [off] at result
  exact_mod_cast result

theorem Law.nonexpansive_row_bound {n d} (l : Law n d) (margin : 0 ≤ l.margin) (i : Fin d) :
    (l.matrix i i : ℝ) * l.scale i +
      (∑ j ∈ Finset.univ.erase i, |(l.matrix i j : ℝ)| * (l.scale j : ℝ)) ≤ 0 := by
  apply (l.dissipative_row_bound i).trans
  apply mul_nonpos_of_nonpos_of_nonneg
  · exact neg_nonpos.mpr (by exact_mod_cast margin)
  · exact_mod_cast (l.scale_pos i).le

def Law.admissible {n d} (l : Law n d) (h : ℚ) : Prop :=
  if l.dissipative then 0 ≤ l.margin else h*l.growth < 1

instance {n d} (l : Law n d) (h : ℚ) : Decidable (l.admissible h) := by
  unfold Law.admissible
  infer_instance

def Law.defect {n d} (l : Law n d) (box : Box n) (h : ℚ) (k : Nat) : ℚ :=
  maximum (List.ofFn fun i : Fin d => formBound box (linear n (l.matrix i) (l.derivative h k))/l.scale i)

def inflate (e K L u : ℚ) : ℚ := (e+u^2*K/2)/(1-u*L)
def Law.advanceError {n d} (l : Law n d) (e K u : ℚ) : ℚ :=
  if l.dissipative then
    let margin := l.margin
    if margin = 0 then e+u^2*K/2 else max e (u*K/margin)
  else inflate e K l.growth u

def Law.errors {n d} (l : Law n d) (box : Box n) (h : ℚ) : Nat → ℚ
  | 0 => 0
  | k+1 => l.advanceError (l.errors box h k) (l.defect box h k) h
def Law.partialError {n d} (l : Law n d) (box : Box n) (h : ℚ) (k : Nat) (u : ℚ) :=
  l.advanceError (l.errors box h k) (l.defect box h k) u

theorem inflate_nonneg {e K L u : ℚ} (he : 0 ≤ e) (hk : 0 ≤ K) (short : u*L < 1) : 0 ≤ inflate e K L u :=
  div_nonneg (add_nonneg he (by positivity)) (sub_nonneg.mpr short.le)
theorem inflate_mono {e K L a b : ℚ} (he : 0 ≤ e) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (ha : 0 ≤ a) (hab : a ≤ b) (short : b*L < 1) : inflate e K L a ≤ inflate e K L b := by
  have sd : 0 < 1-b*L := sub_pos.mpr short
  have denom : 1-b*L ≤ 1-a*L := by linarith [mul_le_mul_of_nonneg_right hab hl]
  have square : a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]
  unfold inflate
  refine (div_le_div_of_nonneg_left (show 0 ≤ e+a^2*K/2 by positivity) sd denom).trans ?_
  apply div_le_div_of_nonneg_right _ sd.le
  linarith [mul_le_mul_of_nonneg_right square hk]

theorem Law.errors_nonneg {n d} (l : Law n d) (box : Box n) (h : ℚ) (ok : l.admissible h)
    (k : Nat) : 0 ≤ l.errors box h k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    cases mode : l.dissipative with
    | true =>
      by_cases zero : l.margin = 0
      · have hk : 0 ≤ l.defect box h k := max_nonneg _
        simp only [Law.errors,Law.advanceError,mode,if_pos rfl,if_pos zero]
        exact add_nonneg ih (div_nonneg (mul_nonneg (sq_nonneg h) hk) (by norm_num))
      · simpa [Law.errors,Law.advanceError,mode,zero] using ih.trans (le_max_left _ (h*l.defect box h k/l.margin))
    | false =>
      have short : h*l.growth < 1 := by simpa [Law.admissible,mode] using ok
      simpa [Law.errors,Law.advanceError,mode] using inflate_nonneg ih (max_nonneg _ : 0 ≤ l.defect box h k) short

theorem Law.partialError_mono {n d} (l : Law n d) (box : Box n) (h : ℚ) (k : Nat)
    {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (bh : b ≤ h) (ok : l.admissible h) :
    l.partialError box h k a ≤ l.partialError box h k b := by
  have hk : 0 ≤ l.defect box h k := max_nonneg _
  cases mode : l.dissipative with
  | true =>
    have margin : 0 ≤ l.margin := by simpa [Law.admissible,mode] using ok
    by_cases zero : l.margin = 0
    · have square : a^2 ≤ b^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (add_nonneg ha (ha.trans hab))]
      simp only [Law.partialError,Law.advanceError,mode,if_pos rfl,if_pos zero]
      exact add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right square hk) (by norm_num)) _
    · simpa only [Law.partialError,Law.advanceError,mode,if_pos rfl,if_neg zero] using
        max_le_max (le_refl (l.errors box h k)) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab hk) margin)
  | false =>
    have hl : 0 ≤ l.growth := max_nonneg _
    have short : h*l.growth < 1 := by simpa [Law.admissible,mode] using ok
    have small := (mul_le_mul_of_nonneg_right bh hl).trans_lt short
    simpa [Law.partialError,Law.advanceError,mode] using inflate_mono (l.errors_nonneg box h ok k) hk hl ha hab small

theorem Law.partialError_zero {n d} (l : Law n d) (box : Box n) (h : ℚ) (k : Nat)
    (ok : l.admissible h) : l.partialError box h k 0 = l.errors box h k := by
  cases mode : l.dissipative <;>
    simp [Law.partialError,Law.advanceError,inflate,mode,max_eq_left (l.errors_nonneg box h ok k)]

theorem Law.errors_mono {n d} (l : Law n d) (box : Box n) (h : ℚ) (hh : 0 ≤ h)
    (ok : l.admissible h) : Monotone (l.errors box h) := by
  apply monotone_nat_of_le_succ
  intro k
  change l.errors box h k ≤ l.partialError box h k h
  simpa only [l.partialError_zero box h k ok] using l.partialError_mono box h k le_rfl hh le_rfl ok

/-- For the signed estimate the error depends on the largest defect so far.
In particular a bounded defect gives a uniform bound throughout the mesh. -/
theorem Law.dissipative_prefix_bound {n d} (l : Law n d) (box : Box n) (h M : ℚ)
    (mode : l.dissipative = true) (positive : 0 < l.margin) (hh : 0 ≤ h) (hM : 0 ≤ M)
    (k : Nat) (bounded : ∀ j < k, l.defect box h j ≤ M) :
    l.errors box h k ≤ h*M/l.margin := by
  induction k with
  | zero => exact div_nonneg (mul_nonneg hh hM) positive.le
  | succ k ih =>
    simp only [Law.errors,Law.advanceError,mode,if_pos rfl,if_neg positive.ne']
    apply max_le
    · exact ih (fun j hj => bounded j (Nat.lt_succ_of_lt hj))
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bounded k (Nat.lt_succ_self k)) hh) positive.le

/-- At zero margin the quadratic local defects accumulate additively for the elapsed prefix. -/
theorem Law.nonexpansive_prefix_bound {n d} (l : Law n d) (box : Box n) (h M : ℚ)
    (mode : l.dissipative = true) (zero : l.margin = 0) (k : Nat)
    (bounded : ∀ j < k, l.defect box h j ≤ M) :
    l.errors box h k ≤ (k:ℚ)*(h^2*M/2) := by
  induction k with
  | zero => simp [Law.errors]
  | succ k ih =>
    have before := ih (fun j hj => bounded j (Nat.lt_succ_of_lt hj))
    have localError : h^2*l.defect box h k/2 ≤ h^2*M/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bounded k (Nat.lt_succ_self k)) (sq_nonneg h)) (by norm_num)
    simpa [Law.errors,Law.advanceError,mode,zero,Nat.cast_succ,add_mul] using add_le_add before localError

/-- All states follow the same continuous solution on the original finite horizon. -/
structure Law.Physical {n d} (l : Law n d) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) : Prop where
  initial : ∀ i, Y 0 i = (l.initial i).value z
  continuous : ∀ i, ContinuousOn (fun t => Y t i) (Set.Icc 0 ((steps:ℝ)*h))
  equation : ∀ k < steps, ∀ i t, t ∈ Set.Icc 0 (h:ℝ) →
    Y ((k:ℝ)*h+t) i = Y ((k:ℝ)*h) i +
      ∫ u in (0:ℝ)..t, (∑ j, (l.matrix i j:ℝ)*Y ((k:ℝ)*h+u) j) + (l.forcing i).value z

theorem Law.row_bound {n d} (l : Law n d) (i : Fin d) :
    (∑ j, |(l.matrix i j:ℝ)| * (l.scale j:ℝ)) ≤ (l.scale i:ℝ)*(l.growth:ℝ) := by
  have hm : (∑ j, |l.matrix i j| * l.scale j)/l.scale i ≤ l.growth :=
    le_maximum (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have h := (div_le_iff₀ (l.scale_pos i)).mp hm
  rw [mul_comm l.growth (l.scale i)] at h
  exact_mod_cast h

theorem Law.defect_bound {n d} (l : Law n d) (box : Box n) (h : ℚ) (k : Nat) (i : Fin d)
    (z : Fin n → ℝ) (hz : InBox box z) :
    |∑ j, (l.matrix i j:ℝ)*(l.derivative h k j).value z| ≤ (l.scale i:ℝ)*(l.defect box h k:ℝ) := by
  let f := linear n (l.matrix i) (l.derivative h k)
  have hm : formBound box f/l.scale i ≤ l.defect box h k := le_maximum (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have high := (div_le_iff₀ (l.scale_pos i)).mp hm
  rw [mul_comm (l.defect box h k) (l.scale i)] at high
  rw [← linear_value]
  exact (form_bound box f z hz).trans (by exact_mod_cast high)

theorem Law.derivative_value {n d} (l : Law n d) (h : ℚ) (k : Nat) (z : Fin n → ℝ) (i : Fin d) :
    (l.derivative h k i).value z = (∑ j, (l.matrix i j:ℝ)*(l.nodes h k j).value z) + (l.forcing i).value z := by
  simp [Law.derivative,Law.rhs,addScaled_value,linear_value,add_comm]

private theorem local_bound {n d} (l : Law n d) (box : Box n) (h r : ℚ) (steps k : Nat)
    (hp : 0 ≤ r) (rh : r ≤ h) (ok : l.admissible h) (hk : k < steps)
    (z : Fin n → ℝ) (hz : InBox box z) (Y : ℝ → Fin d → ℝ) (sol : l.Physical h steps z Y)
    (initial : ∀ i, |Y ((k:ℝ)*h) i-(l.nodes h k i).value z| ≤ (l.scale i:ℝ)*(l.errors box h k:ℝ))
    (i : Fin d) (u : ℝ) (hu : u ∈ Set.Icc 0 (r:ℝ)) :
    |Y ((k:ℝ)*h+u) i-((l.nodes h k i).value z+u*(l.derivative h k i).value z)| ≤
      (l.scale i:ℝ)*(l.partialError box h k r:ℝ) := by
  have hr : (0:ℝ) ≤ r := by exact_mod_cast hp
  have hrh : (r:ℝ) ≤ h := by exact_mod_cast rh
  have hstep : (0:ℝ) ≤ h := hr.trans hrh
  have tmap : Set.MapsTo (fun v : ℝ => (k:ℝ)*h+v) (Set.Icc 0 (r:ℝ)) (Set.Icc 0 ((steps:ℝ)*h)) := by
    intro t ht
    refine ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hstep) ht.1, ?_⟩
    have order : (k:ℝ)+1 ≤ steps := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right order hstep,ht.2]
  let A := fun i j => (l.matrix i j:ℝ)
  let b := fun i => (l.forcing i).value z
  let U := fun i => (l.nodes h k i).value z
  let D := fun i => (l.derivative h k i).value z
  let s := fun i => (l.scale i:ℝ)
  let X := fun (t : ℝ) j => Y ((k:ℝ)*h+t) j
  have he : (0:ℝ) ≤ l.errors box h k := by exact_mod_cast l.errors_nonneg box h ok k
  have hK : (0:ℝ) ≤ l.defect box h k := by exact_mod_cast (max_nonneg _ : 0 ≤ l.defect box h k)
  have hs (j) : 0 < s j := by dsimp [s]; exact_mod_cast l.scale_pos j
  have first (j) : |X 0 j-U j| ≤ s j*(l.errors box h k:ℝ) := by simpa [X,U,s] using initial j
  have cont (j) : ContinuousOn (fun t => X t j) (Set.Icc 0 (r:ℝ)) :=
    (sol.continuous j).comp (continuous_const.add continuous_id).continuousOn tmap
  have ode (j) (t : ℝ) (ht : t ∈ Set.Icc 0 (r:ℝ)) :
      X t j = X 0 j + ∫ v in (0:ℝ)..t, (∑ a, A j a*X v a) + b j := by
    simpa only [X,A,b,add_zero] using sol.equation k hk j t ⟨ht.1,ht.2.trans hrh⟩
  cases mode : l.dissipative with
  | true =>
    have margin : 0 ≤ l.margin := by simpa [Law.admissible,mode] using ok
    by_cases zero : l.margin = 0
    · have enclosed := CoupledFlowCalculus.nonexpansive_step_bound A b U D s X r (l.errors box h k)
        (l.defect box h k) hr he hK hs (l.nonexpansive_row_bound margin)
        (l.derivative_value h k z) (fun j => l.defect_bound box h k j z hz) first cont ode i u hu
      simpa [Law.partialError,Law.advanceError,mode,zero,A,b,U,D,s,X] using enclosed
    · have positive : 0 < l.margin := lt_of_le_of_ne margin (Ne.symm zero)
      have enclosed := CoupledFlowCalculus.dissipative_step_bound A b U D s X r (l.errors box h k)
        l.margin (l.defect box h k) hr he (by exact_mod_cast positive) hK hs l.dissipative_row_bound
        (l.derivative_value h k z) (fun j => l.defect_bound box h k j z hz) first cont ode i u hu
      simpa [Law.partialError,Law.advanceError,mode,zero,A,b,U,D,s,X] using enclosed
  | false =>
    have grow : 0 ≤ l.growth := max_nonneg _
    have short : h*l.growth < 1 := by simpa [Law.admissible,mode] using ok
    have small : r*l.growth < 1 := (mul_le_mul_of_nonneg_right rh grow).trans_lt short
    have enclosed := CoupledFlowCalculus.step_bound A b U D s X r (l.errors box h k)
      l.growth (l.defect box h k) hr he (by exact_mod_cast grow) hK hs (by exact_mod_cast small) l.row_bound
      (l.derivative_value h k z) (fun j => l.defect_bound box h k j z hz) first cont ode i u hu
    simpa [Law.partialError,Law.advanceError,mode,inflate,A,b,U,D,s,X] using enclosed

theorem Law.node_bound {n d} (l : Law n d) (box : Box n) (h : ℚ) (hh : 0 ≤ h) (steps : Nat)
    (ok : l.admissible h) (z : Fin n → ℝ) (hz : InBox box z) (Y : ℝ → Fin d → ℝ)
    (sol : l.Physical h steps z Y) (k : Nat) (hk : k ≤ steps) (i : Fin d) :
    |Y ((k:ℝ)*h) i-(l.nodes h k i).value z| ≤ (l.scale i:ℝ)*(l.errors box h k:ℝ) := by
  induction k generalizing i with
  | zero => simp [Law.errors,sol.initial]
  | succ k ih =>
    have prev : k < steps := hk
    have v := local_bound l box h h steps k hh le_rfl ok prev z hz Y sol (ih prev.le) i h
      ⟨by exact_mod_cast hh,le_rfl⟩
    simpa only [Nat.cast_succ,add_mul,one_mul,Law.nodes_succ,addScaled_value,Law.partialError,Law.errors] using v

theorem Law.partial_bound {n d} (l : Law n d) (box : Box n) (h r : ℚ) (steps k : Nat)
    (hp : 0 ≤ r) (rh : r ≤ h) (ok : l.admissible h) (hk : k < steps)
    (z : Fin n → ℝ) (hz : InBox box z) (Y : ℝ → Fin d → ℝ) (sol : l.Physical h steps z Y)
    (i : Fin d) (u : ℝ) (hu : u ∈ Set.Icc 0 (r:ℝ)) :
    |Y ((k:ℝ)*h+u) i-((l.nodes h k i).value z+u*(l.derivative h k i).value z)| ≤
      (l.scale i:ℝ)*(l.partialError box h k r:ℝ) :=
  local_bound l box h r steps k hp rh ok hk z hz Y sol
    (l.node_bound box h (hp.trans rh) steps ok z hz Y sol k hk.le) i u hu

/-- The finite sum of clipped linear ramps is continuous at shared mesh nodes
as well as in every open step. Past the horizon all ramps are constant. -/
noncomputable def Law.interpolant {n d} (l : Law n d) (h : ℚ) (z : Fin n → ℝ) : Nat → ℝ → Fin d → ℝ
  | 0 => fun _ i => (l.initial i).value z
  | k+1 => fun t i => l.interpolant h z k t i +
      max 0 (min (h:ℝ) (t-(k:ℝ)*h))*(l.derivative h k i).value z
noncomputable section

private theorem frozen {n d} (l : Law n d) (h : ℚ) (hh : 0 ≤ h) (z : Fin n → ℝ)
    (k : Nat) (t : ℝ) (ht : (k:ℝ)*h ≤ t) (i : Fin d) :
    l.interpolant h z k t i = (l.nodes h k i).value z := by
  induction k with
  | zero => simp [Law.interpolant]
  | succ k ih =>
    have hr : (0:ℝ) ≤ h := by exact_mod_cast hh
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    simp only [Law.interpolant,ih (by linarith),min_eq_left (show (h:ℝ) ≤ t-k*h by linarith),
      max_eq_right hr,Law.nodes_succ,addScaled_value]

theorem Law.interpolant_step {n d} (l : Law n d) (h : ℚ) (hh : 0 ≤ h) (z : Fin n → ℝ)
    (steps k : Nat) (hk : k < steps) (u : ℝ) (hu : u ∈ Set.Icc 0 (h:ℝ)) (i : Fin d) :
    l.interpolant h z steps ((k:ℝ)*h+u) i =
      (l.nodes h k i).value z+u*(l.derivative h k i).value z := by
  induction steps with
  | zero => omega
  | succ N ih =>
    have hr : (0:ℝ) ≤ h := by exact_mod_cast hh
    by_cases eq : k=N
    · subst N
      have time_bound : (k : ℝ) * h ≤ (k : ℝ) * h + u := by linarith [hu.1]
      have elapsed : (k : ℝ) * h + u - (k : ℝ) * h = u := by ring
      simp only [Law.interpolant, frozen l h hh z k _ time_bound i, elapsed,
        min_eq_right hu.2, max_eq_right hu.1]
    · have prev : k < N := by omega
      have next : (k:ℝ)+1 ≤ N := by exact_mod_cast (show k+1 ≤ N from prev)
      have difference : (k:ℝ)*h+u-(N:ℝ)*h ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_right next hr,hu.2]
      simp only [Law.interpolant, ih prev, max_eq_left ((min_le_right _ _).trans difference),
        zero_mul, add_zero]

private theorem zero_initial {n d} (l : Law n d) (h : ℚ) (hh : 0 ≤ h) (z : Fin n → ℝ)
    (N : Nat) (i : Fin d) : l.interpolant h z N 0 i = (l.initial i).value z := by
  induction N with
  | zero => rfl
  | succ k ih =>
    have neg : 0-(k:ℝ)*h ≤ 0 := by
      have : (0:ℝ) ≤ h := by exact_mod_cast hh
      exact sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) this)
    simp only [Law.interpolant, ih, max_eq_left ((min_le_right (h : ℝ) _).trans neg), zero_mul, add_zero]

private theorem interpolant_continuous {n d} (l : Law n d) (h : ℚ) (z : Fin n → ℝ)
    (N : Nat) (i : Fin d) : Continuous (fun t => l.interpolant h z N t i) := by
  induction N with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun t => l.interpolant h z k t i + max 0 (min (h:ℝ) (t-(k:ℝ)*h))*
      (l.derivative h k i).value z)
    exact ih.add (by fun_prop)

theorem Law.exact_trajectory {n d} (l : Law n d) (box : Box n) (h : ℚ) (steps : Nat)
    (z : Fin n → ℝ) (hz : InBox box z) (hh : 0 < h) (allZero : ∀ k < steps, l.defect box h k = 0) :
    ∃ Y, l.Physical h steps z Y := by
  let Y := l.interpolant h z steps
  refine ⟨Y, fun i => zero_initial l h hh.le z steps i, ?_, ?_⟩
  · exact fun i => (interpolant_continuous l h z steps i).continuousOn
  · intro k hk i t ht
    have hr : (0:ℝ) ≤ h := by exact_mod_cast hh.le
    have integ : (∫ u in (0:ℝ)..t, (∑ j, (l.matrix i j:ℝ)*Y ((k:ℝ)*h+u) j) + (l.forcing i).value z) =
        t*(l.derivative h k i).value z := by
      have d := l.defect_bound box h k i z hz
      rw [allZero k hk,Rat.cast_zero,mul_zero,abs_nonpos_iff] at d
      calc
        _ = ∫ _ in (0:ℝ)..t, (l.derivative h k i).value z := by
          apply intervalIntegral.integral_congr
          intro u hu
          rw [Set.uIcc_of_le ht.1] at hu
          have inside : u ∈ Set.Icc 0 (h:ℝ) := ⟨hu.1,hu.2.trans ht.2⟩
          dsimp only [Y]
          simp only [l.interpolant_step h hh.le z steps k hk u inside,mul_add,Finset.sum_add_distrib]
          rw [l.derivative_value h k z i]
          have term : (∑ j, (l.matrix i j:ℝ)*(u*(l.derivative h k j).value z)) =
              u*(∑ j, (l.matrix i j:ℝ)*(l.derivative h k j).value z) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [term,d]; ring
        _ = _ := by simp [intervalIntegral.integral_const,smul_eq_mul]
    have zer := l.interpolant_step h hh.le z steps k hk 0 ⟨le_rfl,hr⟩ i
    simp only [add_zero,zero_mul] at zer
    rw [integ]
    dsimp only [Y]
    rw [zer]
    exact l.interpolant_step h hh.le z steps k hk t ht i

#print axioms Law.partial_bound
#print axioms Law.exact_trajectory
#print axioms Law.dissipative_row_bound
#print axioms Law.dissipative_prefix_bound
#print axioms Law.nonexpansive_prefix_bound
end
end SciCert.UQ.CoupledHistoryFlow
