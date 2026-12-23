import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import SciCert.UQ.CoupledHistoryExistence
import SciCert.UQ.CoupledHistoryUniqueness

/-! Exact autonomous lift of a bilinear interaction between two independently
evolving affine drivers. The additional coordinate is determined by their
product on the entire original horizon and is never an additional free state. -/
namespace SciCert.UQ.CoupledHistoryBilinear

open SciCert.Statistics Set
open ContinuousForwardOriginals (Form)
open CoupledHistoryFlow (Law)
open scoped BigOperators

structure Source (m : Nat) where
  initial : Fin m → Form
  forcing : Fin m → Form
  matrix : Fin m → Fin m → ℚ
  gain : Fin m → ℚ
  left : Fin m
  right : Fin m

structure Lift {n m d : Nat} (l : Law n d) (s : Source m) where
  indices : (Fin m ⊕ Unit) ≃ Fin d
  initialPhysical : ∀ i, l.initial (indices (.inl i)) = s.initial i
  forcingPhysical : ∀ i, l.forcing (indices (.inl i)) = s.forcing i
  matrixPP : ∀ i j, l.matrix (indices (.inl i)) (indices (.inl j)) = s.matrix i j
  matrixPA : ∀ i, l.matrix (indices (.inl i)) (indices (.inr ())) = s.gain i
  initialAux : ∀ z : Fin n → ℝ, (l.initial (indices (.inr ()))).value z =
    (s.initial s.left).value z * (s.initial s.right).value z
  forcingAux : l.forcing (indices (.inr ())) = (⟨0,[]⟩ : Form)
  matrixAP : ∀ j, l.matrix (indices (.inr ())) (indices (.inl j)) =
    (if j = s.left then (s.forcing s.right).base else 0) +
    (if j = s.right then (s.forcing s.left).base else 0)
  matrixAA : l.matrix (indices (.inr ())) (indices (.inr ())) = s.matrix s.left s.left + s.matrix s.right s.right
  distinct : s.left ≠ s.right
  leftRow : ∀ j, j ≠ s.left → s.matrix s.left j = 0
  rightRow : ∀ j, j ≠ s.right → s.matrix s.right j = 0
  leftGain : s.gain s.left = 0
  rightGain : s.gain s.right = 0
  leftForcing : ∀ z : Fin n → ℝ, (s.forcing s.left).value z = ((s.forcing s.left).base : ℝ)
  rightForcing : ∀ z : Fin n → ℝ, (s.forcing s.right).value z = ((s.forcing s.right).base : ℝ)

noncomputable section

variable {n m d : Nat} {l : Law n d} {s : Source m}

def Source.rhs (s : Source m) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) (i : Fin m) (t : ℝ) : ℝ :=
  (∑ j, (s.matrix i j : ℝ) * X t j) + (s.forcing i).value z +
    (s.gain i : ℝ) * (X t s.left * X t s.right)

/-- The original physical initial value and differential equation, including
the one-sided derivative at either endpoint of the registered horizon. -/
structure Source.Equation (s : Source m) (T : ℝ) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) : Prop where
  initial : ∀ i, X 0 i = (s.initial i).value z
  derivative : ∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (fun u => X u i) (s.rhs z X i t) (Icc 0 T) t

theorem Source.Equation.continuous {T z X} (sol : s.Equation (n := n) T z X) (i : Fin m) :
    ContinuousOn (fun t => X t i) (Icc 0 T) :=
  fun t ht => (sol.derivative i t ht).continuousWithinAt

private theorem integral_of_derivative {X D : ℝ → ℝ} {T t : ℝ}
    (derivative : ∀ u ∈ Icc 0 T, HasDerivWithinAt X (D u) (Icc 0 T) u)
    (dc : ContinuousOn D (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    (∫ u in (0 : ℝ)..t, D u) = X t - X 0 := by
  have sub : Icc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun u hu => (derivative u (sub hu)).continuousWithinAt.mono sub)
    (fun u hu => (derivative u ⟨hu.1.le,hu.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
    (ContinuousOn.intervalIntegrable_of_Icc ht.1 (dc.mono sub))

theorem Source.Equation.equation {T z X} (sol : s.Equation (n := n) T z X) (i : Fin m) (t : ℝ)
    (ht : t ∈ Icc 0 T) : X t i = (s.initial i).value z + ∫ u in (0 : ℝ)..t, s.rhs z X i u := by
  have dc : ContinuousOn (s.rhs z X i) (Icc 0 T) :=
    ((continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul (sol.continuous j))).add continuousOn_const).add
      (continuousOn_const.mul ((sol.continuous s.left).mul (sol.continuous s.right)))
  rw [integral_of_derivative (sol.derivative i) dc ht,sol.initial]
  ring

def Lift.project (q : Lift l s) (Y : ℝ → Fin d → ℝ) (t : ℝ) (i : Fin m) := Y t (q.indices (.inl i))

def Lift.extend (q : Lift l s) (X : ℝ → Fin m → ℝ) (t : ℝ) (j : Fin d) : ℝ :=
  Sum.elim (X t) (fun _ => X t s.left * X t s.right) (q.indices.symm j)

@[simp] theorem Lift.project_extend (q : Lift l s) (X : ℝ → Fin m → ℝ) : q.project (q.extend X) = X := by
  funext t i
  simp [Lift.project,Lift.extend]

private theorem Lift.split_sum (q : Lift l s) (f : Fin d → ℝ) :
    (∑ j, f j) = (∑ j : Fin m, f (q.indices (.inl j))) + f (q.indices (.inr ())) := by
  rw [← q.indices.sum_comp f,Fintype.sum_sum_type]
  simp

private theorem Lift.main_rhs (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (i : Fin m) (t : ℝ) :
    l.physicalRhs z Y (q.indices (.inl i)) t =
      (∑ j, (s.matrix i j : ℝ) * q.project Y t j) + (s.forcing i).value z +
      (s.gain i : ℝ) * Y t (q.indices (.inr ())) := by
  unfold Law.physicalRhs
  rw [q.split_sum]
  simp only [q.matrixPP,q.matrixPA,q.forcingPhysical,Lift.project]
  ring

private theorem Lift.aux_rhs (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (t : ℝ) :
    l.physicalRhs z Y (q.indices (.inr ())) t =
      ((s.matrix s.left s.left : ℝ) + s.matrix s.right s.right) * Y t (q.indices (.inr ())) +
      ((s.forcing s.right).base : ℝ) * q.project Y t s.left +
      ((s.forcing s.left).base : ℝ) * q.project Y t s.right := by
  have row (j : Fin m) : (l.matrix (q.indices (.inr ())) (q.indices (.inl j)) : ℝ) * Y t (q.indices (.inl j)) =
      (if j = s.left then ((s.forcing s.right).base : ℝ) * q.project Y t j else 0) +
      (if j = s.right then ((s.forcing s.left).base : ℝ) * q.project Y t j else 0) := by
    rw [q.matrixAP]
    by_cases hl : j = s.left <;> by_cases hr : j = s.right <;> simp [hl,hr,Lift.project,add_mul] <;>
      split <;> simp_all
  unfold Law.physicalRhs
  rw [q.split_sum]
  simp [row,Finset.sum_add_distrib,q.matrixAA,q.forcingAux,Form.value,AffineFeasibility.entry]
  <;> ring

private theorem diagonal_sum (i : Fin m) (A : Fin m → Fin m → ℚ) (v : Fin m → ℝ)
    (closed : ∀ j, j ≠ i → A i j = 0) : (∑ j, (A i j : ℝ)*v j) = (A i i : ℝ)*v i := by
  apply Finset.sum_eq_single i
  · intro j _ ne
    simp [closed j ne]
  · simp

private theorem Lift.driver_rhs (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (i : Fin m) (row : ∀ j, j ≠ i → s.matrix i j = 0) (gain : s.gain i = 0)
    (forcing : (s.forcing i).value z = ((s.forcing i).base : ℝ)) (t : ℝ) :
    l.physicalRhs z Y (q.indices (.inl i)) t = (s.matrix i i : ℝ) * q.project Y t i + (s.forcing i).base := by
  rw [q.main_rhs,diagonal_sum i s.matrix _ row,forcing,gain]
  simp

private theorem Lift.source_driver (q : Lift l s) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) (i : Fin m)
    (row : ∀ j, j ≠ i → s.matrix i j = 0) (gain : s.gain i = 0)
    (forcing : (s.forcing i).value z = ((s.forcing i).base : ℝ)) (t : ℝ) :
    s.rhs z X i t = (s.matrix i i : ℝ)*X t i + (s.forcing i).base := by
  rw [Source.rhs,diagonal_sum i s.matrix _ row,forcing,gain]
  simp

private theorem lifted_rhs_continuous {T} (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (cont : ∀ i, ContinuousOn (fun u => Y u i) (Icc 0 T)) (i : Fin d) :
    ContinuousOn (l.physicalRhs z Y i) (Icc 0 T) :=
  (continuousOn_finset_sum _ (fun j _ => continuousOn_const.mul (cont j))).add continuousOn_const

private theorem lifted_derivative {T z Y} (sol : l.Equation T z Y) (i : Fin d) (t : ℝ)
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun u => Y u i) (l.physicalRhs z Y i t) (Icc 0 T) t := by
  let clip (v : ℝ) := max 0 (min v T)
  have cont : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have inside (v : ℝ) : clip v ∈ Icc 0 T := ⟨le_max_left _ _,max_le (ht.1.trans ht.2) (min_le_right _ _)⟩
  have fixed (v : ℝ) (hv : v ∈ Icc 0 T) : clip v = v := by simp [clip,min_eq_left hv.2,max_eq_right hv.1]
  let f := fun v => l.physicalRhs z Y i (clip v)
  have cf : Continuous f := (lifted_rhs_continuous z Y sol.continuous i).comp_continuous cont inside
  have integral (v : ℝ) (hv : v ∈ Icc 0 T) : Y v i = (l.initial i).value z + ∫ u in (0 : ℝ)..v, f u := by
    rw [sol.equation i v hv]
    apply congrArg ((l.initial i).value z + ·)
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hv.1] at hu
    simp [f,fixed u ⟨hu.1,hu.2.trans hv.2⟩]
  have derivative := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  simpa only [f,fixed t ht] using
    (derivative.const_add ((l.initial i).value z)).hasDerivWithinAt.congr_of_mem integral ht

/-- The error in the auxiliary product solves W'=(a+d)W, W(0)=0.
Its integrating factor is positive for every elapsed time. -/
theorem Lift.product_invariant (q : Lift l s) {T z Y} (sol : l.Equation T z Y) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Y t (q.indices (.inr ())) = q.project Y t s.left * q.project Y t s.right := by
  let k : ℝ := s.matrix s.left s.left + (s.matrix s.right s.right : ℝ)
  let P := fun v => Y v (q.indices (.inr ()))
  let U := fun v => q.project Y v s.left
  let V := fun v => q.project Y v s.right
  let W := fun v => P v - U v * V v
  let F := fun v => Real.exp (-k*v) * W v
  have initial : W 0 = 0 := by
    simp only [W,P,U,V,Lift.project,sol.initial,q.initialPhysical,q.initialAux,sub_self]
  have evolves (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt W (k*W u) (Icc 0 T) u := by
    have dl := lifted_derivative sol (q.indices (.inl s.left)) u hu
    have dr := lifted_derivative sol (q.indices (.inl s.right)) u hu
    have dp := lifted_derivative sol (q.indices (.inr ())) u hu
    rw [q.driver_rhs z Y s.left q.leftRow q.leftGain (q.leftForcing z)] at dl
    rw [q.driver_rhs z Y s.right q.rightRow q.rightGain (q.rightForcing z)] at dr
    rw [q.aux_rhs] at dp
    convert dp.sub (dl.mul dr) using 1 <;> dsimp [W,P,U,V,k,Lift.project] <;> ring
  have flat (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt F (0 : ℝ) (Icc 0 T) u := by
    have exp := ((hasDerivAt_id u).const_mul (-k)).exp.hasDerivWithinAt (s := Icc 0 T)
    convert exp.mul (evolves u hu) using 1 <;> dsimp [F] <;> ring
  have constant := integral_of_derivative flat continuousOn_const ht
  have clears : Real.exp (-k*t) * W t = 0 := by simpa [F,initial] using constant.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp clears).resolve_left (Real.exp_ne_zero _))

theorem Lift.extend_equation (q : Lift l s) {T z X} (original : s.Equation (n := n) T z X) :
    l.Equation T z (q.extend X) := by
  let Y := q.extend X
  have initial (j : Fin d) : Y 0 j = (l.initial j).value z := by
    obtain ⟨v,rfl⟩ := q.indices.surjective j
    cases v with
    | inl i => simpa [Y,Lift.extend,q.initialPhysical] using original.initial i
    | inr i => cases i; simp [Y,Lift.extend,q.initialAux,original.initial]
  have diff (j : Fin d) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt (fun u => Y u j)
      (l.physicalRhs z Y j t) (Icc 0 T) t := by
    obtain ⟨v,rfl⟩ := q.indices.surjective j
    cases v with
    | inl i =>
      rw [q.main_rhs]
      simpa only [Y,q.project_extend,Lift.extend,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,Source.rhs]
        using original.derivative i t ht
    | inr i =>
      cases i
      have dl := original.derivative s.left t ht
      have dr := original.derivative s.right t ht
      rw [q.source_driver z X s.left q.leftRow q.leftGain (q.leftForcing z)] at dl
      rw [q.source_driver z X s.right q.rightRow q.rightGain (q.rightForcing z)] at dr
      rw [q.aux_rhs]
      simp only [Y,Lift.project_extend,Lift.extend,Equiv.symm_apply_apply,Sum.elim_inr]
      convert dl.mul dr using 1 <;> ring
  have cont (j : Fin d) : ContinuousOn (fun t => Y t j) (Icc 0 T) := fun t ht => (diff j t ht).continuousWithinAt
  refine ⟨initial,cont,?_⟩
  intro j t ht
  rw [integral_of_derivative (diff j) (lifted_rhs_continuous z Y cont j) ht,initial]
  ring

/-- Every retained affine trajectory projects to the original bilinear equation.
Conversely, fixing the product on the registered horizon determines the lift. -/
theorem Lift.equation_iff (q : Lift l s) (T : ℝ) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (hT : 0 ≤ T) :
    l.Equation T z Y ↔ s.Equation T z (q.project Y) ∧
      ∀ t ∈ Icc 0 T, Y t (q.indices (.inr ())) = q.project Y t s.left * q.project Y t s.right := by
  constructor
  · intro sol
    have aux := q.product_invariant sol
    refine ⟨⟨fun i => by simpa [Lift.project,q.initialPhysical] using sol.initial (q.indices (.inl i)),?_⟩,aux⟩
    intro i t ht
    have diff := lifted_derivative sol (q.indices (.inl i)) t ht
    rw [q.main_rhs,aux t ht] at diff
    exact diff
  · rintro ⟨physical,aux⟩
    let E := q.extend (q.project Y)
    have lifted : l.Equation T z E := q.extend_equation physical
    have same (t : ℝ) (ht : t ∈ Icc 0 T) : Y t = E t := by
      funext j
      obtain ⟨v,rfl⟩ := q.indices.surjective j
      cases v with
      | inl i => simp [E,Lift.extend,Lift.project]
      | inr i => cases i; simpa [E,Lift.extend] using aux t ht
    have atZero := same 0 ⟨le_rfl,hT⟩
    refine ⟨fun i => (congrFun atZero i).trans (lifted.initial i),
      fun i => (lifted.continuous i).congr (fun t ht => congrFun (same t ht) i),?_⟩
    intro i t ht
    rw [same t ht,lifted.equation i t ht]
    apply congrArg ((l.initial i).value z + ·)
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    simp only [Law.physicalRhs,same u ⟨hu.1,hu.2.trans ht.2⟩]

theorem Lift.physical_iff (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (hh : 0 < h) :
    l.Physical h steps z Y ↔ s.Equation ((steps : ℝ)*h) z (q.project Y) ∧
      ∀ t ∈ Icc 0 ((steps : ℝ)*h), Y t (q.indices (.inr ())) = q.project Y t s.left * q.project Y t s.right := by
  rw [l.physical_iff_equation h steps z Y hh]
  exact q.equation_iff _ _ _ (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hh.le))

theorem Lift.extend_physical (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ)
    (hh : 0 < h) (sol : s.Equation ((steps : ℝ)*h) z X) : l.Physical h steps z (q.extend X) :=
  (l.physical_iff_equation h steps z _ hh).mpr (q.extend_equation sol)

theorem Lift.source_iff_lifted (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ)
    (hh : 0 < h) : s.Equation ((steps : ℝ)*h) z X ↔ ∃ Y, l.Physical h steps z Y ∧ q.project Y = X := by
  constructor
  · intro sol
    exact ⟨q.extend X,q.extend_physical h steps z X hh sol,q.project_extend X⟩
  · rintro ⟨Y,sol,rfl⟩
    exact ((q.physical_iff h steps z Y hh).mp sol).1

theorem Lift.canonical (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (hh : 0 < h) :
    s.Equation ((steps : ℝ)*h) z (q.project (l.trajectory z)) :=
  ((q.equation_iff _ _ _ (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hh.le))).mp
    (l.trajectory_equation _ z)).1

theorem Lift.unique (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X₁ X₂ : ℝ → Fin m → ℝ)
    (hh : 0 < h) (admissible : l.admissible h) (one : s.Equation ((steps : ℝ)*h) z X₁)
    (two : s.Equation ((steps : ℝ)*h) z X₂) : EqOn X₁ X₂ (Icc 0 ((steps : ℝ)*h)) := by
  obtain ⟨Y₁,lifted₁,rfl⟩ := (q.source_iff_lifted h steps z X₁ hh).mp one
  obtain ⟨Y₂,lifted₂,rfl⟩ := (q.source_iff_lifted h steps z X₂ hh).mp two
  intro t ht
  exact funext fun i => congrFun (l.physical_unique h steps z Y₁ Y₂ hh admissible lifted₁ lifted₂ ht)
    (q.indices (.inl i))

#print axioms Source.Equation.equation
#print axioms Source.Equation.derivative
#print axioms Lift.product_invariant
#print axioms Lift.physical_iff
#print axioms Lift.source_iff_lifted
#print axioms Lift.canonical
#print axioms Lift.unique
end
end SciCert.UQ.CoupledHistoryBilinear
