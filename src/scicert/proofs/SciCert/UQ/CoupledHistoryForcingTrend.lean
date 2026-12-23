import Mathlib.Data.Fintype.BigOperators
import SciCert.UQ.CoupledHistoryExistence
import SciCert.UQ.CoupledHistoryUniqueness

/-! An affine-in-elapsed-time forcing law and its autonomous realization. The
second block contains the accumulated forcing trends, determined at the same
nuisance assignment as the first block. Only the first block is physical. -/
namespace SciCert.UQ.CoupledHistoryForcingTrend

open SciCert.Statistics
open ContinuousForwardOriginals (Form)
open CoupledHistoryFlow (Law)
open scoped BigOperators

structure Source (m : Nat) where
  initial : Fin m → Form
  forcing : Fin m → Form
  trend : Fin m → Form
  matrix : Fin m → Fin m → ℚ

def zeroForm : Form := ⟨0,[]⟩

/-- Exact rational identities checked against the original physical state rows.
The bijection exhausts the autonomous coordinates, including the zero rows. -/
structure Lift {n m d : Nat} (l : Law n d) (s : Source m) where
  indices : (Fin m ⊕ Fin m) ≃ Fin d
  initialPhysical : ∀ i, l.initial (indices (.inl i)) = s.initial i
  initialAux : ∀ i, l.initial (indices (.inr i)) = zeroForm
  forcingPhysical : ∀ i, l.forcing (indices (.inl i)) = s.forcing i
  forcingAux : ∀ i, l.forcing (indices (.inr i)) = s.trend i
  matrixPP : ∀ i j, l.matrix (indices (.inl i)) (indices (.inl j)) = s.matrix i j
  matrixPA : ∀ i j, l.matrix (indices (.inl i)) (indices (.inr j)) = if i = j then 1 else 0
  matrixAP : ∀ i j, l.matrix (indices (.inr i)) (indices (.inl j)) = 0
  matrixAA : ∀ i j, l.matrix (indices (.inr i)) (indices (.inr j)) = 0

noncomputable section

variable {n m d : Nat} {l : Law n d} {s : Source m}

@[simp] theorem zeroForm_value (z : Fin n → ℝ) : zeroForm.value z = 0 := by
  simp [zeroForm,Form.value,AffineFeasibility.entry]

def Source.rhs (s : Source m) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) (i : Fin m) (elapsed : ℝ) : ℝ :=
  (∑ j, (s.matrix i j : ℝ) * X elapsed j) + (s.forcing i).value z + elapsed * (s.trend i).value z

/-- The initial-value problem of the original nonautonomous law. Elapsed time
is zero at the registered law start. All terms use the same assignment z. -/
structure Source.Equation (s : Source m) (T : ℝ) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) : Prop where
  initial : ∀ i, X 0 i = (s.initial i).value z
  continuous : ∀ i, ContinuousOn (fun t => X t i) (Set.Icc 0 T)
  equation : ∀ i t, t ∈ Set.Icc 0 T →
    X t i = (s.initial i).value z + ∫ u in (0 : ℝ)..t, s.rhs z X i u

/-- The original ODE holds as a derivative within the closed horizon, giving
the corresponding one-sided equation at either endpoint. -/
theorem Source.Equation.derivative {T z X} (sol : s.Equation (n := n) T z X) (i : Fin m)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun v => X v i) (s.rhs z X i t) (Set.Icc 0 T) t := by
  have rhsCont : ContinuousOn (s.rhs z X i) (Set.Icc 0 T) := by
    unfold Source.rhs
    exact ((continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (sol.continuous j)).add
      continuousOn_const).add (continuousOn_id.mul continuousOn_const)
  let clip (v : ℝ) := max 0 (min v T)
  have clipCont : Continuous clip := continuous_const.max (continuous_id.min continuous_const)
  have inside (v : ℝ) : clip v ∈ Set.Icc 0 T := ⟨le_max_left _ _,max_le (ht.1.trans ht.2) (min_le_right _ _)⟩
  have fixed (v : ℝ) (hv : v ∈ Set.Icc 0 T) : clip v = v := by
    simp [clip,min_eq_left hv.2,max_eq_right hv.1]
  let f := fun v => s.rhs z X i (clip v)
  have cf : Continuous f := rhsCont.comp_continuous clipCont inside
  have antiderivative (v : ℝ) (hv : v ∈ Set.Icc 0 T) :
      X v i = (s.initial i).value z + ∫ u in (0 : ℝ)..v, f u := by
    rw [sol.equation i v hv]
    apply congrArg (fun integral : ℝ => (s.initial i).value z + integral)
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hv.1] at hu
    simp only [f,fixed u ⟨hu.1,hu.2.trans hv.2⟩]
  have deriv := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have h : HasDerivWithinAt (fun v => X v i) (f t) (Set.Icc 0 T) t :=
    (deriv.const_add ((s.initial i).value z)).hasDerivWithinAt.congr_of_mem antiderivative ht
  simpa only [f,fixed t ht] using h

def Lift.project (q : Lift l s) (Y : ℝ → Fin d → ℝ) (t : ℝ) (i : Fin m) : ℝ :=
  Y t (q.indices (.inl i))

def Lift.extend (q : Lift l s) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) (t : ℝ) (j : Fin d) : ℝ :=
  Sum.elim (X t) (fun i => t * (s.trend i).value z) (q.indices.symm j)

@[simp] theorem Lift.project_extend (q : Lift l s) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ) :
    q.project (q.extend z X) = X := by
  funext t i
  simp [Lift.project,Lift.extend]

private theorem Lift.split_sum (q : Lift l s) (f : Fin d → ℝ) :
    (∑ j, f j) = (∑ j : Fin m, f (q.indices (.inl j))) + ∑ j : Fin m, f (q.indices (.inr j)) :=
  (q.indices.sum_comp f).symm.trans (Fintype.sum_sum_type _)

private theorem Lift.physical_rhs (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (i : Fin m) (t : ℝ) :
    l.physicalRhs z Y (q.indices (.inl i)) t =
      (∑ j, (s.matrix i j : ℝ) * q.project Y t j) + Y t (q.indices (.inr i)) + (s.forcing i).value z := by
  have identityRow (j : Fin m) : (l.matrix (q.indices (.inl i)) (q.indices (.inr j)) : ℝ) *
      Y t (q.indices (.inr j)) = if i = j then Y t (q.indices (.inr j)) else 0 := by
    by_cases eq : i = j <;> simp [q.matrixPA,eq]
  unfold Law.physicalRhs
  rw [q.split_sum]
  simp [q.matrixPP,identityRow,q.forcingPhysical,Lift.project]

private theorem Lift.aux_rhs (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (i : Fin m) (t : ℝ) :
    l.physicalRhs z Y (q.indices (.inr i)) t = (s.trend i).value z := by
  unfold Law.physicalRhs
  rw [q.split_sum]
  simp [q.matrixAP,q.matrixAA,q.forcingAux]

private theorem Lift.aux_integral (q : Lift l s) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (i : Fin m) (t : ℝ) :
    (l.initial (q.indices (.inr i))).value z + (∫ u in (0 : ℝ)..t, l.physicalRhs z Y (q.indices (.inr i)) u) =
      t * (s.trend i).value z := by
  simp [q.aux_rhs,q.initialAux,intervalIntegral.integral_const,smul_eq_mul]

private theorem Lift.physical_integral (q : Lift l s) (T : ℝ) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ)
    (aux : ∀ i t, t ∈ Set.Icc 0 T → Y t (q.indices (.inr i)) = t * (s.trend i).value z)
    (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    (l.initial (q.indices (.inl i))).value z + (∫ u in (0 : ℝ)..t, l.physicalRhs z Y (q.indices (.inl i)) u) =
      (s.initial i).value z + ∫ u in (0 : ℝ)..t, s.rhs z (q.project Y) i u := by
  rw [q.initialPhysical]
  apply congrArg (fun integral : ℝ => (s.initial i).value z + integral)
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le ht.1] at hu
  rw [q.physical_rhs,aux i u ⟨hu.1,hu.2.trans ht.2⟩]
  unfold Source.rhs
  ring

/-- The autonomous integral equation determines every auxiliary state at
every elapsed time and is equivalent to the original equation on its projection. -/
theorem Lift.equation_iff (q : Lift l s) (T : ℝ) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (hT : 0 ≤ T) :
    l.Equation T z Y ↔ s.Equation T z (q.project Y) ∧
      ∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc 0 T → Y t (q.indices (.inr i)) = t * (s.trend i).value z := by
  constructor
  · intro lifted
    have aux (i : Fin m) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
        Y t (q.indices (.inr i)) = t * (s.trend i).value z :=
      (lifted.equation _ t ht).trans (q.aux_integral z Y i t)
    refine ⟨⟨?_,fun i => lifted.continuous (q.indices (.inl i)),?_⟩,aux⟩
    · intro i
      simpa only [Lift.project,q.initialPhysical] using lifted.initial (q.indices (.inl i))
    · exact fun i t ht => (lifted.equation _ t ht).trans (q.physical_integral T z Y aux i t ht)
  · rintro ⟨original,aux⟩
    constructor
    · intro j
      obtain ⟨side,rfl⟩ := q.indices.surjective j
      cases side with
      | inl i => simpa only [Lift.project,q.initialPhysical] using original.initial i
      | inr i => simpa only [q.initialAux,zeroForm_value,zero_mul] using aux i 0 ⟨le_rfl,hT⟩
    · intro j
      obtain ⟨side,rfl⟩ := q.indices.surjective j
      cases side with
      | inl i => exact original.continuous i
      | inr i =>
        exact (continuous_id.mul (continuous_const (y := (s.trend i).value z))).continuousOn.congr
          (fun t ht => aux i t ht)
    · intro j t ht
      obtain ⟨side,rfl⟩ := q.indices.surjective j
      cases side with
      | inl i => exact (original.equation i t ht).trans (q.physical_integral T z Y aux i t ht).symm
      | inr i => exact (aux i t ht).trans (q.aux_integral z Y i t).symm

theorem Lift.physical_iff (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (Y : ℝ → Fin d → ℝ) (hh : 0 < h) :
    l.Physical h steps z Y ↔ s.Equation ((steps : ℝ)*h) z (q.project Y) ∧
      ∀ (i : Fin m) (t : ℝ), t ∈ Set.Icc 0 ((steps : ℝ)*h) →
        Y t (q.indices (.inr i)) = t * (s.trend i).value z := by
  rw [l.physical_iff_equation h steps z Y hh]
  exact q.equation_iff _ z Y (mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hh.le))

theorem Lift.extend_physical (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ)
    (hh : 0 < h) (sol : s.Equation ((steps : ℝ)*h) z X) : l.Physical h steps z (q.extend z X) := by
  apply (q.physical_iff h steps z _ hh).mpr
  exact ⟨by simpa only [q.project_extend] using sol,fun i t _ => by simp [Lift.extend]⟩

/-- Every original solution lifts, and every lifted physical path projects to
an original solution. The projection preserves the entire original trajectory. -/
theorem Lift.source_iff_lifted (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X : ℝ → Fin m → ℝ)
    (hh : 0 < h) : s.Equation ((steps : ℝ)*h) z X ↔
      ∃ Y, l.Physical h steps z Y ∧ q.project Y = X := by
  constructor
  · exact fun sol => ⟨q.extend z X,q.extend_physical h steps z X hh sol,q.project_extend z X⟩
  · rintro ⟨Y,sol,rfl⟩
    exact ((q.physical_iff h steps z Y hh).mp sol).1

/-- Existence uses the original initial, forcing and trend at any common z. -/
theorem Lift.canonical (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (hh : 0 < h) :
    s.Equation ((steps : ℝ)*h) z (q.project (l.trajectory z)) := by
  have horizon : 0 ≤ (steps : ℝ) * (h : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hh.le)
  exact ((q.equation_iff ((steps : ℝ)*h) z (l.trajectory z) horizon).mp (l.trajectory_equation _ z)).1

theorem Lift.unique (q : Lift l s) (h : ℚ) (steps : Nat) (z : Fin n → ℝ) (X₁ X₂ : ℝ → Fin m → ℝ)
    (hh : 0 < h) (admissible : l.admissible h) (one : s.Equation ((steps : ℝ)*h) z X₁)
    (two : s.Equation ((steps : ℝ)*h) z X₂) : Set.EqOn X₁ X₂ (Set.Icc 0 ((steps : ℝ)*h)) := by
  obtain ⟨Y₁,lifted₁,rfl⟩ := (q.source_iff_lifted h steps z X₁ hh).mp one
  obtain ⟨Y₂,lifted₂,rfl⟩ := (q.source_iff_lifted h steps z X₂ hh).mp two
  intro t ht
  have same := l.physical_unique h steps z Y₁ Y₂ hh admissible lifted₁ lifted₂ ht
  exact funext fun i => congrFun same (q.indices (.inl i))

#print axioms Source.Equation.derivative
#print axioms Lift.equation_iff
#print axioms Lift.physical_iff
#print axioms Lift.source_iff_lifted
#print axioms Lift.canonical
#print axioms Lift.unique

end
end SciCert.UQ.CoupledHistoryForcingTrend
