import SciCert.UQ.CoupledHistoryEquation
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Existence of a shared physical trajectory for the original affine ODE. -/
namespace SciCert.UQ.CoupledHistoryFlow

open scoped BigOperators
open SciCert.Statistics.ContinuousForwardOriginals (Form)
noncomputable section

private abbrev Augmented (d : Nat) := (Fin d → ℝ) × ℝ

private def component {d : Nat} (i : Fin d) : Augmented d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)

private def constantBlock {n d : Nat} (l : Law n d) : Augmented d →L[ℝ] Augmented d :=
  let row (i : Fin d) : Augmented d →L[ℝ] ℝ :=
    ∑ j, (l.matrix i j : ℝ) • component j
  (ContinuousLinearMap.pi row).prod 0

private def forcingVector {n d : Nat} (l : Law n d) (z : Fin n → ℝ) : Augmented d :=
  (fun i => (l.forcing i).value z, 0)

/-- The extra coordinate multiplies the constant forcing and has derivative zero. -/
private def generator {n d : Nat} (l : Law n d) (z : Fin n → ℝ) :
    Augmented d →L[ℝ] Augmented d :=
  constantBlock l + (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).smulRight (forcingVector l z)

private theorem generator_component {n d : Nat} (l : Law n d) (z : Fin n → ℝ)
    (x : Augmented d) (i : Fin d) :
    (generator l z x).1 i = (∑ j, (l.matrix i j : ℝ)*x.1 j) + (l.forcing i).value z*x.2 := by
  change (∑ j, (l.matrix i j : ℝ) • component j) x + x.2 * (l.forcing i).value z = _
  rw [mul_comm x.2 ((l.forcing i).value z)]
  simp [component,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]

private theorem generator_last {n d : Nat} (l : Law n d) (z : Fin n → ℝ) (x : Augmented d) :
    (generator l z x).2 = 0 := by
  change (0 : ℝ) + x.2 * 0 = 0
  ring

theorem form_value_continuous (n : Nat) (f : Form) : Continuous (fun z : Fin n → ℝ => f.value z) := by
  unfold Form.value
  exact continuous_const.add (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))

private theorem generator_continuous {n d : Nat} (l : Law n d) : Continuous (generator l) := by
  have hf : Continuous (forcingVector l) :=
    (continuous_pi fun i => form_value_continuous n (l.forcing i)).prodMk continuous_const
  let column := ContinuousLinearMap.smulRightL ℝ (Augmented d) (Augmented d)
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ)
  change Continuous (fun z => constantBlock l + column (forcingVector l z))
  exact continuous_const.add (column.continuous.comp hf)

private def orbit {d : Nat} (A : Augmented d →L[ℝ] Augmented d) (x : Augmented d) (t : ℝ) :
    Augmented d :=
  NormedSpace.exp ℝ (t • A) x

private theorem orbit_derivative {d : Nat} (A : Augmented d →L[ℝ] Augmented d)
    (x : Augmented d) (t : ℝ) : HasDerivAt (orbit A x) (A (orbit A x t)) t :=
  (ContinuousLinearMap.apply ℝ (Augmented d) x).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' A t)

private def initialVector {n d : Nat} (l : Law n d) (z : Fin n → ℝ) : Augmented d :=
  (fun i => (l.initial i).value z, 1)

/-- The original state vector at a shared nuisance assignment and elapsed time. -/
def Law.trajectory {n d : Nat} (l : Law n d) (z : Fin n → ℝ) (t : ℝ) : Fin d → ℝ :=
  (orbit (generator l z) (initialVector l z) t).1

theorem Law.trajectory_equation {n d : Nat} (l : Law n d) (T : ℝ) (z : Fin n → ℝ) :
    l.Equation T z (l.trajectory z) := by
  let A := generator l z
  let x := initialVector l z
  let X := orbit A x
  let Y := fun t : ℝ => (X t).1
  have initial : X 0 = x := by simp [X,orbit]
  have evolves (t : ℝ) : HasDerivAt X (A (X t)) t := orbit_derivative A x t
  have lastDerivative (t : ℝ) : HasDerivAt (fun u => (X u).2) 0 t := by
    have projected : HasDerivAt (fun u => (X u).2) ((A (X t)).2) t :=
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt t (evolves t)
    simpa only [A,generator_last] using projected
  have last (t : ℝ) : (X t).2 = 1 := by
    have equal := is_const_of_deriv_eq_zero (f := fun u => (X u).2)
      (fun u => (lastDerivative u).differentiableAt) (fun u => (lastDerivative u).deriv) t 0
    simpa only [initial,x,initialVector] using equal
  have derivative (i : Fin d) (t : ℝ) :
      HasDerivAt (fun u => Y u i) (l.physicalRhs z Y i t) t := by
    have projected : HasDerivAt (fun u => Y u i) ((A (X t)).1 i) t :=
      (component i).hasFDerivAt.comp_hasDerivAt t (evolves t)
    simpa only [A,generator_component,last,mul_one,Law.physicalRhs,Y] using projected
  have cont (i : Fin d) : Continuous (fun t => Y t i) :=
    continuous_iff_continuousAt.mpr fun t => (derivative i t).continuousAt
  have start (i : Fin d) : Y 0 i = (l.initial i).value z := by simp only [Y,initial,x,initialVector]
  change l.Equation T z Y
  refine ⟨start,fun i => (cont i).continuousOn,?_⟩
  intro i t _
  have rhs : Continuous (l.physicalRhs z Y i) := by
    unfold Law.physicalRhs
    apply Continuous.add _ continuous_const
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (cont j)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Y u i) (f' := l.physicalRhs z Y i)
    (fun u _ => derivative i u) (rhs.intervalIntegrable 0 t)
  rw [integral]
  change Y t i = (l.initial i).value z + (Y t i - Y 0 i)
  rw [start i]
  ring

/-- Joint continuity permits the elapsed sampling time to depend on the same
physical assignment that determines the initial state and forcing. -/
theorem Law.trajectory_continuous {n d : Nat} (l : Law n d) :
    Continuous (fun p : (Fin n → ℝ) × ℝ => l.trajectory p.1 p.2) := by
  have hx : Continuous (initialVector l) :=
    (continuous_pi fun i => form_value_continuous n (l.initial i)).prodMk continuous_const
  have scaled : Continuous (fun p : (Fin n → ℝ) × ℝ => p.2 • generator l p.1) :=
    continuous_snd.smul ((generator_continuous l).comp continuous_fst)
  have propagator := (NormedSpace.exp_continuous (𝕂 := ℝ)).comp scaled
  exact continuous_fst.comp (propagator.clm_apply (hx.comp continuous_fst))

/-- Each assignment to the shared nuisance coordinates has a true trajectory over
the whole finite horizon, for every registered generator and affine forcing. -/
theorem Law.exists_equation {n d : Nat} (l : Law n d) (T : ℝ) (z : Fin n → ℝ) :
    ∃ Y : ℝ → Fin d → ℝ, l.Equation T z Y :=
  ⟨l.trajectory z,l.trajectory_equation T z⟩

theorem Law.exists_physical {n d : Nat} (l : Law n d) (h : ℚ) (steps : Nat)
    (z : Fin n → ℝ) (hh : 0 < h) : ∃ Y : ℝ → Fin d → ℝ, l.Physical h steps z Y := by
  obtain ⟨Y,eqn⟩ := l.exists_equation ((steps : ℝ)*h) z
  exact ⟨Y,(l.physical_iff_equation h steps z Y hh).mpr eqn⟩

#print axioms Law.exists_equation
#print axioms Law.exists_physical
#print axioms Law.trajectory_equation
#print axioms Law.trajectory_continuous
end
end SciCert.UQ.CoupledHistoryFlow
