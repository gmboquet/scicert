import SciCert.FEM.Regularization
import SciCert.Foundation.Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-! A concrete positive unit-mass compact smooth approximate identity.
Both values and certified weak gradients converge almost everywhere. The
strong graph-norm and domain-support conclusions require further arguments. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology
noncomputable section

def radius (n : Nat) : ℝ := ((n : ℝ)+1)⁻¹

theorem radius_positive (n : Nat) : 0<radius n := by unfold radius;positivity

def bump (d n : Nat) : ContDiffBump (0 : Point d) where
  rIn := radius n/2
  rOut := radius n
  rIn_pos := div_pos (radius_positive n) (by norm_num)
  rIn_lt_rOut := by have positive := radius_positive n;linarith

def kernel (d n : Nat) : Test d where
  function := (bump d n).normed (measure d)
  smooth := (bump d n).contDiff_normed
  compact := (bump d n).hasCompactSupport_normed

theorem kernel_nonnegative (d n : Nat) (x : Point d) : 0≤(kernel d n).function x :=
  (bump d n).nonneg_normed x

theorem kernel_mass (d n : Nat) : (∫ x,(kernel d n).function x ∂measure d)=1 :=
  (bump d n).integral_normed

theorem kernel_support (d n : Nat) : tsupport (kernel d n).function=Metric.closedBall 0 (radius n) :=
  (bump d n).tsupport_normed_eq

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) := by
  simpa only [radius,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat

theorem radius_le_one (n : Nat) : radius n≤1 := by
  unfold radius
  apply inv_le_one_of_one_le₀
  have nonnegative := Nat.cast_nonneg (α := ℝ) n
  linarith

theorem scalar_swap {d : Nat} (f : Point d → ℝ) (t : Test d) (x : Point d) :
    (∫ y,f y*t.function (x-y) ∂measure d)=
      convolution t.function f (ContinuousLinearMap.lsmul ℝ ℝ) (measure d) x := by
  have swapped := convolution_eq_swap (L := ContinuousLinearMap.mul ℝ ℝ)
    (μ := measure d) (f := f) (g := t.function) (x := x)
  change (convolution f t.function (ContinuousLinearMap.mul ℝ ℝ) (measure d) x)=_
  rw [swapped,convolution_def]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

theorem value_ae_tendsto {d : Nat} (u : Values d) :
    ∀ᵐ x ∂measure d,Tendsto (fun n => smoothValue u (kernel d n) x) atTop (𝓝 (u x)) := by
  have result := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := measure d) (φ := fun n => bump d n) (K := 2) radius_tendsto
    (Eventually.of_forall (fun n => by change radius n≤2*(radius n/2);ring_nf;exact le_rfl))
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  filter_upwards [result] with x tends
  have same : (fun n => smoothValue u (kernel d n) x)=
      (fun n => convolution ((bump d n).normed (measure d)) (fun y => u y)
        (ContinuousLinearMap.lsmul ℝ ℝ) (measure d) x) := by
    funext n
    exact scalar_swap (fun y => u y) (kernel d n) x
  rw [same]
  exact tends

theorem gradient_component_ae_tendsto {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) (i : Fin (d+1)) :
    ∀ᵐ x ∂measure d,Tendsto (fun n => smoothGradient (smoothValue u (kernel d n)) x i) atTop (𝓝 (g x i)) := by
  have member : MemLp (fun x => g x i) 2 (measure d) := by
    simpa only [coordinate_apply] using (Lp.memLp g).continuousLinearMap_comp (coordinate d i)
  have result := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := measure d) (φ := fun n => bump d n) (K := 2) radius_tendsto
    (Eventually.of_forall (fun n => by change radius n≤2*(radius n/2);ring_nf;exact le_rfl))
    (member.locallyIntegrable (by norm_num))
  filter_upwards [result] with x tends
  have same : (fun n => smoothGradient (smoothValue u (kernel d n)) x i)=
      (fun n => convolution ((bump d n).normed (measure d)) (fun y => g y i)
        (ContinuousLinearMap.lsmul ℝ ℝ) (measure d) x) := by
    funext n
    exact (gradient_component weak _ _ _).trans (scalar_swap (fun y => g y i) (kernel d n) x)
  rw [same]
  exact tends

theorem gradient_ae_tendsto {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) :
    ∀ᵐ x ∂measure d,Tendsto (fun n => smoothGradient (smoothValue u (kernel d n)) x) atTop (𝓝 (g x)) := by
  have every : ∀ i : Fin (d+1),∀ᵐ x ∂measure d,
      Tendsto (fun n => smoothGradient (smoothValue u (kernel d n)) x i) atTop (𝓝 (g x i)) :=
    gradient_component_ae_tendsto weak
  filter_upwards [ae_all_iff.mpr every] with x all
  have coordinates := tendsto_pi_nhds.mpr all
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d+1) => ℝ)).continuousAt.tendsto.comp coordinates

#print axioms SciCert.FEM.DirichletGraph.Regularization.radius_positive
#print axioms SciCert.FEM.DirichletGraph.Regularization.kernel_nonnegative
#print axioms SciCert.FEM.DirichletGraph.Regularization.kernel_mass
#print axioms SciCert.FEM.DirichletGraph.Regularization.kernel_support
#print axioms SciCert.FEM.DirichletGraph.Regularization.radius_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.radius_le_one
#print axioms SciCert.FEM.DirichletGraph.Regularization.scalar_swap
#print axioms SciCert.FEM.DirichletGraph.Regularization.value_ae_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_component_ae_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_ae_tendsto
#print axioms ContDiffBump.integral_normed
#print axioms ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
end
end SciCert.FEM.DirichletGraph.Regularization
