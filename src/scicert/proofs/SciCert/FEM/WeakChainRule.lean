import SciCert.FEM.ScalarTransform

/-! The weak chain rule is derived by actual compact smooth approximation
and closedness of the distributional graph. No chain-rule identity or desired
Sobolev membership is accepted as an input witness. -/
namespace SciCert.FEM.DirichletGraph.Regularization.ScalarTransform
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology Pointwise
noncomputable section

theorem component_ae {d : Nat} (T : ScalarTransform) (u : Values d) (g : Gradients d) (i : Fin (d+1)) :
    ((coordinate d i).compLp (T.gradient u g) : Point d → ℝ)=ᵐ[measure d]
      (fun x => deriv T.function (u x)*g x i) := by
  filter_upwards [(coordinate d i).coeFn_compLp (T.gradient u g),T.gradient_ae u g] with x component source
  rw [component,source,coordinate_apply,PiLp.smul_apply,smul_eq_mul]

theorem test_component_ae {d : Nat} (T : ScalarTransform) (t : Test d) (i : Fin (d+1)) :
    ((coordinate d i).compLp (T.test t).gradientValue : Point d → ℝ)=ᵐ[measure d]
      (fun x => deriv T.function (t.function x)*smoothGradient t.function x i) := by
  filter_upwards [(coordinate d i).coeFn_compLp (T.test t).gradientValue,(T.test t).gradientValue_ae]
    with x component gradient
  rw [component,gradient,T.smooth_gradient,coordinate_apply,PiLp.smul_apply,smul_eq_mul]

theorem transformed_gradient_tendsto {d : Nat} (T : ScalarTransform) {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) :
    Tendsto (fun n => (T.test (smoothedTest u compact uSupport (kernel d n))).gradientValue)
      atTop (𝓝 (T.gradient u g)) := by
  let t := fun n => smoothedTest u compact uSupport (kernel d n)
  let L := K+Metric.closedBall (0 : Point d) 1
  have contained : K⊆L := by
    intro x inside
    have zero : (0 : Point d)∈Metric.closedBall 0 1 := Metric.mem_closedBall_self (by norm_num)
    simpa [L] using Set.add_mem_add inside zero
  have compactL : IsCompact L := compact.add (isCompact_closedBall _ _)
  have derivativeBound (n : Nat) (x : Point d) (i : Fin (d+1)) :
      ‖smoothGradient (t n).function x i‖≤G i := by
    change ‖smoothGradient (smoothValue u (kernel d n)) x i‖≤G i
    rw [gradient_component_as_value weak]
    apply value_bound
    filter_upwards [gBounded i,(coordinate d i).coeFn_compLp g] with y bound same
    simpa only [same,coordinate_apply] using bound
  apply gradient_tendsto_of_components
  intro i
  refine l2_tendsto_of_bounded_support _ _ compactL
    (mul_nonneg T.bound.coe_nonneg (gNonnegative i)) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [T.component_ae u g i,gBounded i] with x same bound
    rw [same,norm_mul]
    exact mul_le_mul (T.derivative_bound _) bound (norm_nonneg _) T.bound.coe_nonneg
  · have support := component_support (T.gradient u g) (T.gradient_support u g gSupport) i
    filter_upwards [support] with x zero outside
    exact zero (fun inside => outside (contained inside))
  · intro n
    filter_upwards [T.test_component_ae (t n) i] with x same
    rw [same,norm_mul]
    exact mul_le_mul (T.derivative_bound _) (derivativeBound n x i) (norm_nonneg _) T.bound.coe_nonneg
  · intro n
    filter_upwards [T.test_component_ae (t n) i] with x same outside
    rw [same]
    have outsideSupport : x∉tsupport (t n).function :=
      fun member => outside (common_support u compact uSupport n member)
    have zero := fderiv_of_notMem_tsupport ℝ outsideSupport
    change deriv T.function ((t n).function x)*fderiv ℝ (t n).function x (direction d i)=0
    rw [zero,ContinuousLinearMap.zero_apply,mul_zero]
  · have sequenceAgreement := ae_all_iff.mpr (fun n => T.test_component_ae (t n) i)
    filter_upwards [value_ae_tendsto u,gradient_component_ae_tendsto weak i,
      sequenceAgreement,T.component_ae u g i] with x valueLimit gradientLimit sequenceSame sourceSame
    rw [sourceSame]
    have same : (fun n => ((coordinate d i).compLp (T.test (t n)).gradientValue : Values d) x)=
        (fun n => deriv T.function (smoothValue u (kernel d n) x)*
          smoothGradient (smoothValue u (kernel d n)) x i) := funext sequenceSame
    rw [same]
    exact (T.derivative_continuous.continuousAt.tendsto.comp valueLimit).mul gradientLimit

theorem transformed_value_tendsto {d : Nat} (T : ScalarTransform) (u : Values d)
    {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ y ∂measure d,‖u y‖≤M) :
    Tendsto (fun n => (T.test (smoothedTest u compact uSupport (kernel d n))).value)
      atTop (𝓝 (T.value u)) := by
  simp_rw [T.test_value]
  exact T.value_continuous.continuousAt.tendsto.comp (value_l2_tendsto u compact uSupport nonnegative bounded)

/-- The chain rule for actual compactly supported bounded H1 source fields.
The derivative is the actual derivative of the owned scalar transform. -/
theorem weak_chain_rule {d : Nat} (T : ScalarTransform) {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ y ∂measure d,‖u y‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) :
    IsWeakGradient (T.value u) (T.gradient u g) := by
  have valueLimit := T.transformed_value_tendsto u compact uSupport nonnegative bounded
  have gradientLimit := T.transformed_gradient_tendsto weak compact uSupport gSupport gNonnegative gBounded
  have pairs := (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).symm.continuous.continuousAt.tendsto.comp
      (valueLimit.prodMk_nhds gradientLimit)
  apply (mem_weakGraph (WithLp.toLp 2 (T.value u,T.gradient u g))).mp
  apply (weakGraph_closed d).mem_of_tendsto pairs
  apply Eventually.of_forall
  intro n
  apply (mem_weakGraph _).mpr
  exact (T.test (smoothedTest u compact uSupport (kernel d n))).isWeakGradient

#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.component_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.test_component_ae
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.transformed_gradient_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.transformed_value_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.ScalarTransform.weak_chain_rule
end
end SciCert.FEM.DirichletGraph.Regularization.ScalarTransform
