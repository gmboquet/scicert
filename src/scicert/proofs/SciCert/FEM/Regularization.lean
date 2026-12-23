import SciCert.FEM.P1WeakGradient

/-! Actual convolution regularization of L2 values with certified global weak
gradients. Differentiation uses the pinned compact-kernel theorem; integration
by parts against translated kernels identifies the physical gradient. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set
open scoped ContDiff InnerProductSpace Convolution
noncomputable section

def smoothValue {d : Nat} (u : Values d) (kernel : Test d) : Point d → ℝ :=
  convolution u kernel.function (ContinuousLinearMap.mul ℝ ℝ) (measure d)

def translated {d : Nat} (kernel : Test d) (x : Point d) : Test d where
  function y := kernel.function (x-y)
  smooth := kernel.smooth.comp (contDiff_const.sub contDiff_id)
  compact := kernel.compact.comp_homeomorph (Homeomorph.subLeft x)

theorem translated_partial {d : Nat} (kernel : Test d) (x y : Point d) (i : Fin (d+1)) :
    (translated kernel x).partial i y= -fderiv ℝ kernel.function (x-y) (direction d i) := by
  rw [Test.partial_apply]
  have derivative := (kernel.smooth.differentiable (by simp) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (fun y => kernel.function (x-y)) y (direction d i)=_
  have evaluated := congrArg (fun L : Point d →L[ℝ] ℝ => L (direction d i)) derivative.fderiv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply,ContinuousLinearMap.id_apply,zero_sub,ContinuousLinearMap.neg_apply,map_neg] using evaluated

theorem smooth {d : Nat} (u : Values d) (kernel : Test d) : ContDiff ℝ ∞ (smoothValue u kernel) :=
  kernel.compact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) kernel.smooth

theorem derivative_kernel {d : Nat} (u : Values d) (kernel : Test d) (x : Point d) (i : Fin (d+1)) :
    fderiv ℝ (smoothValue u kernel) x (direction d i)=
      ∫ y,u y*fderiv ℝ kernel.function (x-y) (direction d i) ∂measure d := by
  have localU := (Lp.memLp u).locallyIntegrable (by norm_num)
  have derivative := kernel.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    localU (kernel.smooth.of_le (by simp)) x
  have evaluated := congrArg (fun L : Point d →L[ℝ] ℝ => L (direction d i)) derivative.fderiv
  change fderiv ℝ (smoothValue u kernel) x (direction d i)=_ at evaluated
  rw [evaluated]
  dsimp only
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) localU
    (kernel.compact.fderiv ℝ) (kernel.smooth.continuous_fderiv (by simp))]
  rfl

theorem weak_integration {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) (kernel : Test d) (x : Point d) (i : Fin (d+1)) :
    (∫ y,u y*fderiv ℝ kernel.function (x-y) (direction d i) ∂measure d)=
      ∫ y,g y i*kernel.function (x-y) ∂measure d := by
  have identity := weak (translated kernel x) i
  rw [L2.inner_def,L2.inner_def] at identity
  have left : (∫ y,⟪u y,((translated kernel x).partialValue i : Values d) y⟫_ℝ ∂measure d)=
      -(∫ y,u y*fderiv ℝ kernel.function (x-y) (direction d i) ∂measure d) := by
    trans ∫ y,-(u y*fderiv ℝ kernel.function (x-y) (direction d i)) ∂measure d
    · apply integral_congr_ae
      filter_upwards [(translated kernel x).partialValue_ae i] with y same
      rw [same,translated_partial]
      simp [RCLike.inner_apply,mul_comm]
    · exact integral_neg _
  have right : (∫ y,⟪((coordinate d i).compLp g : Values d) y,
      ((translated kernel x).value : Values d) y⟫_ℝ ∂measure d)=
      ∫ y,g y i*kernel.function (x-y) ∂measure d := by
    apply integral_congr_ae
    filter_upwards [(coordinate d i).coeFn_compLp g,(translated kernel x).value_ae] with y component same
    rw [component,same]
    simp [translated,coordinate_apply,RCLike.inner_apply,mul_comm]
  rw [left,right] at identity
  exact neg_injective identity

/-- Every coordinate of the actual smooth derivative is the convolution of
the certified weak gradient, without a derivative-convergence premise. -/
theorem gradient_component {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) (kernel : Test d) (x : Point d) (i : Fin (d+1)) :
    smoothGradient (smoothValue u kernel) x i=
      ∫ y,g y i*kernel.function (x-y) ∂measure d := by
  change fderiv ℝ (smoothValue u kernel) x (direction d i)=_
  rw [derivative_kernel,weak_integration weak]

#print axioms SciCert.FEM.DirichletGraph.Regularization.translated_partial
#print axioms SciCert.FEM.DirichletGraph.Regularization.smooth
#print axioms SciCert.FEM.DirichletGraph.Regularization.derivative_kernel
#print axioms SciCert.FEM.DirichletGraph.Regularization.weak_integration
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_component
end
end SciCert.FEM.DirichletGraph.Regularization
