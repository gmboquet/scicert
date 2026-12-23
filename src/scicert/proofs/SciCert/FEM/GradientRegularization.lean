import SciCert.FEM.StrongRegularization

/-! Strong convergence of the actual weak gradient, in the Euclidean L2 norm. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology Pointwise
noncomputable section

theorem gradient_norm_sq {d : Nat} (g : Gradients d) :
    ‖g‖^2=∑ i,‖(coordinate d i).compLp g‖^2 := by
  have member (i : Fin (d+1)) : MemLp (fun x => g x i) 2 (measure d) := by
    simpa only [coordinate_apply] using (Lp.memLp g).continuousLinearMap_comp (coordinate d i)
  have scalarNorm (i : Fin (d+1)) : ‖(coordinate d i).compLp g‖^2=
      ∫ x,(g x i)^2 ∂measure d := by
    apply norm_sq_of_ae
    simpa only [coordinate_apply] using (coordinate d i).coeFn_compLp g
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,scalarNorm]
  exact integral_finset_sum _ (fun i _ => (member i).integrable_sq)

theorem gradient_tendsto_of_components {d : Nat} (v : Nat → Gradients d) (g : Gradients d)
    (components : ∀ i : Fin (d+1),
      Tendsto (fun n => (coordinate d i).compLp (v n)) atTop (𝓝 ((coordinate d i).compLp g))) :
    Tendsto v atTop (𝓝 g) := by
  have each (i : Fin (d+1)) :
      Tendsto (fun n => ‖(coordinate d i).compLp (v n-g)‖^2) atTop (𝓝 0) := by
    have difference := (components i).sub (tendsto_const_nhds :
      Tendsto (fun _ : Nat => (coordinate d i).compLp g) atTop (𝓝 ((coordinate d i).compLp g)))
    have linear : ∀ n,(coordinate d i).compLp (v n-g)=
        (coordinate d i).compLp (v n)-(coordinate d i).compLp g :=
      fun n => ((coordinate d i).compLpL 2 (measure d)).map_sub (v n) g
    simpa only [linear,sub_self,norm_zero,zero_pow (by decide : 2≠0)] using difference.norm.pow 2
  have squared : Tendsto (fun n => ‖v n-g‖^2) atTop (𝓝 0) := by
    simpa only [gradient_norm_sq,Finset.sum_const_zero] using
      (tendsto_finset_sum Finset.univ (fun i _ => each i))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have roots := Real.continuous_sqrt.continuousAt.tendsto.comp squared
  change Tendsto (fun n => Real.sqrt (‖v n-g‖^2)) atTop (𝓝 (Real.sqrt 0)) at roots
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using roots

def _root_.SciCert.FEM.DirichletGraph.Test.gradientValue {d : Nat} (t : Test d) : Gradients d :=
  (smoothGradient_memLp t.smooth t.compact).toLp (smoothGradient t.function)

theorem _root_.SciCert.FEM.DirichletGraph.Test.gradientValue_ae {d : Nat} (t : Test d) :
    (t.gradientValue : Point d → Vector d)=ᵐ[measure d] smoothGradient t.function :=
  (smoothGradient_memLp t.smooth t.compact).coeFn_toLp

theorem _root_.SciCert.FEM.DirichletGraph.Test.gradientValue_component {d : Nat} (t : Test d)
    (i : Fin (d+1)) : (coordinate d i).compLp t.gradientValue=t.partialValue i := by
  apply Lp.ext
  filter_upwards [(coordinate d i).coeFn_compLp t.gradientValue,t.gradientValue_ae,t.partialValue_ae i]
    with x component gradient partialSame
  rw [component,gradient,partialSame]
  rfl

theorem _root_.SciCert.FEM.DirichletGraph.Test.isWeakGradient {d : Nat} (t : Test d) :
    IsWeakGradient t.value t.gradientValue := by
  intro s i
  rw [t.gradientValue_component]
  exact t.integration_by_parts s i

theorem component_support {d : Nat} (g : Gradients d) {K : Set (Point d)}
    (supported : ∀ᵐ y ∂measure d,y∉K → g y=0) (i : Fin (d+1)) :
    ∀ᵐ y ∂measure d,y∉K → ((coordinate d i).compLp g : Values d) y=0 := by
  filter_upwards [supported,(coordinate d i).coeFn_compLp g] with y source same outside
  rw [same,source outside,map_zero]

theorem component_value {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0) (t : Test d) (i : Fin (d+1)) :
    (coordinate d i).compLp (smoothedTest u compact uSupport t).gradientValue=
      (smoothedTest ((coordinate d i).compLp g) compact (component_support g gSupport i) t).value := by
  apply Lp.ext
  filter_upwards [(coordinate d i).coeFn_compLp (smoothedTest u compact uSupport t).gradientValue,
    (smoothedTest u compact uSupport t).gradientValue_ae,
    (smoothedTest ((coordinate d i).compLp g) compact (component_support g gSupport i) t).value_ae]
    with x component gradient value
  rw [component,gradient,coordinate_apply,value]
  change smoothGradient (smoothValue u t) x i=smoothValue ((coordinate d i).compLp g) t x
  rw [gradient_component weak]
  apply integral_congr_ae
  filter_upwards [(coordinate d i).coeFn_compLp g] with y same
  change g y i*t.function (x-y)=((coordinate d i).compLp g : Values d) y*t.function (x-y)
  rw [same,coordinate_apply]

/-- The gradient of the smooth value, rather than an independently smoothed
or supplied derivative, converges strongly to the certified weak gradient. -/
theorem gradient_l2_tendsto {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0)
    {M : Fin (d+1) → ℝ} (nonnegative : ∀ i,0≤M i)
    (bounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤M i) :
    Tendsto (fun n => (smoothedTest u compact uSupport (kernel d n)).gradientValue) atTop (𝓝 g) := by
  apply gradient_tendsto_of_components
  intro i
  have componentBound : ∀ᵐ y ∂measure d,‖((coordinate d i).compLp g : Values d) y‖≤M i := by
    filter_upwards [bounded i,(coordinate d i).coeFn_compLp g] with y bound same
    simpa only [same,coordinate_apply] using bound
  have tends := value_l2_tendsto ((coordinate d i).compLp g) compact (component_support g gSupport i)
    (nonnegative i) componentBound
  simpa only [component_value weak compact uSupport gSupport] using tends

#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_norm_sq
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_tendsto_of_components
#print axioms SciCert.FEM.DirichletGraph.Test.gradientValue_ae
#print axioms SciCert.FEM.DirichletGraph.Test.gradientValue_component
#print axioms SciCert.FEM.DirichletGraph.Test.isWeakGradient
#print axioms SciCert.FEM.DirichletGraph.Regularization.component_support
#print axioms SciCert.FEM.DirichletGraph.Regularization.component_value
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_l2_tendsto
end
end SciCert.FEM.DirichletGraph.Regularization
