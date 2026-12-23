import SciCert.FEM.GradientRegularization
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual H1 graph-norm approximation and Dirichlet membership for fields
whose essential support is compactly contained in the open domain. This does
not establish the trace-zero P1 boundary case, whose support touches the boundary. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology Pointwise
noncomputable section

theorem graph_tendsto {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ y ∂measure d,‖u y‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) :
    Tendsto (fun n => WithLp.toLp 2
      ((smoothedTest u compact uSupport (kernel d n)).value,
       (smoothedTest u compact uSupport (kernel d n)).gradientValue))
      atTop (𝓝 (WithLp.toLp 2 (u,g) : Pair d)) := by
  have value := value_l2_tendsto u compact uSupport nonnegative bounded
  have gradient := gradient_l2_tendsto weak compact uSupport gSupport gNonnegative gBounded
  exact (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).symm.continuous.continuousAt.tendsto.comp
      (value.prodMk_nhds gradient)

theorem eventually_supported {d : Nat} (u : Values d) {K domain : Set (Point d)}
    (compact : IsCompact K) (supported : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (openDomain : IsOpen domain) (contained : K⊆domain) :
    ∀ᶠ n in atTop,tsupport (smoothValue u (kernel d n))⊆domain := by
  obtain ⟨δ,positive,thickening⟩ := compact.exists_cthickening_subset_open openDomain contained
  have small := (tendsto_order.mp radius_tendsto).2 δ positive
  filter_upwards [small] with n radiusSmall
  apply (value_support u compact supported _).trans
  rw [kernel_support]
  rintro x ⟨y,yMember,z,zMember,rfl⟩
  apply thickening
  apply Metric.mem_cthickening_of_dist_le (y+z) y δ K yMember
  have size : ‖z‖≤radius n := by simpa only [Metric.mem_closedBall,dist_zero_right] using zMember
  simpa only [dist_eq_norm,add_sub_cancel_left] using size.trans radiusSmall.le

/-- A real compact-interior support condition produces a Dirichlet completion
member by the actual smooth approximants. No membership/convergence witness is
provided by a certificate producer. -/
theorem mem_dirichlet_of_compact_support {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K domain : Set (Point d)} (compact : IsCompact K)
    (openDomain : IsOpen domain) (contained : K⊆domain)
    (uSupport : ∀ᵐ y ∂measure d,y∉K → u y=0)
    (gSupport : ∀ᵐ y ∂measure d,y∉K → g y=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ y ∂measure d,‖u y‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) :
    (WithLp.toLp 2 (u,g) : Pair d)∈(raw d domain).topologicalClosure := by
  apply (raw d domain).isClosed_topologicalClosure.mem_of_tendsto
    (graph_tendsto weak compact uSupport gSupport nonnegative bounded gNonnegative gBounded)
  filter_upwards [eventually_supported u compact uSupport openDomain contained] with n supported
  apply (raw d domain).le_topologicalClosure
  refine ⟨smoothValue u (kernel d n),smooth u _,value_compact u compact uSupport _,supported,?_,?_⟩
  · exact (smoothedTest u compact uSupport (kernel d n)).value_ae
  · exact (smoothedTest u compact uSupport (kernel d n)).gradientValue_ae

#print axioms SciCert.FEM.DirichletGraph.Regularization.graph_tendsto
#print axioms SciCert.FEM.DirichletGraph.Regularization.eventually_supported
#print axioms SciCert.FEM.DirichletGraph.Regularization.mem_dirichlet_of_compact_support
end
end SciCert.FEM.DirichletGraph.Regularization
