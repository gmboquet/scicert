import SciCert.FEM.CutoffConvergence

/-! Homogeneous Dirichlet membership for bounded compactly supported H1
zero extensions. Value cutoffs have compact-interior supports, their actual
weak gradients are derived, and strong graph convergence passes membership
to the source. The compact essential support may touch the domain boundary. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
noncomputable section

theorem mem_dirichlet_of_bounded_weak_gradient {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {K : Set (Point d)} (compact : IsCompact K)
    (uSupport : ∀ᵐ x ∂measure d,x∉K → u x=0)
    (gSupport : ∀ᵐ x ∂measure d,x∉K → g x=0)
    {M : ℝ} (nonnegative : 0≤M) (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M)
    {G : Fin (d+1) → ℝ} (gNonnegative : ∀ i,0≤G i)
    (gBounded : ∀ i,∀ᵐ x ∂measure d,‖g x i‖≤G i) :
    (WithLp.toLp 2 (u,g) : Pair d)∈(raw d (interior K)).topologicalClosure := by
  obtain ⟨f,lipschitz,agrees⟩ := exists_lipschitz_representative weak gNonnegative gBounded
  have valueLimit := ValueCutoff.cutoff_value_tendsto u compact uSupport nonnegative bounded
  have gradientLimit := ValueCutoff.cutoff_gradient_tendsto weak compact uSupport gSupport
    nonnegative bounded gNonnegative gBounded
  have pairs := (WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
    (α := Values d) (β := Gradients d)).symm.continuous.continuousAt.tendsto.comp
      (valueLimit.prodMk_nhds gradientLimit)
  apply (raw d (interior K)).isClosed_topologicalClosure.mem_of_tendsto pairs
  apply Eventually.of_forall
  intro n
  let T := ValueCutoff.transform n
  let level : Set (Point d) := {x | radius n≤‖f x‖}
  have levelProperties := representative_level_compact u lipschitz.continuous agrees compact uSupport (radius_positive n)
  have levelValue : ∀ᵐ x ∂measure d,x∉level → T.value u x=0 := by
    filter_upwards [T.value_ae u,agrees] with x same source outside
    rw [same,source]
    apply ValueCutoff.value_zero n
    have small : ‖f x‖<radius n := lt_of_not_ge outside
    exact (Real.norm_eq_abs _).symm ▸ small.le
  have levelGradient : ∀ᵐ x ∂measure d,x∉level → T.gradient u g x=0 := by
    filter_upwards [T.gradient_ae u g,agrees] with x same source outside
    rw [same,source]
    change deriv (ValueCutoff.function n) (f x) • g x=0
    rw [ValueCutoff.derivative]
    have small : ‖f x‖<radius n := lt_of_not_ge outside
    rw [ValueCutoff.weight_zero n ((Real.norm_eq_abs _).symm ▸ small.le),zero_smul]
  have valueBound : ∀ᵐ x ∂measure d,‖T.value u x‖≤M := by
    filter_upwards [T.value_ae u,bounded] with x same bound
    rw [same]
    exact (ValueCutoff.value_bound n _).trans bound
  have gradientBound (i : Fin (d+1)) : ∀ᵐ x ∂measure d,‖T.gradient u g x i‖≤G i := by
    simpa only [T,ValueCutoff.transform,NNReal.coe_one,one_mul] using T.gradient_component_bound u g i (gBounded i)
  exact mem_dirichlet_of_compact_support
    (T.weak_chain_rule weak compact uSupport gSupport nonnegative bounded gNonnegative gBounded)
    levelProperties.1 isOpen_interior levelProperties.2 levelValue levelGradient nonnegative valueBound
    gNonnegative gradientBound

#print axioms SciCert.FEM.DirichletGraph.Regularization.mem_dirichlet_of_bounded_weak_gradient
end
end SciCert.FEM.DirichletGraph.Regularization

namespace SciCert.FEM.SimplexIntegration.RationalP1Data
open MeasureTheory Set
noncomputable section
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

/-- An actual source-valued homogeneous Dirichlet state, constructed from
finite geometry, derivative and trace checks. No state/membership field is
supplied by the producer. -/
def dirichlet (data : RationalP1Data mesh pairing) :
    DirichletGraph.Space d (MeshVariationalBridge.domain mesh) := by
  refine ⟨WithLp.toLp 2 (data.value,data.gradientValue),?_⟩
  have membership := DirichletGraph.Regularization.mem_dirichlet_of_bounded_weak_gradient
    data.isWeakGradient data.support_compact data.value_support data.gradient_support
    (by exact_mod_cast data.valueEnvelope_nonnegative) data.value_bound
    (fun i => by exact_mod_cast data.gradientEnvelope_nonnegative i) data.gradient_bound
  rwa [data.interior_support] at membership

theorem dirichlet_value (data : RationalP1Data mesh pairing) :
    DirichletGraph.values (MeshVariationalBridge.domain mesh) data.dirichlet=data.value := rfl

theorem dirichlet_gradient (data : RationalP1Data mesh pairing) :
    DirichletGraph.gradients (MeshVariationalBridge.domain mesh) data.dirichlet=data.gradientValue := rfl

theorem automatic_energy_radius (data : RationalP1Data mesh pairing)
    {loads : Fin count → ℚ} (certificate : MeshVariationalBridge.RationalRT0Certificate mesh pairing loads)
    (boundary : MeshBoundary pairing) (slab : MeshVariationalBridge.Slab mesh) (diffusion : ℚ) (positive : 0<diffusion)
    (radius : ℚ) (nonnegative : 0≤radius)
    (bound : diffusion⁻¹*certificate.residualSquared diffusion data.gradient≤radius^2) :
    ‖(MeshVariationalBridge.gradient mesh (diffusion : ℝ) loads (by exact_mod_cast positive)).map
      ((MeshVariationalBridge.problem mesh (diffusion : ℝ) loads).value
        (slab.stable (diffusion : ℝ) loads (by exact_mod_cast positive)).defined-data.dirichlet)‖≤(radius : ℝ) :=
  data.energy_radius_of_value certificate boundary slab diffusion positive data.dirichlet rfl radius nonnegative bound

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.dirichlet
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.dirichlet_value
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.dirichlet_gradient
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.automatic_energy_radius
end
end SciCert.FEM.SimplexIntegration.RationalP1Data
