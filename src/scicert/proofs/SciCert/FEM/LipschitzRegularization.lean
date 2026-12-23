import SciCert.FEM.P1Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-! An actual globally Lipschitz representative from a certified bounded weak
gradient. The representative is derived by uniform Lipschitz bounds on the
actual mollifications and extension of their almost-everywhere limit. -/
namespace SciCert.FEM.DirichletGraph.Regularization
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Convolution Topology
noncomputable section

theorem chart_component_bound (d : Nat) (v : Point d) (i : Fin (d+1)) :
    ‖CartesianBridge.chart d v i‖≤‖v‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact norm_fst_le v
  · exact (norm_le_pi_norm v.2 j).trans (norm_snd_le v)

theorem differential_bound {d : Nat} {f : Point d → ℝ}
    {G : Fin (d+1) → ℝ} (nonnegative : ∀ i,0≤G i) (p : Point d)
    (bounded : ∀ i,‖smoothGradient f p i‖≤G i) :
    ‖fderiv ℝ f p‖≤∑ i,G i := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun i _ => nonnegative i))
  intro v
  have expansion := SimplexIntegration.linear_apply_sum
    ((fderiv ℝ f p).comp (CartesianBridge.chart d).symm.toContinuousLinearMap) (CartesianBridge.chart d v)
  change fderiv ℝ f p ((CartesianBridge.chart d).symm (CartesianBridge.chart d v))=
    ∑ i,CartesianBridge.chart d v i*fderiv ℝ f p ((CartesianBridge.chart d).symm (Pi.single i 1)) at expansion
  rw [(CartesianBridge.chart d).symm_apply_apply] at expansion
  simp_rw [CartesianBridge.inverse_direction] at expansion
  rw [expansion]
  calc
    _ ≤ ∑ i,‖CartesianBridge.chart d v i*fderiv ℝ f p (direction d i)‖ := norm_sum_le _ _
    _ ≤ ∑ i,‖v‖*G i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (chart_component_bound d v i) (bounded i) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i,G i)*‖v‖ := by rw [← Finset.mul_sum,mul_comm]

theorem gradient_component_as_value {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) (t : Test d) (x : Point d) (i : Fin (d+1)) :
    smoothGradient (smoothValue u t) x i=smoothValue ((coordinate d i).compLp g) t x := by
  rw [gradient_component weak]
  apply integral_congr_ae
  filter_upwards [(coordinate d i).coeFn_compLp g] with y same
  change g y i*t.function (x-y)=((coordinate d i).compLp g : Values d) y*t.function (x-y)
  rw [same,coordinate_apply]

theorem mollification_lipschitz {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {G : Fin (d+1) → ℝ}
    (nonnegative : ∀ i,0≤G i) (bounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) (n : Nat) :
    LipschitzWith ⟨∑ i,G i,Finset.sum_nonneg (fun i _ => nonnegative i)⟩
      (smoothValue u (kernel d n)) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((smooth u _).differentiable (by simp))
  intro x
  change ‖fderiv ℝ (smoothValue u (kernel d n)) x‖≤∑ i,G i
  apply differential_bound nonnegative
  intro i
  rw [gradient_component_as_value weak]
  apply value_bound
  filter_upwards [bounded i,(coordinate d i).coeFn_compLp g] with y bound same
  simpa only [same,coordinate_apply] using bound

/-- Bounded certified weak gradients produce a Lipschitz representative of
the actual L2 value, without continuity or point values supplied as premises. -/
theorem exists_lipschitz_representative {d : Nat} {u : Values d} {g : Gradients d}
    (weak : IsWeakGradient u g) {G : Fin (d+1) → ℝ}
    (nonnegative : ∀ i,0≤G i) (bounded : ∀ i,∀ᵐ y ∂measure d,‖g y i‖≤G i) :
    ∃ f : Point d → ℝ,
      LipschitzWith ⟨∑ i,G i,Finset.sum_nonneg (fun i _ => nonnegative i)⟩ f ∧
      (u : Point d → ℝ)=ᵐ[measure d] f := by
  let S : Set (Point d) := {x | Tendsto (fun n => smoothValue u (kernel d n) x) atTop (𝓝 (u x))}
  have on : LipschitzOnWith ⟨∑ i,G i,Finset.sum_nonneg (fun i _ => nonnegative i)⟩
      (u : Point d → ℝ) S := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    exact le_of_tendsto (hx.dist hy) (Eventually.of_forall (fun n =>
      (mollification_lipschitz weak nonnegative bounded n).dist_le_mul x y))
  obtain ⟨f,lipschitz,agrees⟩ := on.extend_real
  refine ⟨f,lipschitz,?_⟩
  filter_upwards [value_ae_tendsto u] with x converges
  exact agrees converges

theorem continuous_representative_unique {d : Nat} (u : Values d)
    {f h : Point d → ℝ} (hf : Continuous f) (hh : Continuous h)
    (fAgrees : (u : Point d → ℝ)=ᵐ[measure d] f)
    (hAgrees : (u : Point d → ℝ)=ᵐ[measure d] h) : f=h :=
  (hf.ae_eq_iff_eq hh (μ := measure d)).mp (fAgrees.symm.trans hAgrees)

theorem continuous_representative_bound {d : Nat} (u : Values d) {f : Point d → ℝ}
    (continuous : Continuous f) (agrees : (u : Point d → ℝ)=ᵐ[measure d] f)
    {M : ℝ} (bounded : ∀ᵐ x ∂measure d,‖u x‖≤M) (x : Point d) : ‖f x‖≤M := by
  have bound : ∀ᵐ x ∂measure d,‖f x‖≤M := by
    filter_upwards [agrees,bounded] with x same bound
    rwa [← same]
  have closed : IsClosed {x | ‖f x‖≤M} := isClosed_le continuous.norm continuous_const
  have total : {x | ‖f x‖≤M}=Set.univ := by
    rw [← closed.closure_eq]
    exact (MeasureTheory.Measure.dense_of_ae bound).closure_eq
  change x∈{x | ‖f x‖≤M}
  rw [total]
  trivial

/-- The actual continuous representative vanishes even on the boundary of
the compact essential support, not just almost everywhere outside it. -/
theorem continuous_representative_zero {d : Nat} (u : Values d) {f : Point d → ℝ}
    (continuous : Continuous f) (agrees : (u : Point d → ℝ)=ᵐ[measure d] f)
    {K : Set (Point d)} (compact : IsCompact K)
    (supported : ∀ᵐ x ∂measure d,x∉K → u x=0) :
    ∀ x,x∉interior K → f x=0 := by
  have zero : f=ᵐ[(measure d).restrict Kᶜ] (0 : Point d → ℝ) := by
    apply (ae_restrict_iff' compact.measurableSet.compl).mpr
    filter_upwards [supported,agrees] with x source same outside
    exact same.symm.trans (source outside)
  have exterior := MeasureTheory.Measure.eqOn_open_of_ae_eq zero compact.isClosed.isOpen_compl
    continuous.continuousOn continuous_const.continuousOn
  have closed : IsClosed {x | f x=0} := isClosed_eq continuous continuous_const
  have extended : closure Kᶜ⊆{x | f x=0} := closure_minimal exterior closed
  intro x outside
  apply extended
  rwa [closure_compl]

/-- Every nonzero value level of the continuous representative has compact
support strictly inside the interior of its essential-support set. -/
theorem representative_level_compact {d : Nat} (u : Values d) {f : Point d → ℝ}
    (continuous : Continuous f) (agrees : (u : Point d → ℝ)=ᵐ[measure d] f)
    {K : Set (Point d)} (compact : IsCompact K)
    (supported : ∀ᵐ x ∂measure d,x∉K → u x=0) {δ : ℝ} (positive : 0<δ) :
    IsCompact {x | δ≤‖f x‖} ∧ {x | δ≤‖f x‖}⊆interior K := by
  have contained : {x | δ≤‖f x‖}⊆interior K := by
    intro x inside
    by_contra outside
    have zero := continuous_representative_zero u continuous agrees compact supported x outside
    have bound : δ≤‖f x‖ := inside
    rw [zero,norm_zero] at bound
    exact (not_le_of_gt positive) bound
  exact ⟨compact.of_isClosed_subset (isClosed_le continuous_const continuous.norm)
    (contained.trans interior_subset),contained⟩

#print axioms SciCert.FEM.DirichletGraph.Regularization.chart_component_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.differential_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.gradient_component_as_value
#print axioms SciCert.FEM.DirichletGraph.Regularization.mollification_lipschitz
#print axioms SciCert.FEM.DirichletGraph.Regularization.exists_lipschitz_representative
#print axioms SciCert.FEM.DirichletGraph.Regularization.continuous_representative_unique
#print axioms SciCert.FEM.DirichletGraph.Regularization.continuous_representative_bound
#print axioms SciCert.FEM.DirichletGraph.Regularization.continuous_representative_zero
#print axioms SciCert.FEM.DirichletGraph.Regularization.representative_level_compact
end
end SciCert.FEM.DirichletGraph.Regularization
