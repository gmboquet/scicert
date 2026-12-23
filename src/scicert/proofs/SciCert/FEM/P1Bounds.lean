import SciCert.FEM.GraphRegularization

/-! Source-computable essential bounds and compact supports for the actual
assembled P1 value and weak gradient. Bounds include literal overlap sums;
no pointwise continuity of the indicator representative is presumed. -/
namespace SciCert.FEM.SimplexIntegration
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
noncomputable section

theorem p1Reference_bound {n : Nat} (values : Fin (n+1) → ℝ)
    {x : Coordinates n} (inside : x∈reference n) :
    ‖p1Reference values x‖≤∑ k,|values k| := by
  have nonnegative := (barycentric_nonnegative x).mp inside
  have upper (k : Fin (n+1)) : barycentric x k≤1 := by
    have result := Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ k)
    simpa only [barycentric_sum] using result
  rw [p1Reference_barycentric]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,Real.norm_of_nonneg (nonnegative k),Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (upper k)

theorem Cell.p1_bound {n : Nat} (cell : Cell n) (values : Fin (n+1) → ℝ)
    {y : Coordinates n} (inside : y∈cell.domain) :
    ‖cell.p1 values y‖≤∑ k,|values k| := by
  obtain ⟨x,inside,rfl⟩ := inside
  rw [cell.p1_map]
  exact p1Reference_bound values inside

theorem SeparatedMesh.scalar_field_bound {n count : Nat} (mesh : SeparatedMesh n count)
    (fields : Fin count → Coordinates n → ℝ) (bounds : Fin count → ℝ)
    (nonnegative : ∀ i,0≤bounds i)
    (bounded : ∀ i,∀ y∈(mesh.cell i).domain,‖fields i y‖≤bounds i)
    (y : Coordinates n) : ‖mesh.field fields y‖≤∑ i,bounds i := by
  classical
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases inside : y∈(mesh.cell i).domain
  · rw [Set.indicator_of_mem inside]
    exact bounded i y inside
  · rw [Set.indicator_of_notMem inside,norm_zero]
    exact nonnegative i

namespace RationalP1Data
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

def valueEnvelope (data : RationalP1Data mesh pairing) : ℚ :=
  ∑ i,∑ k,|data.nodalValues (data.cellNodes i k)|

def gradientEnvelope (data : RationalP1Data mesh pairing) (j : Fin (d+1)) : ℚ :=
  ∑ i,|data.gradient i j|

def supportSet (data : RationalP1Data mesh pairing) : Set (DirichletGraph.Point d) :=
  (CartesianBridge.chart d) ⁻¹' mesh.domain

theorem support_compact (data : RationalP1Data mesh pairing) : IsCompact data.supportSet :=
  (CartesianBridge.chart d).toHomeomorph.isCompact_preimage.mpr mesh.domain_compact

theorem valueEnvelope_nonnegative (data : RationalP1Data mesh pairing) : 0≤data.valueEnvelope :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem gradientEnvelope_nonnegative (data : RationalP1Data mesh pairing) (j : Fin (d+1)) :
    0≤data.gradientEnvelope j := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem field_bound (data : RationalP1Data mesh pairing) (y : Coordinates (d+1)) :
    ‖data.field y‖≤(data.valueEnvelope : ℝ) := by
  have bound := mesh.scalar_field_bound (fun i => (mesh.cell i).p1 (data.localValues i))
    (fun i => ∑ k,|data.localValues i k|)
    (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    (fun i _ inside => (mesh.cell i).p1_bound _ inside) y
  simpa only [field,valueEnvelope,localValues,Rat.cast_sum,Rat.cast_abs] using bound

theorem gradientField_bound (data : RationalP1Data mesh pairing)
    (y : Coordinates (d+1)) (j : Fin (d+1)) :
    ‖data.gradientField y j‖≤(data.gradientEnvelope j : ℝ) := by
  have same : data.gradientField y j=
      mesh.field (fun i _ => (data.gradient i j : ℝ)) y := by
    classical
    simp only [gradientField,SeparatedMesh.field,Finset.sum_apply,Set.indicator_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [same]
  have bound := mesh.scalar_field_bound (fun i _ => (data.gradient i j : ℝ))
    (fun i => |(data.gradient i j : ℝ)|) (fun _ => abs_nonneg _)
    (fun _ _ _ => by rw [Real.norm_eq_abs]) y
  simpa only [gradientEnvelope,Rat.cast_sum,Rat.cast_abs] using bound

theorem value_support (data : RationalP1Data mesh pairing) :
    ∀ᵐ y ∂DirichletGraph.measure d,y∉data.supportSet → data.value y=0 := by
  filter_upwards [CartesianBridge.source_agrees data.field_memLp] with y same outside
  rw [value,same]
  exact mesh.field_zero_of_notMem _ outside

theorem gradient_support (data : RationalP1Data mesh pairing) :
    ∀ᵐ y ∂DirichletGraph.measure d,y∉data.supportSet → data.gradientValue y=0 := by
  filter_upwards [CartesianBridge.flux_agrees data.gradientField_memLp] with y same outside
  rw [gradientValue,same]
  change CartesianBridge.toVector d (data.gradientField (CartesianBridge.chart d y))=0
  rw [show data.gradientField (CartesianBridge.chart d y)=0 from mesh.field_zero_of_notMem _ outside,map_zero]

theorem value_bound (data : RationalP1Data mesh pairing) :
    ∀ᵐ y ∂DirichletGraph.measure d,‖data.value y‖≤(data.valueEnvelope : ℝ) := by
  filter_upwards [CartesianBridge.source_agrees data.field_memLp] with y same
  rw [value,same]
  exact data.field_bound _

theorem gradient_bound (data : RationalP1Data mesh pairing) (j : Fin (d+1)) :
    ∀ᵐ y ∂DirichletGraph.measure d,‖data.gradientValue y j‖≤(data.gradientEnvelope j : ℝ) := by
  filter_upwards [CartesianBridge.flux_agrees data.gradientField_memLp] with y same
  rw [gradientValue,same]
  exact data.gradientField_bound _ j

/-- Actual source-defined, generally nonsmooth finite-element values and
derivatives converge in the full H1 graph norm under the owned smoothings. -/
theorem strong_approximation (data : RationalP1Data mesh pairing) :
    Tendsto (fun n => WithLp.toLp 2
      ((DirichletGraph.Regularization.smoothedTest data.value data.support_compact data.value_support
          (DirichletGraph.Regularization.kernel d n)).value,
       (DirichletGraph.Regularization.smoothedTest data.value data.support_compact data.value_support
          (DirichletGraph.Regularization.kernel d n)).gradientValue))
      atTop (𝓝 (WithLp.toLp 2 (data.value,data.gradientValue) : DirichletGraph.Pair d)) :=
  DirichletGraph.Regularization.graph_tendsto data.isWeakGradient data.support_compact data.value_support
    data.gradient_support (by exact_mod_cast data.valueEnvelope_nonnegative) data.value_bound
    (fun i => by exact_mod_cast data.gradientEnvelope_nonnegative i) data.gradient_bound

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.support_compact
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.valueEnvelope_nonnegative
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradientEnvelope_nonnegative
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.field_bound
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradientField_bound
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.value_support
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradient_support
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.value_bound
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.gradient_bound
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.strong_approximation
end RationalP1Data
#print axioms SciCert.FEM.SimplexIntegration.p1Reference_bound
#print axioms SciCert.FEM.SimplexIntegration.Cell.p1_bound
#print axioms SciCert.FEM.SimplexIntegration.SeparatedMesh.scalar_field_bound
end
end SciCert.FEM.SimplexIntegration
