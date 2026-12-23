import SciCert.FEM.LipschitzRegularization

/-! The actual P1 L2 class has a unique continuous, globally Lipschitz
representative with source-derived constants and zero values on the actual
mesh boundary. This classical representative does not authorize executable
point evaluation or identify the literal overlap-counting indicator values. -/
namespace SciCert.FEM.SimplexIntegration.RationalP1Data
open MeasureTheory Set
open scoped Topology
noncomputable section
variable {d count : Nat} {mesh : SeparatedMesh (d+1) count} {pairing : FacetPairing mesh}

def lipschitzConstant (data : RationalP1Data mesh pairing) : NNReal :=
  ⟨∑ i,(data.gradientEnvelope i : ℝ),Finset.sum_nonneg (fun i _ => by
    exact_mod_cast data.gradientEnvelope_nonnegative i)⟩

theorem representative_exists (data : RationalP1Data mesh pairing) :
    ∃ f : DirichletGraph.Point d → ℝ,LipschitzWith data.lipschitzConstant f ∧
      (data.value : DirichletGraph.Point d → ℝ)=ᵐ[DirichletGraph.measure d] f :=
  DirichletGraph.Regularization.exists_lipschitz_representative data.isWeakGradient
    (fun i => by exact_mod_cast data.gradientEnvelope_nonnegative i) data.gradient_bound

def representative (data : RationalP1Data mesh pairing) : DirichletGraph.Point d → ℝ :=
  Classical.choose data.representative_exists

theorem representative_lipschitz (data : RationalP1Data mesh pairing) :
    LipschitzWith data.lipschitzConstant data.representative :=
  (Classical.choose_spec data.representative_exists).1

theorem representative_agrees (data : RationalP1Data mesh pairing) :
    (data.value : DirichletGraph.Point d → ℝ)=ᵐ[DirichletGraph.measure d] data.representative :=
  (Classical.choose_spec data.representative_exists).2

theorem representative_bound (data : RationalP1Data mesh pairing) (x : DirichletGraph.Point d) :
    ‖data.representative x‖≤(data.valueEnvelope : ℝ) :=
  DirichletGraph.Regularization.continuous_representative_bound data.value
    data.representative_lipschitz.continuous data.representative_agrees data.value_bound x

theorem interior_support (data : RationalP1Data mesh pairing) :
    interior data.supportSet=MeshVariationalBridge.domain mesh :=
  (CartesianBridge.chart d).toHomeomorph.preimage_interior mesh.domain |>.symm

theorem representative_zero (data : RationalP1Data mesh pairing) (x : DirichletGraph.Point d)
    (outside : x∉MeshVariationalBridge.domain mesh) : data.representative x=0 := by
  apply DirichletGraph.Regularization.continuous_representative_zero data.value
    data.representative_lipschitz.continuous data.representative_agrees data.support_compact data.value_support x
  rwa [data.interior_support]

theorem representative_support (data : RationalP1Data mesh pairing) :
    tsupport data.representative⊆data.supportSet := by
  apply closure_minimal _ data.support_compact.isClosed
  intro x nonzero
  by_contra outside
  apply nonzero
  apply data.representative_zero
  rw [← data.interior_support]
  exact fun inside => outside (interior_subset inside)

theorem representative_compact (data : RationalP1Data mesh pairing) :
    HasCompactSupport data.representative :=
  data.support_compact.of_isClosed_subset isClosed_closure data.representative_support

/-- Positive value levels supply actual compact-interior cutoff supports. -/
theorem representative_level (data : RationalP1Data mesh pairing) {δ : ℝ} (positive : 0<δ) :
    IsCompact {x | δ≤‖data.representative x‖} ∧
      {x | δ≤‖data.representative x‖}⊆MeshVariationalBridge.domain mesh := by
  have result := DirichletGraph.Regularization.representative_level_compact data.value
    data.representative_lipschitz.continuous data.representative_agrees data.support_compact data.value_support positive
  rwa [data.interior_support] at result

theorem representative_unique (data : RationalP1Data mesh pairing) {f : DirichletGraph.Point d → ℝ}
    (continuous : Continuous f)
    (agrees : (data.value : DirichletGraph.Point d → ℝ)=ᵐ[DirichletGraph.measure d] f) :
    f=data.representative :=
  DirichletGraph.Regularization.continuous_representative_unique data.value continuous
    data.representative_lipschitz.continuous agrees data.representative_agrees

#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_exists
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_lipschitz
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_agrees
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_bound
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.interior_support
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_zero
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_support
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_compact
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_level
#print axioms SciCert.FEM.SimplexIntegration.RationalP1Data.representative_unique
end
end SciCert.FEM.SimplexIntegration.RationalP1Data
