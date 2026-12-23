import SciCert.FEM.SourceFamily

/-! Actual bounded integral outputs, with computable physical cell moments.
Source-indexed finite certificates are defined in SourceIntegral. -/
namespace SciCert.FEM.DirichletGraph.IntegralOutput
open scoped InnerProductSpace
noncomputable section
variable {d : Nat}

def output (domain : Set (Point d)) (density : Values d) : Space d domain →L[ℝ] ℝ :=
  (innerSL ℝ density).comp (values domain)

def energy (domain : Set (Point d)) (diffusion : ℝ) (positive : 0<diffusion) :
    Space d domain →L[ℝ] Gradients d := (weightedGradient domain diffusion 0 positive).map

theorem energy_norm (domain : Set (Point d)) (diffusion : ℝ) (positive : 0<diffusion)
    (v : Space d domain) : ‖energy domain diffusion positive v‖=Real.sqrt diffusion*‖gradients domain v‖ := by
  change ‖Real.sqrt diffusion • gradients domain v‖=_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem density_slope (densityNorm width diffusion bound : ℝ)
    (densityNonnegative : 0≤densityNorm) (widthNonnegative : 0≤width)
    (positive : 0<diffusion) (boundNonnegative : 0≤bound)
    (budget : densityNorm^2*width^2≤diffusion*bound^2) :
    densityNorm*width≤bound*Real.sqrt diffusion := by
  apply (sq_le_sq₀ (mul_nonneg densityNonnegative widthNonnegative)
    (mul_nonneg boundNonnegative (Real.sqrt_nonneg _))).mp
  calc
    (densityNorm*width)^2=densityNorm^2*width^2 := by ring
    _ ≤ diffusion*bound^2 := budget
    _ = (bound*Real.sqrt diffusion)^2 := by rw [mul_pow,Real.sq_sqrt positive.le];ring

theorem error_from_energy (domain : Set (Point d)) (diffusion : ℝ) (positive : 0<diffusion)
    {a b : ℝ} (ordered : a≤b) (contained : ∀ x∈domain,a<x.1 ∧ x.1<b)
    (density : Values d) (bound : ℝ) (nonnegative : 0≤bound)
    (budget : ‖density‖^2*(b-a)^2≤diffusion*bound^2) (v w : Space d domain) :
    |output domain density v-output domain density w|≤bound*‖energy domain diffusion positive (v-w)‖ := by
  have slope := density_slope ‖density‖ (b-a) diffusion bound (norm_nonneg _)
    (sub_nonneg.mpr ordered) positive nonnegative budget
  rw [← map_sub]
  change |⟪density,values domain (v-w)⟫_ℝ|≤_
  calc
    _ ≤ ‖density‖*‖values domain (v-w)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖density‖*((b-a)*‖gradients domain (v-w)‖) :=
      mul_le_mul_of_nonneg_left (poincare ordered contained (v-w)) (norm_nonneg _)
    _ = (‖density‖*(b-a))*‖gradients domain (v-w)‖ := by ring
    _ ≤ (bound*Real.sqrt diffusion)*‖gradients domain (v-w)‖ :=
      mul_le_mul_of_nonneg_right slope (norm_nonneg _)
    _ = bound*‖energy domain diffusion positive (v-w)‖ := by rw [energy_norm];ring

theorem output_radius (domain : Set (Point d)) (diffusion : ℝ) (positive : 0<diffusion)
    {a b : ℝ} (ordered : a≤b) (contained : ∀ x∈domain,a<x.1 ∧ x.1<b)
    (density : Values d) (bound radius : ℝ) (nonnegative : 0≤bound)
    (budget : ‖density‖^2*(b-a)^2≤diffusion*bound^2) (v w : Space d domain)
    (error : ‖energy domain diffusion positive (v-w)‖≤radius) :
    |output domain density v-output domain density w|≤bound*radius :=
  (error_from_energy domain diffusion positive ordered contained density bound nonnegative budget v w).trans
    (mul_le_mul_of_nonneg_left error nonnegative)

#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.energy_norm
#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.density_slope
#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.error_from_energy
#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.output_radius
end
end SciCert.FEM.DirichletGraph.IntegralOutput


namespace SciCert.FEM.MeshVariationalBridge.IntegralOutput
open MeasureTheory Set SimplexIntegration
open scoped BigOperators
noncomputable section
variable {d count : Nat}

theorem density_norm_sq (mesh : SeparatedMesh (d+1) count) (density : Fin count → ℚ) :
    ‖loadValues mesh density‖^2=∑ i,(mesh.cell i).jacobian/((d+1).factorial : ℝ)*(density i : ℝ)^2 := by
  unfold loadValues
  rw [CartesianBridge.source_norm_sq]
  have localIntegrable (i : Fin count) : IntegrableOn (fun _ : Coordinates (d+1) => (density i : ℝ)^2)
      (mesh.cell i).domain := continuous_const.continuousOn.integrableOn_compact (mesh.cell i).domain_compact
  have assembled := mesh.field_comp_integral (fun i _ => (density i : ℝ)) (fun x => x^2) localIntegrable
  have outside (y : Coordinates (d+1)) (notIn : y ∉ mesh.domain) :
      (mesh.field (fun i _ => (density i : ℝ)) y)^2=0 := by
    rw [mesh.field_zero_of_notMem _ notIn];norm_num
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside] at assembled
  simpa only [loadField,integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Cell.volume] using assembled

#print axioms SciCert.FEM.MeshVariationalBridge.IntegralOutput.density_norm_sq
end
end SciCert.FEM.MeshVariationalBridge.IntegralOutput


namespace SciCert.FEM.CartesianBridge.IntegralOutput
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

theorem source_inner {d : Nat} {f g : SimplexIntegration.Coordinates (d+1) → ℝ}
    (fm : MemLp f 2 volume) (gm : MemLp g 2 volume) :
    ⟪source fm,source gm⟫_ℝ=∫ x,f x*g x := by
  rw [L2.inner_def]
  trans ∫ p,f (chart d p)*g (chart d p) ∂DirichletGraph.measure d
  · apply integral_congr_ae
    filter_upwards [source_agrees fm,source_agrees gm] with p first second
    simp only [first,second,scalarField,RCLike.inner_apply,conj_trivial,mul_comm]
  · exact chart_integral d (fun x => f x*g x)

#print axioms SciCert.FEM.CartesianBridge.IntegralOutput.source_inner
end
end SciCert.FEM.CartesianBridge.IntegralOutput

namespace SciCert.FEM.SimplexIntegration.IntegralOutput
open MeasureTheory Set
open scoped BigOperators
noncomputable section

theorem field_product_integral {n count : Nat} (mesh : SeparatedMesh n count)
    (first second : Fin count → Coordinates n → ℝ)
    (integrable : ∀ i,IntegrableOn (fun y => first i y*second i y) (mesh.cell i).domain) :
    (∫ y,mesh.field first y*mesh.field second y)=∑ i,∫ y in (mesh.cell i).domain,first i y*second i y := by
  have agrees (i : Fin count) :
      (fun y => mesh.field first y*mesh.field second y) =ᵐ[volume.restrict (mesh.cell i).domain]
        (fun y => first i y*second i y) := (mesh.field_ae_cell first i).mul (mesh.field_ae_cell second i)
  have assembled := mesh.integral_sum (fun y => mesh.field first y*mesh.field second y)
    (fun i => (integrable i).congr (agrees i).symm)
  have outside (y : Coordinates n) (notIn : y ∉ mesh.domain) : mesh.field first y*mesh.field second y=0 := by
    rw [mesh.field_zero_of_notMem _ notIn,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside] at assembled
  exact assembled.trans (Finset.sum_congr rfl (fun i _ => integral_congr_ae (agrees i)))

theorem p1_integral {n : Nat} (cell : Cell n) (nodal : Fin (n+1) → ℚ) :
    (∫ y in cell.domain,cell.p1 (fun k => (nodal k : ℝ)) y)=
      cell.jacobian*(polynomialMoment (p1Coefficients nodal) (affinePowers n) (fun _ => 0) : ℝ) := by
  unfold Cell.p1
  simp_rw [p1Reference_polynomial]
  exact cell.polynomial_integral _ _ _

#print axioms SciCert.FEM.SimplexIntegration.IntegralOutput.field_product_integral
#print axioms SciCert.FEM.SimplexIntegration.IntegralOutput.p1_integral
end
end SciCert.FEM.SimplexIntegration.IntegralOutput

namespace SciCert.FEM.MeshVariationalBridge.IntegralOutput
open MeasureTheory Set SimplexIntegration
open scoped BigOperators InnerProductSpace
noncomputable section
variable {d count : Nat}

theorem p1_pairing (mesh : SeparatedMesh (d+1) count) (density : Fin count → ℚ)
    (nodal : Fin count → Fin (d+2) → ℚ) :
    ⟪loadValues mesh density,
      CartesianBridge.source (mesh.field_memLp (fun i => (mesh.cell i).p1 (fun k => (nodal i k : ℝ)))
        (fun i => ((mesh.cell i).p1_smooth _).continuous) 2)⟫_ℝ=
      ∑ i,(density i : ℝ)*(mesh.cell i).jacobian*
        (polynomialMoment (p1Coefficients (nodal i)) (affinePowers (d+1)) (fun _ => 0) : ℝ) := by
  rw [loadValues,CartesianBridge.IntegralOutput.source_inner]
  have integrable (i : Fin count) :
      IntegrableOn (fun y => (density i : ℝ)*(mesh.cell i).p1 (fun k => (nodal i k : ℝ)) y)
        (mesh.cell i).domain :=
    (continuous_const.mul ((mesh.cell i).p1_smooth _).continuous).continuousOn.integrableOn_compact
      (mesh.cell i).domain_compact
  change (∫ y,mesh.field (fun i _ => (density i : ℝ)) y*
    mesh.field (fun i => (mesh.cell i).p1 (fun k => (nodal i k : ℝ))) y)=_
  rw [SimplexIntegration.IntegralOutput.field_product_integral _ _ _ integrable]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,SimplexIntegration.IntegralOutput.p1_integral]
  ring

#print axioms SciCert.FEM.MeshVariationalBridge.IntegralOutput.p1_pairing
end
end SciCert.FEM.MeshVariationalBridge.IntegralOutput
