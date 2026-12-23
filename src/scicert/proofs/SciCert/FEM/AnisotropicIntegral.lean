import SciCert.FEM.LoadFamily
import SciCert.FEM.IntegralOutput

/-! Source-defined L² integral outputs for SPD energy certificates and their
fixed-operator affine-load families. The rational squared budgets are exactly
those checked by the host: no approximate eigenvalue, square root, exact
solution or dual PDE solve is used. -/
namespace SciCert.FEM.DirichletGraph.IntegralOutput
open MeasureTheory Set
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Poincaré and Cauchy--Schwarz convert an A-energy error into an actual
cell-density integral error. `energyDominates` is the coercivity relation
`alpha*|grad v|² <= |energy v|²`; for the host SPD recipe its rational
`coercivity` is the checked lower eigenvalue bound. -/
theorem tensor_output_radius {d : Nat} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {domain : Set (Point d)} {a b : ℝ} (ordered : a≤b)
    (contained : ∀ x∈domain,a<x.1 ∧ x.1<b) (density : Values d)
    (energy : Space d domain →L[ℝ] H)
    (densityNormSquared width energyRadius coercivity slope outputRadius : ℚ)
    (normSquared : ‖density‖^2=(densityNormSquared : ℝ))
    (widthEq : (width : ℝ)=b-a)
    (slopeNonnegative : 0≤slope) (energyRadiusNonnegative : 0≤energyRadius)
    (coercivityPositive : 0<coercivity) (outputRadiusNonnegative : 0≤outputRadius)
    (slopeBudget : densityNormSquared*width^2≤slope^2)
    (energyDominates : ∀ v,(coercivity : ℝ)*‖gradients domain v‖^2≤‖energy v‖^2)
    (v w : Space d domain) (energyError : ‖energy (v-w)‖≤(energyRadius : ℝ))
    (outputBudget : slope^2*energyRadius^2≤coercivity*outputRadius^2) :
    |output domain density v-output domain density w|≤(outputRadius : ℝ) := by
  have slopeRealNonnegative : (0 : ℝ)≤(slope : ℝ) := by exact_mod_cast slopeNonnegative
  have energyRealNonnegative : (0 : ℝ)≤(energyRadius : ℝ) := by exact_mod_cast energyRadiusNonnegative
  have coercivityRealPositive : (0 : ℝ)<(coercivity : ℝ) := by exact_mod_cast coercivityPositive
  have outputRealNonnegative : (0 : ℝ)≤(outputRadius : ℝ) := by exact_mod_cast outputRadiusNonnegative
  have widthRealNonnegative : (0 : ℝ)≤(width : ℝ) := by
    rw [widthEq]
    exact sub_nonneg.mpr ordered
  have slopeSquared : (‖density‖*(width : ℝ))^2≤(slope : ℝ)^2 := by
    rw [mul_pow,normSquared]
    exact_mod_cast slopeBudget
  have slopeBound : ‖density‖*(width : ℝ)≤(slope : ℝ) :=
    (sq_le_sq₀ (mul_nonneg (norm_nonneg _) widthRealNonnegative) slopeRealNonnegative).mp slopeSquared
  have energySquared : ‖energy (v-w)‖^2≤(energyRadius : ℝ)^2 :=
    (sq_le_sq₀ (norm_nonneg _) energyRealNonnegative).mpr energyError
  have gradientSquared : (coercivity : ℝ)*‖gradients domain (v-w)‖^2≤(energyRadius : ℝ)^2 :=
    (energyDominates (v-w)).trans energySquared
  have scaled : (coercivity : ℝ)*((slope : ℝ)*‖gradients domain (v-w)‖)^2≤
      (coercivity : ℝ)*(outputRadius : ℝ)^2 := calc
    (coercivity : ℝ)*((slope : ℝ)*‖gradients domain (v-w)‖)^2=
        (slope : ℝ)^2*((coercivity : ℝ)*‖gradients domain (v-w)‖^2) := by ring
    _ ≤ (slope : ℝ)^2*(energyRadius : ℝ)^2 :=
      mul_le_mul_of_nonneg_left gradientSquared (sq_nonneg _)
    _ ≤ (coercivity : ℝ)*(outputRadius : ℝ)^2 := by exact_mod_cast outputBudget
  have outputSquared : ((slope : ℝ)*‖gradients domain (v-w)‖)^2≤(outputRadius : ℝ)^2 :=
    (mul_le_mul_iff_right₀ coercivityRealPositive).mp scaled
  have finalBound : (slope : ℝ)*‖gradients domain (v-w)‖≤(outputRadius : ℝ) :=
    (sq_le_sq₀ (mul_nonneg slopeRealNonnegative (norm_nonneg _)) outputRealNonnegative).mp outputSquared
  rw [← map_sub]
  change |⟪density,values domain (v-w)⟫_ℝ|≤(outputRadius : ℝ)
  calc
    _ ≤ ‖density‖*‖values domain (v-w)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖density‖*((b-a)*‖gradients domain (v-w)‖) :=
      mul_le_mul_of_nonneg_left (poincare ordered contained (v-w)) (norm_nonneg _)
    _ = (‖density‖*(width : ℝ))*‖gradients domain (v-w)‖ := by rw [widthEq];ring
    _ ≤ (slope : ℝ)*‖gradients domain (v-w)‖ :=
      mul_le_mul_of_nonneg_right slopeBound (norm_nonneg _)
    _ ≤ (outputRadius : ℝ) := finalBound

/-- The finite arithmetic in the two-dimensional consumer fixture, including
its full real-box energy budget, is kernel-checkable rational arithmetic. -/
theorem spd_family_fixture_budget :
    (1:ℚ)*(5/3)+(1:ℚ)*(10/3)=5 ∧
    (1/2:ℚ)*(1-0+2)^2≤3^2 ∧
    3^2*5^2≤(1/2:ℚ)*22^2 := by norm_num

#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.tensor_output_radius
#print axioms SciCert.FEM.DirichletGraph.IntegralOutput.spd_family_fixture_budget
end
end SciCert.FEM.DirichletGraph.IntegralOutput


namespace SciCert.FEM.Variational.LoadFamily
open MeasureTheory Set DirichletGraph
open scoped BigOperators InnerProductSpace
noncomputable section

/-- Every real parameter in the declared box has the same source-defined
integral error bound. Coefficient energy conclusions are premises supplied by
the actual SPD/RT0 certificates; the affine predictor is exact linearity, not
an asserted scalar or a finite parameter sample. -/
theorem Model.uniform_tensor_output_error {d n : Nat} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {domain : Set (Point d)}
    (m : Model (Space d domain) n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) (candidate : Fin (n+1) → Space d domain)
    (energy : Space d domain →L[ℝ] H) (radius envelope : Fin (n+1) → ℚ)
    (radiusNonnegative : ∀ i,0≤radius i)
    (bounds : ∀ i,‖energy (m.coefficient base i-candidate i)‖≤(radius i : ℝ))
    (weightBounds : ∀ i,|weights i|≤(envelope i : ℝ))
    (familyRadius : ℚ) (familyBudget : ∑ i,envelope i*radius i≤familyRadius)
    {a b : ℝ} (ordered : a≤b) (contained : ∀ x∈domain,a<x.1 ∧ x.1<b)
    (density : Values d) (densityNormSquared width coercivity slope outputRadius : ℚ)
    (normSquared : ‖density‖^2=(densityNormSquared : ℝ)) (widthEq : (width : ℝ)=b-a)
    (slopeNonnegative : 0≤slope) (familyRadiusNonnegative : 0≤familyRadius)
    (coercivityPositive : 0<coercivity) (outputRadiusNonnegative : 0≤outputRadius)
    (slopeBudget : densityNormSquared*width^2≤slope^2)
    (energyDominates : ∀ v,(coercivity : ℝ)*‖gradients domain v‖^2≤‖energy v‖^2)
    (outputBudget : slope^2*familyRadius^2≤coercivity*outputRadius^2) :
    |DirichletGraph.IntegralOutput.output domain density (m.value base weights)-
      ∑ i,weights i*DirichletGraph.IntegralOutput.output domain density (candidate i)|≤
        (outputRadius : ℝ) := by
  have realRadiusNonnegative : ∀ i,(0 : ℝ)≤(radius i : ℝ) := by
    intro i
    exact_mod_cast radiusNonnegative i
  have uniform := m.uniform_error base weights candidate energy
    (fun i => (radius i : ℝ)) (fun i => (envelope i : ℝ)) realRadiusNonnegative bounds weightBounds
  have familyCast : (∑ i,(envelope i : ℝ)*(radius i : ℝ))≤(familyRadius : ℝ) := by
    exact_mod_cast familyBudget
  have energyError := uniform.trans familyCast
  have outputError := DirichletGraph.IntegralOutput.tensor_output_radius ordered contained density energy
    densityNormSquared width familyRadius coercivity slope outputRadius normSquared widthEq
    slopeNonnegative familyRadiusNonnegative coercivityPositive outputRadiusNonnegative slopeBudget
    energyDominates (m.value base weights) (∑ i,weights i • candidate i) energyError outputBudget
  simpa only [map_sum,map_smul,smul_eq_mul] using outputError

#print axioms SciCert.FEM.Variational.LoadFamily.Model.uniform_tensor_output_error
end
end SciCert.FEM.Variational.LoadFamily
