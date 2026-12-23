import SciCert.FEM.DirichletGraph

/-! Constant positive scalar diffusion on the actual closed smooth Dirichlet
value/gradient space, with a source load taken from Lebesgue L². -/
namespace SciCert.FEM.DirichletGraph
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

/-- Bounded pullback of an inner product, elaborated before specializing to
large dependent L² graph-space types. -/
def innerForm {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ V H ℝ).flip g).comp
    ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp g)

theorem innerForm_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : V →L[ℝ] H) (u v : V) :
    innerForm g u v=⟪g u,g v⟫_ℝ := rfl

def energyForm {d : Nat} (domain : Set (Point d)) : Space d domain →L[ℝ] Space d domain →L[ℝ] ℝ :=
  innerForm (gradients domain)

def problem {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d) :
    Variational.Problem (Space d domain) where
  form := diffusion • energyForm domain
  load := (innerSL ℝ source).comp (values domain)

theorem form_apply {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (u v : Space d domain) :
    (problem domain diffusion source).form u v=diffusion*⟪gradients domain u,gradients domain v⟫_ℝ := rfl

theorem form_integral {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (u v : Space d domain) :
    (problem domain diffusion source).form u v = diffusion*
      (∫ x,⟪(gradients domain u : Gradients d) x,(gradients domain v : Gradients d) x⟫_ℝ ∂measure d) := by
  rw [form_apply,L2.inner_def]

theorem load_integral {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (v : Space d domain) :
    (problem domain diffusion source).load v=∫ x,source x*(values domain v : Values d) x ∂measure d := by
  change ⟪source,values domain v⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [RCLike.inner_apply,mul_comm]

/-- The slab enclosure derives a computable coercivity constant. It is not
part of the domain, material or load descriptor and cannot redefine the target. -/
def stable {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (positive : 0 < diffusion) {a b : ℝ} (hab : a ≤ b)
    (contained : ∀ x ∈ domain,a < x.1 ∧ x.1 < b) : Variational.Stable (problem domain diffusion source) where
  alpha := diffusion/(1+(b-a)^2)
  positive := div_pos positive (by positivity)
  coercive := by
    intro v
    rw [form_apply,real_inner_self_eq_norm_sq]
    have pc := poincare hab contained v
    have squared := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg _))).mpr pc
    have bounded : ‖v‖^2 ≤ (1+(b-a)^2)*‖gradients domain v‖^2 := by
      rw [graph_norm domain v]
      nlinarith [squared]
    have denominator : 0 < 1+(b-a)^2 := by positivity
    calc
      diffusion/(1+(b-a)^2)*‖v‖^2 = diffusion*‖v‖^2/(1+(b-a)^2) := by ring
      _ ≤ diffusion*((1+(b-a)^2)*‖gradients domain v‖^2)/(1+(b-a)^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bounded positive.le) denominator.le
      _ = diffusion*‖gradients domain v‖^2 := by field_simp [ne_of_gt denominator] <;> ring

theorem defined {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (positive : 0 < diffusion) {a b : ℝ} (hab : a ≤ b)
    (contained : ∀ x ∈ domain,a < x.1 ∧ x.1 < b) : (problem domain diffusion source).Defined :=
  (stable domain diffusion source positive hab contained).defined

def weightedGradient {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (positive : 0 < diffusion) : Variational.Gradient (problem domain diffusion source) (Gradients d) where
  map := Real.sqrt diffusion • gradients domain
  constitutive := by
    intro u v
    rw [form_apply]
    change diffusion*⟪gradients domain u,gradients domain v⟫_ℝ =
      ⟪Real.sqrt diffusion • gradients domain u,Real.sqrt diffusion • gradients domain v⟫_ℝ
    simp only [real_inner_smul_left,inner_smul_right]
    rw [← mul_assoc,Real.mul_self_sqrt positive.le]

theorem target_independent {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (first second : (problem domain diffusion source).Defined) :
    (problem domain diffusion source).value first=(problem domain diffusion source).value second :=
  (problem domain diffusion source).value_independent first second

theorem weak_equation {d : Nat} (domain : Set (Point d)) (diffusion : ℝ) (source : Values d)
    (existsUnique : (problem domain diffusion source).Defined) (v : Space d domain) :
    diffusion*(∫ x,⟪(gradients domain ((problem domain diffusion source).value existsUnique) : Gradients d) x,
      (gradients domain v : Gradients d) x⟫_ℝ ∂measure d) =
      ∫ x,source x*(values domain v : Values d) x ∂measure d := by
  have equation := (problem domain diffusion source).value_spec existsUnique v
  rw [form_integral,load_integral] at equation
  exact equation

/-- Output projection is bounded directly by the source-domain Poincaré bound. -/
theorem l2_error_from_gradient {d : Nat} {domain : Set (Point d)} {a b : ℝ} (hab : a ≤ b)
    (contained : ∀ x ∈ domain,a < x.1 ∧ x.1 < b) (u candidate : Space d domain) :
    ‖values domain u-values domain candidate‖ ≤ (b-a)*‖gradients domain (u-candidate)‖ := by
  rw [← map_sub]
  exact poincare hab contained (u-candidate)

#print axioms innerForm_apply
#print axioms form_apply
#print axioms form_integral
#print axioms load_integral
#print axioms stable
#print axioms defined
#print axioms weightedGradient
#print axioms target_independent
#print axioms weak_equation
#print axioms l2_error_from_gradient
end
end SciCert.FEM.DirichletGraph
