import SciCert.FEM.DirichletProblem

/-! Fixed-operator coercive families. Model identity contains only the form and
load coefficients. Stability, candidate coefficients and radii cannot select a
new target. This is a mathematical foundation, not a public source decoder. -/
namespace SciCert.FEM.Variational.LoadFamily
open scoped BigOperators
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [NormedAddCommGroup H] [NormedSpace ℝ H] {n : Nat}

structure Model (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : Nat) where
  form : V →L[ℝ] V →L[ℝ] ℝ
  loads : Fin (n+1) → V →L[ℝ] ℝ

def Model.basis (m : Model V n) (i : Fin (n+1)) : Problem V := ⟨m.form,m.loads i⟩
def Model.problem (m : Model V n) (weights : Fin (n+1) → ℝ) : Problem V :=
  ⟨m.form,∑ i,weights i • m.loads i⟩

def Model.stable (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) : Stable (m.problem weights) where
  alpha := base.alpha
  positive := base.positive
  coercive := base.coercive

def Model.basisStable (m : Model V n) (base : Stable (m.basis 0))
    (i : Fin (n+1)) : Stable (m.basis i) where
  alpha := base.alpha
  positive := base.positive
  coercive := base.coercive

def Model.value (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) : V := (m.problem weights).value (m.stable base weights).defined

def Model.coefficient (m : Model V n) (base : Stable (m.basis 0))
    (i : Fin (n+1)) : V := (m.basis i).value (m.basisStable base i).defined

theorem Model.target_independent (m : Model V n) (first second : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) : m.value first weights=m.value second weights :=
  (m.problem weights).value_independent _ _

theorem Model.coefficient_equation (m : Model V n) (base : Stable (m.basis 0))
    (i : Fin (n+1)) (v : V) : m.form (m.coefficient base i) v=m.loads i v :=
  (m.basis i).value_spec (m.basisStable base i).defined v

theorem Model.value_eq_sum (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) :
    m.value base weights=∑ i,weights i • m.coefficient base i := by
  apply ((m.problem weights).value_unique (m.stable base weights).defined _ ?_).symm
  intro v
  change m.form (∑ i,weights i • m.coefficient base i) v=(∑ i,weights i • m.loads i) v
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    Model.coefficient_equation]

theorem Model.error (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) (candidate : Fin (n+1) → V) (gradient : V →L[ℝ] H)
    (radius : Fin (n+1) → ℝ)
    (bounds : ∀ i,‖gradient (m.coefficient base i-candidate i)‖≤radius i) :
    ‖gradient (m.value base weights-∑ i,weights i • candidate i)‖≤∑ i,|weights i| * radius i := by
  rw [m.value_eq_sum base weights,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (bounds i) (abs_nonneg _)

theorem Model.uniform_error (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) (candidate : Fin (n+1) → V) (gradient : V →L[ℝ] H)
    (radius envelope : Fin (n+1) → ℝ) (nonnegative : ∀ i,0≤radius i)
    (bounds : ∀ i,‖gradient (m.coefficient base i-candidate i)‖≤radius i)
    (weightBounds : ∀ i,|weights i|≤envelope i) :
    ‖gradient (m.value base weights-∑ i,weights i • candidate i)‖≤∑ i,envelope i*radius i := by
  apply (m.error base weights candidate gradient radius bounds).trans
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (weightBounds i) (nonnegative i))

theorem Model.output_eq_sum (m : Model V n) (base : Stable (m.basis 0))
    (weights : Fin (n+1) → ℝ) (output : V →L[ℝ] ℝ) :
    output (m.value base weights)=∑ i,weights i*output (m.coefficient base i) := by
  rw [m.value_eq_sum base weights]
  simp only [map_sum,map_smul,smul_eq_mul]

#print axioms SciCert.FEM.Variational.LoadFamily.Model.target_independent
#print axioms SciCert.FEM.Variational.LoadFamily.Model.coefficient_equation
#print axioms SciCert.FEM.Variational.LoadFamily.Model.value_eq_sum
#print axioms SciCert.FEM.Variational.LoadFamily.Model.error
#print axioms SciCert.FEM.Variational.LoadFamily.Model.uniform_error
#print axioms SciCert.FEM.Variational.LoadFamily.Model.output_eq_sum
end
end SciCert.FEM.Variational.LoadFamily


namespace SciCert.FEM.DirichletGraph.LoadFamily
open scoped BigOperators InnerProductSpace
noncomputable section
variable {d n : Nat}

def model (domain : Set (Point d)) (diffusion : ℝ) (sources : Fin (n+1) → Values d) :
    Variational.LoadFamily.Model (Space d domain) n where
  form := diffusion • energyForm domain
  loads i := (innerSL ℝ (sources i)).comp (values domain)

theorem basis_eq (domain : Set (Point d)) (diffusion : ℝ) (sources : Fin (n+1) → Values d)
    (i : Fin (n+1)) : (model domain diffusion sources).basis i=problem domain diffusion (sources i) := rfl

theorem problem_eq (domain : Set (Point d)) (diffusion : ℝ) (sources : Fin (n+1) → Values d)
    (weights : Fin (n+1) → ℝ) :
    (model domain diffusion sources).problem weights=problem domain diffusion (∑ i,weights i • sources i) := by
  unfold Variational.LoadFamily.Model.problem model problem
  congr 1
  ext v
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  change (∑ i,weights i*⟪sources i,values domain v⟫_ℝ)=⟪∑ i,weights i • sources i,values domain v⟫_ℝ
  simp only [sum_inner,real_inner_smul_left]

theorem actual_value_eq_sum (domain : Set (Point d)) (diffusion : ℝ) (sources : Fin (n+1) → Values d)
    (positive : 0<diffusion) {a b : ℝ} (ordered : a≤b)
    (contained : ∀ x∈domain,a<x.1 ∧ x.1<b) (weights : Fin (n+1) → ℝ) :
    (problem domain diffusion (∑ i,weights i • sources i)).value
      (stable domain diffusion (∑ i,weights i • sources i) positive ordered contained).defined=
      ∑ i,weights i • (problem domain diffusion (sources i)).value
        (stable domain diffusion (sources i) positive ordered contained).defined := by
  let m := model domain diffusion sources
  let base : Variational.Stable (m.basis 0) := stable domain diffusion (sources 0) positive ordered contained
  have linear := m.value_eq_sum base weights
  simpa only [Variational.LoadFamily.Model.value,Variational.LoadFamily.Model.coefficient,
    m,problem_eq,basis_eq] using linear

#print axioms SciCert.FEM.DirichletGraph.LoadFamily.basis_eq
#print axioms SciCert.FEM.DirichletGraph.LoadFamily.problem_eq
#print axioms SciCert.FEM.DirichletGraph.LoadFamily.actual_value_eq_sum
end
end SciCert.FEM.DirichletGraph.LoadFamily
