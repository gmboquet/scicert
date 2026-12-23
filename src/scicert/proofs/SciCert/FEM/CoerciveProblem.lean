import SciCert.Foundation.LaxMilgram
import Mathlib.Tactic

/-! A witness-independent variational target with existence derived from
boundedness, completeness and coercivity. No exact solution is input data. -/
namespace SciCert.FEM.Variational
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Problem (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  form : V →L[ℝ] V →L[ℝ] ℝ
  load : V →L[ℝ] ℝ

def Problem.IsSolution (p : Problem V) (u : V) : Prop := ∀ v, p.form u v = p.load v
def Problem.Defined (p : Problem V) : Prop := ∃! u, p.IsSolution u

def Problem.value (p : Problem V) (defined : p.Defined) : V := Classical.choose defined

theorem Problem.value_spec (p : Problem V) (defined : p.Defined) : p.IsSolution (p.value defined) :=
  (Classical.choose_spec defined).1

theorem Problem.value_unique (p : Problem V) (defined : p.Defined) (u : V)
    (equation : p.IsSolution u) : u = p.value defined := (Classical.choose_spec defined).2 u equation

theorem Problem.value_independent (p : Problem V) (first second : p.Defined) :
    p.value first = p.value second := rfl

/-- Stability is certificate data, not part of the target problem descriptor. -/
structure Stable (p : Problem V) where
  alpha : ℝ
  positive : 0 < alpha
  coercive : ∀ v, alpha*‖v‖^2 ≤ p.form v v

theorem Stable.isCoercive {p : Problem V} (stable : Stable p) : IsCoercive p.form :=
  ⟨stable.alpha,stable.positive,by intro v; simpa [pow_two,mul_assoc] using stable.coercive v⟩

/-- Actual Lax-Milgram existence and uniqueness, without a submitted solution. -/
theorem Stable.defined [CompleteSpace V] {p : Problem V} (stable : Stable p) : p.Defined := by
  let equivalence := SciCert.Foundation.Coercivity.continuousLinearEquivOfBilin stable.isCoercive
  let loadVector := (InnerProductSpace.toDual ℝ V).symm p.load
  let solution := equivalence.symm loadVector
  have equation : p.IsSolution solution := by
    intro v
    rw [← SciCert.Foundation.Coercivity.continuousLinearEquivOfBilin_apply stable.isCoercive]
    change ⟪equivalence (equivalence.symm loadVector),v⟫_ℝ = p.load v
    rw [equivalence.apply_symm_apply]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨solution,equation,?_⟩
  intro other otherEquation
  apply equivalence.injective
  rw [equivalence.apply_symm_apply]
  apply ext_inner_right ℝ
  intro v
  rw [SciCert.Foundation.Coercivity.continuousLinearEquivOfBilin_apply stable.isCoercive,otherEquation]
  exact (InnerProductSpace.toDual_symm_apply).symm

def Problem.residual (p : Problem V) (candidate : V) : V →L[ℝ] ℝ := p.load-p.form candidate

theorem Problem.residual_identity (p : Problem V) (defined : p.Defined) (candidate v : V) :
    p.form (p.value defined-candidate) v = p.residual candidate v := by
  simp only [map_sub,ContinuousLinearMap.sub_apply,Problem.residual,p.value_spec defined v]

/-- Full dual residual in the same norm and problem, including nonsymmetric forms. -/
theorem Stable.residual_error {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (candidate : V) : ‖p.value defined-candidate‖ ≤ ‖p.residual candidate‖/stable.alpha := by
  let e := p.value defined-candidate
  have bounded : stable.alpha*‖e‖^2 ≤ ‖p.residual candidate‖*‖e‖ := calc
    stable.alpha*‖e‖^2 ≤ p.form e e := stable.coercive e
    _ = p.residual candidate e := p.residual_identity defined candidate e
    _ ≤ |p.residual candidate e| := le_abs_self _
    _ ≤ ‖p.residual candidate‖*‖e‖ := (p.residual candidate).le_opNorm e
  by_cases zero : ‖e‖=0
  · change ‖e‖ ≤ _
    rw [zero]; exact div_nonneg (norm_nonneg _) stable.positive.le
  · have positive := lt_of_le_of_ne (norm_nonneg e) (Ne.symm zero)
    apply (le_div_iff₀ stable.positive).mpr
    change ‖e‖*stable.alpha ≤ _
    nlinarith

theorem Stable.residual_error_of_bound {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (candidate : V) (radius : ℝ) (bound : ‖p.residual candidate‖ ≤ radius) :
    ‖p.value defined-candidate‖ ≤ radius/stable.alpha :=
  (stable.residual_error defined candidate).trans (div_le_div_of_nonneg_right bound stable.positive.le)

theorem Stable.exact_residual {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (candidate : V) (zero : p.residual candidate = 0) : candidate = p.value defined := by
  have bound := stable.residual_error defined candidate
  rw [zero,norm_zero,zero_div] at bound
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))).symm

/-- Changing a stability witness cannot change the solution. -/
theorem Stable.target_independent [CompleteSpace V] {p : Problem V} (first second : Stable p) :
    p.value first.defined = p.value second.defined := p.value_independent _ _

theorem Problem.residual_at_other_solution (p other : Problem V) (defined : other.Defined) :
    p.residual (other.value defined) =
      (p.load-other.load)+(other.form-p.form) (other.value defined) := by
  ext v
  have equation := other.value_spec defined v
  simp only [Problem.residual,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
  linarith

theorem Stable.problem_perturbation {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (other : Problem V) (otherDefined : other.Defined) :
    ‖p.value defined-other.value otherDefined‖ ≤
      (‖p.load-other.load‖+‖other.form-p.form‖*‖other.value otherDefined‖)/stable.alpha := by
  apply stable.residual_error_of_bound
  rw [p.residual_at_other_solution other otherDefined]
  exact (norm_add_le _ _).trans (add_le_add_left ((other.form-p.form).le_opNorm _) _)

theorem Stable.load_perturbation {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (other : Problem V) (otherDefined : other.Defined) (sameForm : p.form=other.form) :
    ‖p.value defined-other.value otherDefined‖ ≤ ‖p.load-other.load‖/stable.alpha := by
  have residual : p.residual (other.value otherDefined)=p.load-other.load := by
    ext v
    change p.load v-p.form (other.value otherDefined) v = p.load v-other.load v
    rw [sameForm,other.value_spec otherDefined v]
  simpa only [residual] using stable.residual_error defined (other.value otherDefined)

theorem Stable.output_error {p : Problem V} (stable : Stable p) (defined : p.Defined)
    (candidate : V) (output : V →L[ℝ] ℝ) (reported evaluation : ℝ)
    (evaluationBound : |output candidate-reported| ≤ evaluation) :
    |output (p.value defined)-reported| ≤
      ‖output‖*(‖p.residual candidate‖/stable.alpha)+evaluation := by
  have first : |output (p.value defined)-output candidate| ≤
      ‖output‖*(‖p.residual candidate‖/stable.alpha) := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact (output.le_opNorm _).trans (mul_le_mul_of_nonneg_left (stable.residual_error defined candidate) (norm_nonneg _))
  have sum := abs_add_le (output (p.value defined)-output candidate) (output candidate-reported)
  have same : output (p.value defined)-reported =
      (output (p.value defined)-output candidate)+(output candidate-reported) := by ring
  rw [same]
  exact sum.trans (add_le_add first evaluationBound)

#print axioms Problem.value_spec
#print axioms Problem.value_unique
#print axioms Problem.value_independent
#print axioms Stable.isCoercive
#print axioms Stable.defined
#print axioms Problem.residual_identity
#print axioms Stable.residual_error
#print axioms Stable.residual_error_of_bound
#print axioms Stable.exact_residual
#print axioms Stable.target_independent
#print axioms Problem.residual_at_other_solution
#print axioms Stable.problem_perturbation
#print axioms Stable.load_perturbation
#print axioms Stable.output_error
end
end SciCert.FEM.Variational
