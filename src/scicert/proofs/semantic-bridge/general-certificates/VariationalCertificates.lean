import GeneralNumerical
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

namespace SciCert.Scientific.General
open scoped BigOperators

/- Semantic certificate layer, not a new admitted JSON profile. V is the ACTUAL
   declared normed space. A concrete profile must prove its domain, boundary,
   mesh, assembly and norm interpretation; matching dimensions cannot coerce V. -/
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure VariationalProblem (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  form : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  load : V →ₗ[ℝ] ℝ

structure WellPosed (problem : VariationalProblem V) where
  solution : V
  equation : ∀ v, problem.form solution v = problem.load v
  coercivity : ℝ
  positive : 0 < coercivity
  coercive : ∀ v, coercivity*‖v‖^2 ≤ problem.form v v

structure ConformingApproximation (problem : VariationalProblem V) where
  trial : Submodule ℝ V
  candidate : trial
  finite : FiniteDimensional ℝ trial

/- Fixed channels: algebraic, discretization, quadrature, operator, data,
   roundoff, boundary. Each channel bounds an ACTUAL residual functional.
   Numbers labelled 'mesh error' without the functional bound are insufficient. -/
abbrev ResidualChannel := Fin 7
structure ResidualBudget where
  amount : ResidualChannel → ℝ
  nonnegative : ∀ i, 0 ≤ amount i

noncomputable def ResidualBudget.total (budget : ResidualBudget) : ℝ := ∑ i,budget.amount i

theorem ResidualBudget.total_nonnegative (budget : ResidualBudget) : 0 ≤ budget.total :=
  Finset.sum_nonneg (fun i _ => budget.nonnegative i)

structure ResidualDecomposition (problem : VariationalProblem V) (candidate : V) (budget : ResidualBudget) where
  piece : ResidualChannel → V →ₗ[ℝ] ℝ
  identity : ∀ v, problem.load v-problem.form candidate v = ∑ i,piece i v
  bound : ∀ i v, |piece i v| ≤ budget.amount i*‖v‖

theorem ResidualDecomposition.reliable {problem : VariationalProblem V} {candidate : V} {budget : ResidualBudget}
    (certificate : ResidualDecomposition problem candidate budget) (v : V) :
    |problem.load v-problem.form candidate v| ≤ budget.total*‖v‖ := by
  rw [certificate.identity]
  calc
    |∑ i,certificate.piece i v| ≤ ∑ i,|certificate.piece i v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,budget.amount i*‖v‖ := Finset.sum_le_sum (fun i _ => certificate.bound i v)
    _ = budget.total*‖v‖ := by exact (Finset.sum_mul _ _ _).symm

structure FEMCertificate (problem : VariationalProblem V) (approximation : ConformingApproximation problem) where
  wellPosed : WellPosed problem
  budget : ResidualBudget
  residual : ResidualDecomposition problem (approximation.candidate : V) budget

noncomputable def FEMCertificate.error {problem : VariationalProblem V} {approximation : ConformingApproximation problem}
    (certificate : FEMCertificate problem approximation) : ℝ := certificate.budget.total/certificate.wellPosed.coercivity

theorem FEMCertificate.error_nonnegative {problem : VariationalProblem V} {approximation : ConformingApproximation problem}
    (certificate : FEMCertificate problem approximation) : 0 ≤ certificate.error :=
  div_nonneg certificate.budget.total_nonnegative certificate.wellPosed.positive.le

theorem FEMCertificate.sound {problem : VariationalProblem V} {approximation : ConformingApproximation problem}
    (certificate : FEMCertificate problem approximation) :
    ‖certificate.wellPosed.solution-(approximation.candidate : V)‖ ≤ certificate.error :=
  Numerical.coercive_residual_error problem.form problem.load _ _ certificate.wellPosed.positive
    certificate.budget.total_nonnegative _ _ certificate.wellPosed.coercive certificate.wellPosed.equation certificate.residual.reliable

theorem FEMCertificate.output_sound {problem : VariationalProblem V} {approximation : ConformingApproximation problem}
    (certificate : FEMCertificate problem approximation) (output : V →L[ℝ] ℝ) (reported evaluation : ℝ)
    (evaluationBound : |output (approximation.candidate : V)-reported| ≤ evaluation) :
    |output certificate.wellPosed.solution-reported| ≤ ‖output‖*certificate.error+evaluation :=
  Numerical.output_error output _ _ reported certificate.error evaluation certificate.sound evaluationBound

/- Uniqueness is derived; it is not a second arbitrary solution chosen by a
   backend. Existence was explicitly supplied by WellPosed.equation. -/
theorem WellPosed.unique {problem : VariationalProblem V} (certificate : WellPosed problem)
    (other : V) (equation : ∀ v,problem.form other v = problem.load v) : other=certificate.solution := by
  have h := Numerical.coercive_residual_error problem.form problem.load certificate.coercivity 0
    certificate.positive (by rfl) other certificate.solution certificate.coercive equation
    (by intro v; rw [certificate.equation]; simp)
  have zero : ‖other-certificate.solution‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp zero)

/- General Cea estimate. The profile must prove Galerkin orthogonality on the
   ACTUAL trial subspace and continuity in the SAME norm as coercivity. -/
theorem cea {problem : VariationalProblem V} (wellPosed : WellPosed problem)
    (approximation : ConformingApproximation problem) (continuity : ℝ) (continuityNonnegative : 0 ≤ continuity)
    (continuous : ∀ u v, |problem.form u v| ≤ continuity*‖u‖*‖v‖)
    (galerkin : ∀ v : approximation.trial, problem.form (approximation.candidate : V) v = problem.load v)
    (comparison : approximation.trial) :
    ‖wellPosed.solution-(approximation.candidate : V)‖ ≤
      (continuity/wellPosed.coercivity)*‖wellPosed.solution-(comparison : V)‖ := by
  let e := wellPosed.solution-(approximation.candidate : V)
  have orthogonal : problem.form e ((comparison : V)-(approximation.candidate : V)) = 0 := by
    change problem.form (wellPosed.solution-(approximation.candidate : V)) _ = 0
    have g := galerkin (comparison-approximation.candidate)
    change problem.form (approximation.candidate : V) ((comparison : V)-(approximation.candidate : V)) =
      problem.load ((comparison : V)-(approximation.candidate : V)) at g
    rw [map_sub problem.form wellPosed.solution (approximation.candidate : V),LinearMap.sub_apply,wellPosed.equation,g,sub_self]
  have identity : problem.form e e = problem.form e (wellPosed.solution-(comparison : V)) := by
    have split : e = (wellPosed.solution-(comparison : V))+((comparison : V)-(approximation.candidate : V)) := by dsimp [e]; abel
    conv_lhs => arg 2; rw [split]
    rw [map_add,orthogonal,add_zero]
  have bound : wellPosed.coercivity*‖e‖^2 ≤ continuity*‖e‖*‖wellPosed.solution-(comparison : V)‖ :=
    (wellPosed.coercive e).trans (by rw [identity]; exact (le_abs_self _).trans (continuous _ _))
  by_cases zero : ‖e‖=0
  · change ‖e‖ ≤ _
    rw [zero]
    exact mul_nonneg (div_nonneg continuityNonnegative wellPosed.positive.le) (norm_nonneg _)
  · have pos := lt_of_le_of_ne (norm_nonneg e) (Ne.symm zero)
    have first : wellPosed.coercivity*‖e‖ ≤ continuity*‖wellPosed.solution-(comparison : V)‖ := by nlinarith [bound]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ wellPosed.positive).mpr (by simpa [e,mul_comm] using first)

/- A boundary lift and conforming reconstruction are explicit semantic data.
   The raw candidate may live in another space, but comparison needs a proved
   reconstruction distance in that SAME ambient norm. -/
structure AffineEmbedding (V W B : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup B] [Module ℝ B] where
  linear : V →L[ℝ] W
  offset : W
  trace : W →ₗ[ℝ] B
  boundary : B
  lift : trace offset=boundary
  homogeneous : ∀ v,trace (linear v)=0

theorem AffineEmbedding.boundary_satisfied {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [AddCommGroup B] [Module ℝ B] (embedding : AffineEmbedding V W B) (v : V) :
    embedding.trace (embedding.offset+embedding.linear v)=embedding.boundary := by
  rw [map_add,embedding.lift,embedding.homogeneous,add_zero]

theorem FEMCertificate.reconstructed_sound {problem : VariationalProblem V} {approximation : ConformingApproximation problem}
    (certificate : FEMCertificate problem approximation) {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [AddCommGroup B] [Module ℝ B] (embedding : AffineEmbedding V W B) (raw : W) (reconstruction : ℝ)
    (distance : ‖(embedding.offset+embedding.linear (approximation.candidate : V))-raw‖ ≤ reconstruction) :
    ‖(embedding.offset+embedding.linear certificate.wellPosed.solution)-raw‖ ≤
      ‖embedding.linear‖*certificate.error+reconstruction := by
  have numerical : ‖embedding.linear certificate.wellPosed.solution-embedding.linear (approximation.candidate : V)‖ ≤
      ‖embedding.linear‖*certificate.error := by
    rw [← map_sub]
    exact (embedding.linear.le_opNorm _).trans (mul_le_mul_of_nonneg_left certificate.sound (norm_nonneg _))
  calc
    ‖(embedding.offset+embedding.linear certificate.wellPosed.solution)-raw‖ =
      ‖(embedding.linear certificate.wellPosed.solution-embedding.linear (approximation.candidate : V))+
        ((embedding.offset+embedding.linear (approximation.candidate : V))-raw)‖ := by congr 1; abel
    _ ≤ ‖embedding.linear certificate.wellPosed.solution-embedding.linear (approximation.candidate : V)‖+
        ‖(embedding.offset+embedding.linear (approximation.candidate : V))-raw‖ := norm_add_le _ _
    _ ≤ ‖embedding.linear‖*certificate.error+reconstruction := add_le_add numerical distance

#print axioms AffineEmbedding.boundary_satisfied
#print axioms FEMCertificate.reconstructed_sound
#print axioms ResidualDecomposition.reliable
#print axioms FEMCertificate.sound
#print axioms FEMCertificate.output_sound
#print axioms WellPosed.unique
#print axioms cea
end SciCert.Scientific.General
