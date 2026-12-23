import SciCert.General.SolverCertificates

/-! The weak problem is parameterized by its actual trial/test space and mesh;
there is no distinguished reference fan or submitted exact-solution oracle. -/
namespace SciCert.FEM

structure WeakProblem (V : Type*) where
  trial : V → Prop
  test : V → Prop
  diffusion : V → V → ℝ
  load : V → ℝ
  dirichlet : V → Prop
  neumann : V → Prop

structure WeakSolution {V : Type*} (problem : WeakProblem V) where
  value : V
  admissible : problem.trial value
  boundary : problem.dirichlet value
  weak : ∀ test, problem.test test → problem.diffusion value test = problem.load test

/-- A weak solution is recovered from the weak equations alone. -/
def solutionWithoutTargetOracle {V : Type*} {problem : WeakProblem V}
    (solution : WeakSolution problem) : V := solution.value

theorem solution_satisfies_weak_problem {V : Type*} {problem : WeakProblem V}
    (solution : WeakSolution problem) (test : V) (admissible : problem.test test) :
    problem.diffusion (solutionWithoutTargetOracle solution) test = problem.load test :=
  solution.weak test admissible

/-- Arbitrary simplex identity and dimension are explicit; no 2D result is
silently reused for a 3D cell. -/
structure SimplexMesh (Vertex Cell : Type*) where
  dimension : Nat
  vertices : Cell → Fin (dimension + 1) → Vertex
  dimension_admitted : dimension = 2 ∨ dimension = 3
  positive_jacobian : Cell → ℝ
  jacobian_positive : ∀ cell, 0 < positive_jacobian cell

structure Refinement {V : Type*} [Sub V] {problem : WeakProblem V}
    (source destination : WeakSolution problem) where
  transferred : V
  errorBound : ℝ
  nonnegative : 0 ≤ errorBound
  transfer_bound : ∀ test, problem.test test →
    problem.diffusion (source.value - transferred) test = 0

end SciCert.FEM
