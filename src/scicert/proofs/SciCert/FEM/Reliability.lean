import SciCert.FEM.WeakSolution

namespace SciCert.FEM

/-- A posteriori reliability is an explicit proposition about the actual weak
solution and discrete approximation, not a convergence trend. -/
structure ReliabilityCertificate {V : Type*} [Sub V] {problem : WeakProblem V}
    (solution : WeakSolution problem) where
  approximation : V
  errorNorm : V → ℝ
  estimator : ℝ
  algebraic : ℝ
  quadrature : ℝ
  geometry : ℝ
  reconstruction : ℝ
  estimator_nonnegative : 0 ≤ estimator
  algebraic_nonnegative : 0 ≤ algebraic
  quadrature_nonnegative : 0 ≤ quadrature
  geometry_nonnegative : 0 ≤ geometry
  reconstruction_nonnegative : 0 ≤ reconstruction
  reliable : errorNorm (solution.value - approximation) ≤
    estimator + algebraic + quadrature + geometry + reconstruction

theorem total_error_bound {V : Type*} [Sub V] {problem : WeakProblem V}
    {solution : WeakSolution problem} (certificate : ReliabilityCertificate solution) :
    certificate.errorNorm (solution.value - certificate.approximation) ≤
      certificate.estimator + certificate.algebraic + certificate.quadrature +
        certificate.geometry + certificate.reconstruction :=
  certificate.reliable

structure QoIBound {V : Type*} [Sub V] {problem : WeakProblem V}
    {solution : WeakSolution problem} (reliability : ReliabilityCertificate solution) where
  functional : V → ℝ
  dualConstant : ℝ
  dual_nonnegative : 0 ≤ dualConstant
  lipschitz : ∀ value, |functional (solution.value - value)| ≤
    dualConstant * reliability.errorNorm (solution.value - value)

theorem qoi_error_bound {V : Type*} [Sub V] {problem : WeakProblem V}
    {solution : WeakSolution problem} {reliability : ReliabilityCertificate solution}
    (qoi : QoIBound reliability) :
    |qoi.functional (solution.value - reliability.approximation)| ≤
      qoi.dualConstant * (reliability.estimator + reliability.algebraic +
        reliability.quadrature + reliability.geometry + reliability.reconstruction) :=
  (qoi.lipschitz reliability.approximation).trans
    (mul_le_mul_of_nonneg_left reliability.reliable qoi.dual_nonnegative)

#print axioms total_error_bound
#print axioms qoi_error_bound

end SciCert.FEM
