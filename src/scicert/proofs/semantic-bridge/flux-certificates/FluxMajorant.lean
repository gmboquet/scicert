import VariationalCertificates
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SciCert.Scientific.Flux
open SciCert.Scientific.General
open scoped InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/- H contains scaled gradients and scaled fluxes in ONE declared inner product.
   For diffusion a this is sqrt(a)*grad and q/sqrt(a), not raw q and grad.
   The constitutive identity is a proof obligation on actual functions. -/
structure Constitutive (problem : VariationalProblem V) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  gradient : V →ₗ[ℝ] H
  identity : ∀ u v,problem.form u v=⟪gradient u,gradient v⟫_ℝ

structure Equilibrated {problem : VariationalProblem V} (constitutive : Constitutive problem H) where
  flux : H
  equation : ∀ v,⟪flux,constitutive.gradient v⟫_ℝ = problem.load v

/- Existence belongs to WellPosed, not to the submitted equilibrated flux.
   The solution is a mathematical object; no executable exact-solution witness
   is needed by the hypercircle theorem or this certificate interface. -/
theorem Equilibrated.orthogonal {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    (flux : Equilibrated constitutive) (wellPosed : WellPosed problem) (candidate : V) :
    ⟪flux.flux-constitutive.gradient wellPosed.solution,
      constitutive.gradient (wellPosed.solution-candidate)⟫_ℝ = 0 := by
  rw [inner_sub_left,flux.equation,← constitutive.identity,wellPosed.equation,sub_self]

theorem Equilibrated.hypercircle {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    (flux : Equilibrated constitutive) (wellPosed : WellPosed problem) (candidate : V) :
    ‖flux.flux-constitutive.gradient candidate‖^2=
      ‖constitutive.gradient (wellPosed.solution-candidate)‖^2+
      ‖flux.flux-constitutive.gradient wellPosed.solution‖^2 := by
  have split : flux.flux-constitutive.gradient candidate=
      (flux.flux-constitutive.gradient wellPosed.solution)+constitutive.gradient (wellPosed.solution-candidate) := by
    rw [map_sub];abel
  rw [split,norm_add_sq_real,flux.orthogonal wellPosed candidate]
  ring

theorem Equilibrated.reliable {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    (flux : Equilibrated constitutive) (wellPosed : WellPosed problem) (candidate : V) :
    ‖constitutive.gradient (wellPosed.solution-candidate)‖ ≤ ‖flux.flux-constitutive.gradient candidate‖ := by
  have h := flux.hypercircle wellPosed candidate
  nlinarith [norm_nonneg (constitutive.gradient (wellPosed.solution-candidate)),
    norm_nonneg (flux.flux-constitutive.gradient candidate),sq_nonneg (‖flux.flux-constitutive.gradient wellPosed.solution‖)]

structure Certificate {problem : VariationalProblem V} (constitutive : Constitutive problem H) (candidate : V) where
  wellPosed : WellPosed problem
  equilibrated : Equilibrated constitutive
  radius : ℝ
  nonnegative : 0 ≤ radius
  majorant : ‖equilibrated.flux-constitutive.gradient candidate‖ ≤ radius

theorem Certificate.energy_sound {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    {candidate : V} (certificate : Certificate constitutive candidate) :
    ‖constitutive.gradient (certificate.wellPosed.solution-candidate)‖ ≤ certificate.radius :=
  (certificate.equilibrated.reliable certificate.wellPosed candidate).trans certificate.majorant

noncomputable def Certificate.error {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    {candidate : V} (certificate : Certificate constitutive candidate) : ℝ :=
  certificate.radius/Real.sqrt certificate.wellPosed.coercivity

theorem Certificate.error_nonnegative {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    {candidate : V} (certificate : Certificate constitutive candidate) : 0 ≤ certificate.error :=
  div_nonneg certificate.nonnegative (Real.sqrt_nonneg _)

theorem Certificate.sound {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    {candidate : V} (certificate : Certificate constitutive candidate) :
    ‖certificate.wellPosed.solution-candidate‖ ≤ certificate.error := by
  let e := certificate.wellPosed.solution-candidate
  have coercive := certificate.wellPosed.coercive e
  rw [constitutive.identity,real_inner_self_eq_norm_sq] at coercive
  have energy := certificate.energy_sound
  have square : Real.sqrt certificate.wellPosed.coercivity ^2=certificate.wellPosed.coercivity :=
    Real.sq_sqrt certificate.wellPosed.positive.le
  have positive : 0 < Real.sqrt certificate.wellPosed.coercivity := Real.sqrt_pos.mpr certificate.wellPosed.positive
  have first : Real.sqrt certificate.wellPosed.coercivity*‖e‖ ≤ certificate.radius := by
    nlinarith [norm_nonneg e,norm_nonneg (constitutive.gradient e),certificate.nonnegative]
  exact (le_div_iff₀ positive).mpr (by simpa [e,mul_comm] using first)

theorem Certificate.output_sound {problem : VariationalProblem V} {constitutive : Constitutive problem H}
    {candidate : V} (certificate : Certificate constitutive candidate) (output : V →L[ℝ] ℝ) (reported evaluation : ℝ)
    (evaluationBound : |output candidate-reported| ≤ evaluation) :
    |output certificate.wellPosed.solution-reported| ≤ ‖output‖*certificate.error+evaluation :=
  SciCert.Scientific.Numerical.output_error output _ _ reported certificate.error evaluation certificate.sound evaluationBound

#print axioms Equilibrated.orthogonal
#print axioms Equilibrated.hypercircle
#print axioms Equilibrated.reliable
#print axioms Certificate.energy_sound
#print axioms Certificate.error_nonnegative
#print axioms Certificate.sound
#print axioms Certificate.output_sound
end SciCert.Scientific.Flux
