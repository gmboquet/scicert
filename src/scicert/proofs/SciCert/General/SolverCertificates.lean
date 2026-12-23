import SciCert.MatrixBounds

/-! Source-indexed solver certificates use the original operator.  A residualUpper
is useful only together with a stabilityLower witness; all other error channels
remain explicit in the certificate rather than disappearing into a convergence
flag. -/
namespace SciCert.General

open scoped BigOperators

inductive ErrorChannel where
  | data | algebraic | roundoff | quadrature | geometry | boundary | reconstruction
  deriving DecidableEq

inductive ChannelStatus where
  | bound (radius : ℝ) (nonnegative : 0 ≤ radius)
  | unresolved

structure SolverCertificate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  operator : ι → ι → ℝ
  rhs : ι → ℝ
  candidate : ι → ℝ
  stabilityLower : ℝ
  residualUpper : ℝ
  stabilityLower_positive : 0 < stabilityLower
  residualUpper_nonnegative : 0 ≤ residualUpper
  symmetric : ∀ i j, operator i j = operator j i
  dominant : ∀ i, stabilityLower + ∑ j, |SciCert.MatrixBounds.off operator i j| ≤ operator i i
  residualUpper_witness : SciCert.MatrixBounds.squareNorm
    (fun i ↦ rhs i - SciCert.MatrixBounds.applyMatrix operator candidate i) ≤ residualUpper ^ 2
  channels : ErrorChannel → ChannelStatus

/-- The coordinate bound is derived for every solution of the original system;
the producer's candidate and preconditioner play no semantic role. -/
theorem coordinate_enclosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) (solution : ι → ℝ)
    (exact : SciCert.MatrixBounds.applyMatrix certificate.operator solution = certificate.rhs)
    (coordinate : ι) :
    |solution coordinate - certificate.candidate coordinate| ≤
      certificate.residualUpper / certificate.stabilityLower :=
  SciCert.MatrixBounds.coordinate_error certificate.operator certificate.stabilityLower
    certificate.residualUpper certificate.stabilityLower_positive
    certificate.residualUpper_nonnegative certificate.symmetric certificate.dominant
    solution certificate.candidate certificate.rhs exact certificate.residualUpper_witness coordinate

/-- Existence and uniqueness are obtained from the same original-operator
stabilityLower witness, not from an accepted solver status. -/
theorem unique_original_solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) :
    ∃! solution, SciCert.MatrixBounds.applyMatrix certificate.operator solution = certificate.rhs :=
  SciCert.MatrixBounds.unique_solution certificate.operator certificate.stabilityLower
    certificate.stabilityLower_positive certificate.symmetric certificate.dominant certificate.rhs

def channelsResolved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) : Prop :=
  ∀ channel, ∃ radius proof, certificate.channels channel = .bound radius proof

theorem unresolved_channel_prevents_total_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) (channel : ErrorChannel)
    (open_channel : certificate.channels channel = .unresolved) :
    ¬ channelsResolved certificate := by
  intro resolved
  obtain ⟨radius, proof, bound⟩ := resolved channel
  rw [open_channel] at bound
  contradiction

#print axioms coordinate_enclosure
#print axioms unique_original_solution
#print axioms unresolved_channel_prevents_total_resolution

end SciCert.General
