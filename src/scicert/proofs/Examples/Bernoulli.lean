import SciCert.PhysicalDecision

open MeasureTheory

namespace Examples.Bernoulli

def zero : SciCert.Bernoulli.Parameter := ⟨0,by constructor <;> norm_num⟩
def one : SciCert.Bernoulli.Parameter := ⟨1,by constructor <;> norm_num⟩

example : SciCert.Bernoulli.marginal zero {true} = 0 := by
  simpa [zero] using SciCert.Bernoulli.marginal_true zero

example : SciCert.Bernoulli.marginal one {true} = 1 := by
  simpa [one] using SciCert.Bernoulli.marginal_true one

example : ∫ ω, SciCert.Bernoulli.sample 7 (3/2) 0 ω ∂SciCert.Bernoulli.law 7 zero = 0 := by
  simpa [zero] using SciCert.Bernoulli.sample_expectation 7 zero (3/2) 0

example : ∫ ω, SciCert.Bernoulli.sample 7 (3/2) 6 ω ∂SciCert.Bernoulli.law 7 one = 3/2 := by
  simpa [one] using SciCert.Bernoulli.sample_expectation 7 one (3/2) 6

/-- Failure of every solve is still a total conforming trace. -/
def allFallback (n : ℕ) (q numerical : ℝ) : SciCert.Procedure.Trace n q numerical where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun _ _ ↦ true
  valid := by intro i ω impossible; cases impossible

/-- Input-correlated failures are permitted, rather than an unreported solver-
    independence assumption. Here every true input fails and uses full support. -/
def correlatedFailures (n : ℕ) (q : ℝ) : SciCert.Procedure.Trace n q 0 where
  candidate := fun _ _ ↦ 0
  error := fun _ _ ↦ 0
  fallback := fun i ω ↦ ω i
  valid := by
    intro i ω falseInput
    simp [SciCert.Bernoulli.sample,SciCert.Bernoulli.output,falseInput]

example : ∀ i ω, SciCert.Procedure.lower (correlatedFailures 10 (1/2)) 0 i ω ≤
    SciCert.Bernoulli.sample 10 (1/2) i ω ∧
    SciCert.Bernoulli.sample 10 (1/2) i ω ≤
      SciCert.Procedure.upper (correlatedFailures 10 (1/2)) 1 i ω := by
  apply SciCert.Procedure.trace_enclosure <;> norm_num

end Examples.Bernoulli
