import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-! Exact rational arithmetic for the bounded synthetic Bernoulli producer.
This is a computation on retained Boolean samples, not a probability-space or
empirical-distribution model. -/
namespace SciCert.Statistics.SyntheticBernoulli

/-- One factor of the retained ordered likelihood product. -/
def factor (p : ℚ) (sample : Bool) : ℚ := if sample then p else 1 - p

/-- The producer's actual left-to-right accumulation order. -/
def ordered (p : ℚ) (samples : List Bool) : ℚ :=
  samples.foldl (fun likelihood sample => likelihood * factor p sample) 1

def successes (samples : List Bool) : Nat := samples.count true
def failures (samples : List Bool) : Nat := samples.count false

/-- The independent reference uses the two sufficient-statistic powers. -/
def sufficient (p : ℚ) (samples : List Bool) : ℚ :=
  p ^ successes samples * (1 - p) ^ failures samples

private theorem foldl_mul (p : ℚ) (samples : List Bool) (initial : ℚ) :
    samples.foldl (fun likelihood sample => likelihood * factor p sample) initial =
      initial * sufficient p samples := by
  induction samples generalizing initial with
  | nil => simp [sufficient, successes, failures]
  | cons sample rest induction =>
    change List.foldl (fun likelihood sample => likelihood * factor p sample)
      (initial * factor p sample) rest = initial * sufficient p (sample :: rest)
    rw [induction]
    cases sample <;>
      simp [factor, sufficient, successes, failures, pow_succ] <;>
      ring

/-- Ordered multiplication and the sufficient-statistic formula agree exactly. -/
theorem sequential_eq_sufficient (p : ℚ) (samples : List Bool) :
    ordered p samples = sufficient p samples := by
  unfold ordered
  simpa using foldl_mul p samples 1

structure Claim where
  probability : ℚ
  samples : List Bool
  sequentialLikelihood : ℚ
  successCount : Nat
  failureCount : Nat
  sufficientLikelihood : ℚ
  deriving DecidableEq

/-- All retained numerical claims are recomputed from the decoded source/samples. -/
def Valid (claim : Claim) : Prop :=
  0 ≤ claim.probability ∧ claim.probability ≤ 1 ∧
  0 < claim.samples.length ∧ claim.samples.length ≤ 16 ∧
  claim.sequentialLikelihood = ordered claim.probability claim.samples ∧
  claim.successCount = successes claim.samples ∧
  claim.failureCount = failures claim.samples ∧
  claim.sufficientLikelihood = sufficient claim.probability claim.samples

instance (claim : Claim) : Decidable (Valid claim) := by
  unfold Valid
  infer_instance

theorem valid_correct (claim : Claim) (valid : Valid claim) :
    claim.sequentialLikelihood = claim.sufficientLikelihood := by
  rcases valid with ⟨_, _, _, _, sequential, _, _, sufficientValue⟩
  exact sequential.trans ((sequential_eq_sufficient claim.probability claim.samples).trans
    sufficientValue.symm)

#print axioms sequential_eq_sufficient
#print axioms valid_correct
end SciCert.Statistics.SyntheticBernoulli
