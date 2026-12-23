import SciCert.Analysis

/-! General law-indexed procedure semantics.  These are not finite-history
enumerations: the soundness field quantifies over every admitted parameter and
execution, including stopping and selection premises. -/
namespace SciCert.Statistics

structure Procedure (Parameter Execution Report : Type*) where
  admitted : Parameter → Execution → Prop
  covered : Parameter → Execution → Report → Prop
  sound : ∀ parameter execution report, admitted parameter execution →
    covered parameter execution report

theorem coverage_of_admitted {Parameter Execution Report : Type*}
    (procedure : Procedure Parameter Execution Report)
    (parameter : Parameter) (execution : Execution) (report : Report)
    (admitted : procedure.admitted parameter execution) :
    procedure.covered parameter execution report :=
  procedure.sound parameter execution report admitted

/-- Observed endpoints are a separate type from a proof of fixed-target
membership; the former cannot be coerced into the latter. -/
structure RealizedReport where
  lower : ℝ
  upper : ℝ
  ordered : lower ≤ upper

structure FixedTargetEvidence (target : ℝ) (report : RealizedReport) where
  membership : report.lower ≤ target ∧ target ≤ report.upper

structure RiskBudget where
  statistical : ℝ
  numerical : ℝ
  failure : ℝ
  selection : ℝ
  total : ℝ
  nonnegative : 0 ≤ statistical ∧ 0 ≤ numerical ∧ 0 ≤ failure ∧ 0 ≤ selection
  total_eq : statistical + numerical + failure + selection = total
  total_le_one : total ≤ 1

structure SequentialPremise (Time Event : Type*) where
  filtration : Time → Event → Prop
  stoppingTime : Time
  stopping_valid : Prop
  martingale_valid : Prop

structure ConformalPremise (Index : Type*) where
  calibration : List Index
  test : List Index
  disjoint : ∀ index, index ∈ calibration → index ∉ test
  exchangeable : Prop

structure RareEventPremise (Ω : Type*) where
  targetSet : Set Ω
  proposalSupport : Set Ω
  support : targetSet ⊆ proposalSupport
  secondMomentBound : ℝ
  moment_positive : 0 < secondMomentBound

/-- Missing support prevents importing the rare-event premise to a larger event. -/
theorem rare_event_support_required {Ω : Type*} (premise : RareEventPremise Ω) :
    premise.targetSet ⊆ premise.proposalSupport := premise.support

#print axioms coverage_of_admitted
#print axioms rare_event_support_required

end SciCert.Statistics
