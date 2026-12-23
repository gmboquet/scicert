import SciCert.Language.V1.CompilerNative

namespace SciCert.Language.V1.ResourceRelation

open SciCert.Language.V1.CompilerNative (Outcome)

inductive ExternalEvent
  | completed
  | deadline
  | notStarted
  | cancelledBeforeStart
  deriving DecidableEq, Repr

/-- Host durations are nanoseconds. Logical fuel belongs to the separate Outcome. -/
structure Observation where
  event : ExternalEvent
  parentNs : Option Nat
  wallNs : Option Nat
  cpuNs : Option Nat
  lowerNs : Nat
  upperNs : Option Nat
  hasLogicalOutput : Bool
  deriving DecidableEq, Repr

def Observation.valid (row : Observation) (deadlineNs : Nat) : Bool :=
  match row.event, row.parentNs with
  | .completed, some elapsed =>
      decide (elapsed ≤ deadlineNs) && row.lowerNs == elapsed && row.upperNs == some elapsed &&
        row.wallNs.isSome && row.cpuNs.isSome && row.hasLogicalOutput
  | .deadline, some elapsed =>
      decide (deadlineNs ≤ elapsed) && row.lowerNs == deadlineNs && row.upperNs.isNone &&
        row.wallNs.isNone && row.cpuNs.isNone && !row.hasLogicalOutput
  | .notStarted, none | .cancelledBeforeStart, none =>
      row.lowerNs == 0 && row.upperNs.isNone &&
        row.wallNs.isNone && row.cpuNs.isNone && !row.hasLogicalOutput
  | _, _ => false

def observedOutcome (row : Observation) (logical : Outcome) : Observation × Option Outcome :=
  (row, match row.event with
    | .completed => some logical
    | .deadline | .notStarted | .cancelledBeforeStart => none)

/-- Compose the existing source/IR equality with one explicit external event schedule. -/
theorem preserve_schedule (rows : List Observation) (source lowered : Outcome)
    (meaning : source = lowered) :
    rows.map (fun row => observedOutcome row source) =
      rows.map (fun row => observedOutcome row lowered) := by
  cases meaning
  rfl

theorem interrupted_has_no_logical_outcome (row : Observation) (logical : Outcome)
    (h : row.event ≠ .completed) : (observedOutcome row logical).2 = none := by
  cases kind : row.event <;> simp_all [observedOutcome]

#print axioms preserve_schedule
#print axioms interrupted_has_no_logical_outcome

end SciCert.Language.V1.ResourceRelation
