import SciCert.Language.Semantics

/-! # Closed translation-validation controls

These controls recompute the independent fuel-bounded interpreter and the exact
typed-IR denotation for one closed conditional, supplied iteration terms, and a
finite two-call qualified history.  They validate only those terms, per-step
sources, expected source/depth order, budgets, counts, and exact results.  They
do not implement or prove the Python source drivers.  No general compiler or
cross-module evaluator theorem, cryptographic source hashing, stochastic
semantics, empirical validity, full W38/W39/W40/W48 claim, or production
qualification is established.
-/

namespace SciCert.Language.Translation

open SciCert.Language.Semantics
open SciCert.Language.TypedIR

/-- Recompute execution and denotation, requiring success and exact agreement. -/
def validateClosed (identity : ExecutionIdentity) (limits : ExecutionLimits)
    (input : SourcedExpr) (expectedSource : String) (expected : Value) : Bool :=
  let result := execute identity limits input
  decide (0 < limits.maxSteps) &&
  decide (0 < limits.maxDepth) &&
  decide (result.steps ≤ limits.maxSteps) &&
  (identity.sourceSha256 == expectedSource) &&
  (input.span.source == expectedSource) &&
  (result.status == .success) &&
  executionOptionValueEq result.value (some expected) &&
  executionOptionValueEq result.value (TypedIR.denote input.expression)

/-- Validate the initial term and exactly count supplied positive attempts. -/
def validateIteration (identity : ExecutionIdentity) (limits : ExecutionLimits)
    (count : Nat) (inputs : List SourcedExpr) (expectedSource : String)
    (expectedValues : List Value) : Bool :=
  decide (inputs.length = count + 1) &&
  decide (expectedValues.length = count + 1) &&
  (inputs.zip expectedValues).all (fun item =>
    validateClosed identity limits item.1 expectedSource item.2)

/-- A terminal interpreter outcome must retain a matching final trace event. -/
def terminalTraceMatches (result : ExecutionResult) : Bool :=
  match result.trace.getLast? with
  | some event => (event.outcome == result.status) && (event.code == result.code)
  | none => false

/-- Recompute a failed/resource outcome without treating it as a successful value. -/
def validateTerminal (identity : ExecutionIdentity) (limits : ExecutionLimits)
    (input : SourcedExpr) (expectedSource : String) (expectedStatus : Status)
    (expectedCode : Code) : Bool :=
  let result := execute identity limits input
  ((expectedStatus == .failure) || (expectedStatus == .resource)) &&
  (identity.sourceSha256 == expectedSource) &&
  (input.span.source == expectedSource) &&
  (result.status == expectedStatus) &&
  (result.code == some expectedCode) &&
  result.value.isNone &&
  terminalTraceMatches result

def translationSource : String :=
  "sha256:4444444444444444444444444444444444444444444444444444444444444444"
def reboundSource : String :=
  "sha256:5555555555555555555555555555555555555555555555555555555555555555"
def translationIr : String :=
  "sha256:6666666666666666666666666666666666666666666666666666666666666666"
def translationEnvironment : String :=
  "sha256:7777777777777777777777777777777777777777777777777777777777777777"

def translationIdentity : ExecutionIdentity :=
  ⟨translationSource, translationIr, translationEnvironment⟩
def translationSpan : SourceSpan := ⟨translationSource, 0, 1⟩
def reboundSpan : SourceSpan := ⟨reboundSource, 0, 1⟩

def selectedConditional : Expr :=
  .conditional (.comparison .lt (.rational 1) (.rational 2)) (.rational 7) (.rational 99)
def selectedInput : SourcedExpr := ⟨translationSpan, selectedConditional⟩
def reboundInput : SourcedExpr := ⟨reboundSpan, selectedConditional⟩
def sufficientLimits : ExecutionLimits := { maxSteps := 5, maxDepth := 10 }
def exhaustedLimits : ExecutionLimits := { maxSteps := 0, maxDepth := 10 }

def closedValidation : Bool :=
  validateClosed translationIdentity sufficientLimits selectedInput translationSource (.rational 7)
def closedExecution : ExecutionResult :=
  execute translationIdentity sufficientLimits selectedInput

/-- The closed conditional selects 7 and both semantic paths agree. -/
theorem closed_translation_validates : closedValidation = true := by
  decide +kernel

/-- This is a closed correspondence check, not a general equivalence theorem. -/
theorem closed_execution_denotation_correspondence :
    executionOptionValueEq closedExecution.value (TypedIR.denote selectedConditional) = true := by
  decide +kernel

/-- A caller cannot substitute the unselected branch as the expected result. -/
theorem wrong_expected_result_rejected :
    validateClosed translationIdentity sufficientLimits selectedInput translationSource (.rational 99) = false := by
  decide +kernel

/-- Rebinding the same term to another original source invalidates the evidence. -/
theorem source_rebinding_rejected :
    validateClosed translationIdentity sufficientLimits reboundInput translationSource (.rational 7) = false := by
  decide +kernel

/-- An exhausted execution budget cannot manufacture successful validation. -/
theorem exhausted_budget_rejected :
    validateClosed translationIdentity exhaustedLimits selectedInput translationSource (.rational 7) = false := by
  decide +kernel

def iterationInitial : Expr := .rational 0
def iterationFirst : Expr := .binary .add iterationInitial (.rational 1)
def iterationSecond : Expr := .binary .add iterationFirst (.rational 1)
def iterationInitialInput : SourcedExpr := ⟨translationSpan, iterationInitial⟩
def iterationFirstInput : SourcedExpr := ⟨translationSpan, iterationFirst⟩
def iterationSecondInput : SourcedExpr := ⟨translationSpan, iterationSecond⟩
def reboundIterationInitial : SourcedExpr := ⟨reboundSpan, iterationInitial⟩
def iterationInputs : List SourcedExpr :=
  [iterationInitialInput, iterationFirstInput, iterationSecondInput]
def iterationValues : List Value := [.rational 0, .rational 1, .rational 2]
def iterationExecutions : List ExecutionResult :=
  iterationInputs.map (execute translationIdentity sufficientLimits)

def closedIterationValidation : Bool :=
  validateIteration translationIdentity sufficientLimits 2 iterationInputs translationSource iterationValues

/-- Two supplied attempts plus their initial term all agree with denotation. -/
theorem closed_iteration_validates : closedIterationValidation = true := by
  decide +kernel

/-- Every supplied initial/iteration execution agrees with its own denotation. -/
theorem closed_iteration_denotation_correspondence :
    (iterationInputs.zip iterationExecutions).all (fun item =>
      executionOptionValueEq item.2.value (TypedIR.denote item.1.expression)) = true := by
  decide +kernel

/-- The exact number of retained attempts is part of validation. -/
theorem iteration_wrong_count_rejected :
    validateIteration translationIdentity sufficientLimits 1 iterationInputs translationSource iterationValues = false := by
  decide +kernel

/-- Omitting the final supplied attempt cannot satisfy the original count. -/
theorem iteration_omitted_attempt_rejected :
    validateIteration translationIdentity sufficientLimits 2
      (iterationInputs.take 2) translationSource (iterationValues.take 2) = false := by
  decide +kernel

/-- A forged intermediate or final expected value invalidates the attempt list. -/
theorem iteration_wrong_step_result_rejected :
    validateIteration translationIdentity sufficientLimits 2 iterationInputs translationSource
      [.rational 0, .rational 1, .rational 99] = false := by
  decide +kernel

/-- Every attempt, including the initial term, remains source-bound. -/
theorem iteration_source_rebinding_rejected :
    validateIteration translationIdentity sufficientLimits 2
      [reboundIterationInitial, iterationFirstInput, iterationSecondInput]
      translationSource iterationValues = false := by
  decide +kernel

/-- Per-attempt budget exhaustion cannot produce successful iteration evidence. -/
theorem iteration_exhausted_budget_rejected :
    validateIteration translationIdentity exhaustedLimits 2 iterationInputs translationSource iterationValues = false := by
  decide +kernel

def failingConditional : Expr :=
  .conditional (.rational 1) (.rational 2) (.rational 3)
def failingInput : SourcedExpr := ⟨translationSpan, failingConditional⟩
def reboundFailingInput : SourcedExpr := ⟨reboundSpan, failingConditional⟩

/-- A closed interpreter failure retains its matching terminal trace. -/
theorem closed_failure_outcome_validates :
    validateTerminal translationIdentity sufficientLimits failingInput
      translationSource .failure .conditionType = true := by
  decide +kernel

/-- A closed exhausted-budget outcome retains its matching terminal trace. -/
theorem closed_resource_outcome_validates :
    validateTerminal translationIdentity exhaustedLimits iterationInitialInput
      translationSource .resource .stepLimit = true := by
  decide +kernel

/-- A caller cannot relabel failure as resource or substitute another code. -/
theorem terminal_status_or_code_forgery_rejected :
    validateTerminal translationIdentity sufficientLimits failingInput
      translationSource .resource .conditionType = false ∧
    validateTerminal translationIdentity sufficientLimits failingInput
      translationSource .failure .stepLimit = false := by
  decide +kernel

/-- Terminal outcome validation remains bound to the original source. -/
theorem terminal_source_rebinding_rejected :
    validateTerminal translationIdentity sufficientLimits reboundFailingInput
      translationSource .failure .conditionType = false := by
  decide +kernel

/-! A finite two-call qualified control binds each exact term to its own module
source.  The expected source/depth order and values are data for this control,
not a general cross-module evaluator or compiler theorem. -/
structure QualifiedStep where
  identity : ExecutionIdentity
  input : SourcedExpr
  depth : Nat

/-- Sum the independently recomputed interpreter costs of every retained call. -/
def qualifiedExecutionSteps (limits : ExecutionLimits) (steps : List QualifiedStep) : Nat :=
  (steps.map (fun step => (execute step.identity limits step.input).steps)).sum

/-- Validate exact per-call values, source/depth order, and both aggregate budgets. -/
def validateQualified (limits : ExecutionLimits) (maxCalls maxTotalSteps : Nat)
    (steps : List QualifiedStep) (expectedSources : List String)
    (expectedDepths : List Nat) (expectedValues : List Value) : Bool :=
  decide (0 < steps.length) &&
  decide (steps.length ≤ maxCalls) &&
  decide (qualifiedExecutionSteps limits steps ≤ maxTotalSteps) &&
  (steps.map (fun step => step.identity.sourceSha256) == expectedSources) &&
  (steps.map (fun step => step.depth) == expectedDepths) &&
  decide (expectedValues.length = steps.length) &&
  (steps.zip expectedValues).all (fun item =>
    validateClosed item.1.identity limits item.1.input item.1.identity.sourceSha256 item.2)

def qualifiedDependencySource : String :=
  "sha256:8888888888888888888888888888888888888888888888888888888888888888"
def qualifiedRootSource : String :=
  "sha256:9999999999999999999999999999999999999999999999999999999999999999"
def qualifiedOtherSource : String :=
  "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def qualifiedIr : String :=
  "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
def qualifiedEnvironment : String :=
  "sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"

def qualifiedDependencyIdentity : ExecutionIdentity :=
  ⟨qualifiedDependencySource, qualifiedIr, qualifiedEnvironment⟩
def qualifiedRootIdentity : ExecutionIdentity :=
  ⟨qualifiedRootSource, qualifiedIr, qualifiedEnvironment⟩
def qualifiedOtherIdentity : ExecutionIdentity :=
  ⟨qualifiedOtherSource, qualifiedIr, qualifiedEnvironment⟩
def qualifiedDependencyInput : SourcedExpr :=
  ⟨⟨qualifiedDependencySource, 0, 1⟩, .rational 5⟩
def qualifiedRootInput : SourcedExpr :=
  ⟨⟨qualifiedRootSource, 0, 1⟩, .rational 1005⟩
def qualifiedOtherInput : SourcedExpr :=
  ⟨⟨qualifiedOtherSource, 0, 1⟩, .rational 1005⟩

def qualifiedDependencyStep : QualifiedStep := ⟨qualifiedDependencyIdentity, qualifiedDependencyInput, 2⟩
def qualifiedRootStep : QualifiedStep := ⟨qualifiedRootIdentity, qualifiedRootInput, 1⟩
def launderedQualifiedRootStep : QualifiedStep := ⟨qualifiedOtherIdentity, qualifiedOtherInput, 1⟩
def qualifiedSteps : List QualifiedStep := [qualifiedDependencyStep, qualifiedRootStep]
def qualifiedSources : List String := [qualifiedDependencySource, qualifiedRootSource]
def qualifiedDepths : List Nat := [2, 1]
def qualifiedValues : List Value := [.rational 5, .rational 1005]

def qualifiedNestedValidation : Bool :=
  validateQualified sufficientLimits 2 2 qualifiedSteps qualifiedSources qualifiedDepths qualifiedValues

/-- The same local function names remain separated by per-step module sources. -/
theorem qualified_nested_validates : qualifiedNestedValidation = true := by
  decide +kernel

/-- Dropping a retained dependency call invalidates the finite call history. -/
theorem qualified_truncated_steps_rejected :
    validateQualified sufficientLimits 2 2 (qualifiedSteps.take 1)
      qualifiedSources qualifiedDepths qualifiedValues = false := by
  decide +kernel

/-- Root-before-dependency order cannot satisfy the dependency-first evidence. -/
theorem qualified_reordered_steps_rejected :
    validateQualified sufficientLimits 2 2 qualifiedSteps.reverse
      qualifiedSources qualifiedDepths qualifiedValues = false := by
  decide +kernel

/-- An exact value cannot be relabeled with an unrelated module source. -/
theorem qualified_source_laundering_rejected :
    validateQualified sufficientLimits 2 2 [qualifiedDependencyStep, launderedQualifiedRootStep]
      qualifiedSources qualifiedDepths qualifiedValues = false := by
  decide +kernel

/-- A forged root value fails the independent denotation comparison. -/
theorem qualified_wrong_value_rejected :
    validateQualified sufficientLimits 2 2 qualifiedSteps qualifiedSources qualifiedDepths
      [.rational 5, .rational 99] = false := by
  decide +kernel

/-- Aggregate call and interpreter-step budgets are both mandatory. -/
theorem qualified_exhausted_budget_rejected :
    validateQualified sufficientLimits 1 2 qualifiedSteps qualifiedSources qualifiedDepths
      qualifiedValues = false ∧
    validateQualified sufficientLimits 2 1 qualifiedSteps qualifiedSources qualifiedDepths
      qualifiedValues = false := by
  decide +kernel

def nativeContract : Bool :=
  closedValidation &&
  executionOptionValueEq closedExecution.value (TypedIR.denote selectedConditional) &&
  !(validateClosed translationIdentity sufficientLimits selectedInput translationSource (.rational 99)) &&
  !(validateClosed translationIdentity sufficientLimits reboundInput translationSource (.rational 7)) &&
  !(validateClosed translationIdentity exhaustedLimits selectedInput translationSource (.rational 7)) &&
  closedIterationValidation &&
  (iterationInputs.zip iterationExecutions).all (fun item =>
    executionOptionValueEq item.2.value (TypedIR.denote item.1.expression)) &&
  !(validateIteration translationIdentity sufficientLimits 1 iterationInputs translationSource iterationValues) &&
  !(validateIteration translationIdentity sufficientLimits 2
    (iterationInputs.take 2) translationSource (iterationValues.take 2)) &&
  !(validateIteration translationIdentity sufficientLimits 2 iterationInputs translationSource
    [.rational 0, .rational 1, .rational 99]) &&
  !(validateIteration translationIdentity sufficientLimits 2
    [reboundIterationInitial, iterationFirstInput, iterationSecondInput]
    translationSource iterationValues) &&
  !(validateIteration translationIdentity exhaustedLimits 2 iterationInputs translationSource iterationValues) &&
  validateTerminal translationIdentity sufficientLimits failingInput
    translationSource .failure .conditionType &&
  validateTerminal translationIdentity exhaustedLimits iterationInitialInput
    translationSource .resource .stepLimit &&
  !(validateTerminal translationIdentity sufficientLimits failingInput
    translationSource .resource .conditionType) &&
  !(validateTerminal translationIdentity sufficientLimits failingInput
    translationSource .failure .stepLimit) &&
  !(validateTerminal translationIdentity sufficientLimits reboundFailingInput
    translationSource .failure .conditionType) &&
  qualifiedNestedValidation &&
  !(validateQualified sufficientLimits 2 2 (qualifiedSteps.take 1)
    qualifiedSources qualifiedDepths qualifiedValues) &&
  !(validateQualified sufficientLimits 2 2 qualifiedSteps.reverse
    qualifiedSources qualifiedDepths qualifiedValues) &&
  !(validateQualified sufficientLimits 2 2 [qualifiedDependencyStep, launderedQualifiedRootStep]
    qualifiedSources qualifiedDepths qualifiedValues) &&
  !(validateQualified sufficientLimits 2 2 qualifiedSteps qualifiedSources qualifiedDepths
    [.rational 5, .rational 99]) &&
  !(validateQualified sufficientLimits 1 2 qualifiedSteps qualifiedSources qualifiedDepths
    qualifiedValues) &&
  !(validateQualified sufficientLimits 2 1 qualifiedSteps qualifiedSources qualifiedDepths
    qualifiedValues)

#print axioms closed_translation_validates
#print axioms closed_execution_denotation_correspondence
#print axioms wrong_expected_result_rejected
#print axioms source_rebinding_rejected
#print axioms exhausted_budget_rejected
#print axioms closed_iteration_validates
#print axioms closed_iteration_denotation_correspondence
#print axioms iteration_wrong_count_rejected
#print axioms iteration_omitted_attempt_rejected
#print axioms iteration_wrong_step_result_rejected
#print axioms iteration_source_rebinding_rejected
#print axioms iteration_exhausted_budget_rejected
#print axioms closed_failure_outcome_validates
#print axioms closed_resource_outcome_validates
#print axioms terminal_status_or_code_forgery_rejected
#print axioms terminal_source_rebinding_rejected
#print axioms qualified_nested_validates
#print axioms qualified_truncated_steps_rejected
#print axioms qualified_reordered_steps_rejected
#print axioms qualified_source_laundering_rejected
#print axioms qualified_wrong_value_rejected
#print axioms qualified_exhausted_budget_rejected

end SciCert.Language.Translation
