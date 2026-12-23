import SciCert.Language.Types

/-! # Bounded deterministic execution semantics

This is a separate fuel-bounded interpreter for the pure exact scalar,
difference-quantity, flat-array, and closed-interval fragment.  It does not use
`TypedIR.denote` as its execution implementation.  The supplied IR and
environment digests are identity labels, not recomputed cryptographic proofs.
No compiler, empirical, stochastic, or qualification claim is made.
-/

namespace SciCert.Language.Semantics

open SciCert.Language.TypedIR

structure ExecutionIdentity where
  sourceSha256 : String
  irSha256 : String
  environmentSha256 : String
  deriving DecidableEq

structure ExecutionLimits where
  maxSteps : Nat := 10000
  maxDepth : Nat := 128
  maxArrayElements : Nat := 65536
  deriving DecidableEq

def defaultLimits : ExecutionLimits := {}

inductive Status where
  | success | unsupported | failure | resource
  deriving DecidableEq

inductive Code where
  | unsupportedExpression
  | unsupportedPointQuantity
  | unsupportedEffectfulExecution
  | intervalOrder
  | intervalType
  | binaryType
  | comparisonType
  | conditionType
  | conditionalType
  | quantityType
  | arrayShape
  | arrayElementType
  | sourceMismatch
  | invalidSourceSpan
  | stepLimit
  | depthLimit
  | arrayLimit
  deriving DecidableEq

def Code.status : Code → Status
  | .unsupportedExpression | .unsupportedPointQuantity | .unsupportedEffectfulExecution => .unsupported
  | .stepLimit | .depthLimit | .arrayLimit => .resource
  | _ => .failure

structure TraceEvent where
  sequence : Nat
  depth : Nat
  expression : String
  span : SourceSpan
  outcome : Status
  code : Option Code
  value : Option Value

structure ExecutionResult where
  identity : ExecutionIdentity
  limits : ExecutionLimits
  status : Status
  code : Option Code
  value : Option Value
  steps : Nat
  trace : List TraceEvent

structure EvalState where
  remaining : Nat
  trace : List TraceEvent

/-- Errors and state travel together, so failures retain their complete trace. -/
abbrev EvalM (α : Type) := EvalState → (Except Code α) × EvalState

def evalPure (value : α) : EvalM α := fun state => (.ok value, state)

def evalBind (action : EvalM α) (next : α → EvalM β) : EvalM β := fun state =>
  match action state with
  | (.error code, following) => (.error code, following)
  | (.ok value, following) => next value following

instance : Monad EvalM where
  pure := evalPure
  bind := evalBind

def throwCode (code : Code) : EvalM α := fun state => (.error code, state)

def expressionKind : Expr → String
  | .rational _ => "scalar"
  | .boolean _ => "boolean"
  | .quantity _ _ => "quantity"
  | .record _ _ => "record"
  | .array _ _ => "array"
  | .missing _ _ => "missing"
  | .binary _ _ _ => "binary"
  | .comparison _ _ _ => "comparison"
  | .conditional _ _ _ => "conditional"
  | .interval _ _ => "interval"
  | .identifiedSet _ _ => "identified-set"
  | .probabilityLaw _ _ _ => "probability-law"
  | .sample _ => "sample"
  | .opaque _ _ _ => "opaque-execution"

def resultStatus : Except Code Value → Status
  | .ok _ => .success
  | .error code => code.status

def resultCode : Except Code Value → Option Code
  | .ok _ => none
  | .error code => some code

def resultValue : Except Code Value → Option Value
  | .ok value => some value
  | .error _ => none

/-- Add exactly one completion event, including propagated child failures. -/
def recordNode (span : SourceSpan) (depth : Nat) (expression : Expr)
    (action : EvalM Value) : EvalM Value := fun state =>
  let (result, following) := action state
  let event : TraceEvent := {
    sequence := following.trace.length
    depth := depth
    expression := expressionKind expression
    span := span
    outcome := resultStatus result
    code := resultCode result
    value := resultValue result
  }
  (result, { following with trace := following.trace ++ [event] })

def consumeStep : EvalM _root_.Unit := fun state =>
  if state.remaining = 0 then
    (.error .stepLimit, state)
  else
    (.ok (), { state with remaining := state.remaining - 1 })

def orderedExecutionNumeric : Value → Value → Bool
  | .rational lower, .rational upper => decide (lower ≤ upper)
  | .quantity (.difference left) lower, .quantity (.difference right) upper =>
      left == right && decide (lower ≤ upper)
  | _, _ => false

def compareExecutionNumeric (operator : CompareOp) (left right : Value) : Option Value :=
  match left, right with
  | .rational x, .rational y => some (.boolean (applyComparison operator x y))
  | .quantity (.difference leftType) x, .quantity (.difference rightType) y =>
      if leftType == rightType then some (.boolean (applyComparison operator x y)) else none
  | _, _ => none

mutual
  /-- Transparent equality for values produced by this bounded fragment. -/
  def executionValueEq : Value → Value → Bool
    | .rational left, .rational right => left == right
    | .boolean left, .boolean right => left == right
    | .quantity leftType left, .quantity rightType right => leftType == rightType && left == right
    | .array leftShape left, .array rightShape right =>
        leftShape == rightShape && executionValueListEq left right
    | .interval lowerLeft upperLeft, .interval lowerRight upperRight =>
        executionValueEq lowerLeft lowerRight && executionValueEq upperLeft upperRight
    | _, _ => false

  def executionValueListEq : List Value → List Value → Bool
    | [], [] => true
    | left :: leftRest, right :: rightRest =>
        executionValueEq left right && executionValueListEq leftRest rightRest
    | _, _ => false
end

def executionOptionValueEq : Option Value → Option Value → Bool
  | none, none => true
  | some left, some right => executionValueEq left right
  | _, _ => false

mutual
  /-- Structural recursion fuel bounds syntax descent; state bounds total nodes. -/
  def eval (identity : ExecutionIdentity) (limits : ExecutionLimits) (span : SourceSpan) :
      Nat → Nat → Expr → EvalM Value
    | 0, depth, expression =>
        recordNode span depth expression <|
          if depth ≥ limits.maxDepth then throwCode .depthLimit
          else throwCode .stepLimit
    | fuel + 1, depth, expression =>
        recordNode span depth expression <|
          if depth ≥ limits.maxDepth then throwCode .depthLimit
          else do
            consumeStep
            if span.source != identity.sourceSha256 then throwCode .sourceMismatch
            else if !span.Valid then throwCode .invalidSourceSpan
            else if effectsOf expression != .pure then throwCode .unsupportedEffectfulExecution
            else
              match expression with
              | .rational value => pure (.rational value)
              | .boolean value => pure (.boolean value)
              | .quantity type reading =>
                  match type with
                  | .quantity unit _ _ _ =>
                      match unit.type with
                      | .point _ _ => throwCode .unsupportedPointQuantity
                      | .difference _ =>
                          if decide unit.Valid then
                            pure (.quantity unit.type (unit.scale * reading + unit.offset))
                          else throwCode .quantityType
                  | _ => throwCode .quantityType
              | .binary operator left right => do
                  let x ← eval identity limits span fuel (depth + 1) left
                  let y ← eval identity limits span fuel (depth + 1) right
                  match x, y with
                  | .rational a, .rational b => pure (.rational (applyRational operator a b))
                  | .quantity (.difference _) _, .quantity (.difference _) _ =>
                      match x, y with
                      | .quantity leftType a, .quantity rightType b =>
                          match SciCert.Scientific.Measures.infer operator.toOperator leftType rightType with
                          | none => throwCode .binaryType
                          | some ⟨output, typed⟩ =>
                              match output with
                              | .point _ _ => throwCode .unsupportedPointQuantity
                              | .difference _ =>
                                  pure (.quantity output (typed.evaluateQ ⟨a⟩ ⟨b⟩).value)
                      | _, _ => throwCode .binaryType
                  | .quantity (.point _ _) _, _ | _, .quantity (.point _ _) _ =>
                      throwCode .unsupportedPointQuantity
                  | _, _ => throwCode .binaryType
              | .comparison operator left right => do
                  let x ← eval identity limits span fuel (depth + 1) left
                  let y ← eval identity limits span fuel (depth + 1) right
                  match TypedIR.typeOf left, TypedIR.typeOf right with
                  | some leftType, some rightType =>
                      match TypedIR.inferComparison leftType rightType with
                      | none => throwCode .comparisonType
                      | some _ =>
                          match compareExecutionNumeric operator x y with
                          | some value => pure value
                          | none => throwCode .comparisonType
                  | _, _ => throwCode .comparisonType
              | .conditional condition thenBranch elseBranch => do
                  let test ← eval identity limits span fuel (depth + 1) condition
                  match test with
                  | .boolean selected =>
                      match TypedIR.typeOf condition, TypedIR.typeOf thenBranch, TypedIR.typeOf elseBranch with
                      | some .boolean, some leftType, some rightType =>
                          match TypedIR.inferConditional leftType rightType with
                          | none => throwCode .conditionalType
                          | some _ =>
                              if selected then
                                eval identity limits span fuel (depth + 1) thenBranch
                              else
                                eval identity limits span fuel (depth + 1) elseBranch
                      | _, _, _ => throwCode .conditionalType
                  | _ => throwCode .conditionType
              | .array declared values =>
                  match declared with
                  | .array shape element =>
                      if !shapeValid shape || values.length != shape.foldl (· * ·) 1 then
                        throwCode .arrayShape
                      else if shape.foldl (· * ·) 1 > limits.maxArrayElements then
                        throwCode .arrayLimit
                      else
                        match element with
                        | .quantity ⟨.point _ _, _, _⟩ _ _ _ => throwCode .unsupportedPointQuantity
                        | _ => do
                            let elements ← values.mapM (fun child => do
                              if TypedIR.typeOf child != some element then throwCode .arrayElementType
                              else eval identity limits span fuel (depth + 1) child)
                            pure (.array shape elements)
                  | _ => throwCode .arrayShape
              | .interval lower upper => do
                  let x ← eval identity limits span fuel (depth + 1) lower
                  let y ← eval identity limits span fuel (depth + 1) upper
                  match TypedIR.typeOf lower, TypedIR.typeOf upper with
                  | some leftType, some rightType =>
                      match TypedIR.inferInterval leftType rightType with
                      | none => throwCode .intervalType
                      | some _ =>
                          if orderedExecutionNumeric x y then pure (.interval x y)
                          else throwCode .intervalOrder
                  | _, _ => throwCode .intervalType
              | .record _ _ | .missing _ _ | .identifiedSet _ _ | .probabilityLaw _ _ _ =>
                  throwCode .unsupportedExpression
              | .sample _ | .opaque _ _ _ => throwCode .unsupportedExpression

  termination_by structural fuel _ _ => fuel
end

def execute (identity : ExecutionIdentity) (limits : ExecutionLimits)
    (sourced : SourcedExpr) : ExecutionResult :=
  let initial : EvalState := { remaining := limits.maxSteps, trace := [] }
  let (outcome, final) := eval identity limits sourced.span limits.maxSteps 0 sourced.expression initial
  {
    identity := identity
    limits := limits
    status := resultStatus outcome
    code := resultCode outcome
    value := resultValue outcome
    steps := limits.maxSteps - final.remaining
    trace := final.trace
  }

/-! ## Closed controls -/

def sourceDigest : String := "sha256:1111111111111111111111111111111111111111111111111111111111111111"
def irDigest : String := "sha256:2222222222222222222222222222222222222222222222222222222222222222"
def environmentDigest : String := "sha256:3333333333333333333333333333333333333333333333333333333333333333"
def identity : ExecutionIdentity := ⟨sourceDigest, irDigest, environmentDigest⟩
def span : SourceSpan := ⟨sourceDigest, 0, 1⟩

def sourced (expression : Expr) : SourcedExpr := ⟨span, expression⟩
def run (expression : Expr) : ExecutionResult := execute identity defaultLimits (sourced expression)

def metreType : Ty := .quantity ⟨.difference { length := 1 }, 1, 0⟩ none none none
def kilometreType : Ty := .quantity ⟨.difference { length := 1 }, 1000, 0⟩ none none none
def secondType : Ty := .quantity ⟨.difference { time := 1 }, 1, 0⟩ none none none
def celsiusOrigin : String := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def celsiusType : Ty :=
  .quantity ⟨.point { temperature := 1 } celsiusOrigin, 1, 5463 / 20⟩ none none none

def precedence : Expr :=
  .binary .add (.rational 1) (.binary .mul (.rational 2) (.rational 3))
def convertedSum : Expr := .binary .add (.quantity metreType 1) (.quantity kilometreType 1)
def quantityProduct : Expr := .binary .mul (.quantity metreType 3) (.quantity secondType 2)
def flatArray : Expr := .array (.array [2, 2] .rational)
  [.rational 1, .rational 2, .rational 3, .rational 4]
def scalarInterval : Expr := .interval (.rational (-1)) (.rational (2 / 3))
def quantityInterval : Expr := .interval (.quantity kilometreType 1) (.quantity metreType 1500)
def reversedInterval : Expr := .interval (.rational 1) (.rational 0)
def pointQuantity : Expr := .quantity celsiusType 20
def unsupportedRecord : Expr := .record (.record [("x", .rational)]) [("x", .rational 1)]
def emptyParameters : Expr := .record (.record []) []
def sampledLaw : Expr := .sample (.probabilityLaw ⟨"law:bernoulli"⟩ .rational emptyParameters)
def effectfulArithmetic : Expr := .binary .add sampledLaw (.rational 1)
def booleanComparison : Expr := .comparison .ge (.quantity kilometreType 1) (.quantity metreType 1000)
def selectedConditional : Expr :=
  .conditional (.comparison .lt (.rational 1) (.rational 2)) (.quantity kilometreType 2) (.quantity metreType 1500)
def falseConditional : Expr := .conditional (.boolean false) (.rational (2 / 3)) (.rational (9 / 4))
def expensiveBranch : Expr := .binary .add (.binary .mul (.rational 2) (.rational 3)) (.rational 4)
def selectedOnly : Expr := .conditional (.boolean true) (.rational 7) expensiveBranch
def invalidComparison : Expr := .comparison .eq (.rational 1) (.quantity metreType 1)
def invalidCondition : Expr := .conditional (.rational 1) (.rational 2) (.rational 3)
def invalidConditionalBranches : Expr :=
  .conditional (.boolean true) (.quantity metreType 1) (.quantity secondType 1)
def effectfulConditional : Expr := .conditional (.boolean true) (.rational 1) sampledLaw

theorem identity_preserved (id : ExecutionIdentity) (limits : ExecutionLimits) (input : SourcedExpr) :
    (execute id limits input).identity = id := by rfl

theorem zero_step_budget (id : ExecutionIdentity) (input : SourcedExpr) (depth array : Nat)
    (positive : 0 < depth) :
    (execute id { maxSteps := 0, maxDepth := depth, maxArrayElements := array } input).status = .resource ∧
    (execute id { maxSteps := 0, maxDepth := depth, maxArrayElements := array } input).code = some .stepLimit := by
  simp [execute, eval, recordNode, resultStatus, resultCode, Nat.not_le_of_gt positive,
    throwCode, Code.status]

theorem zero_depth_budget (id : ExecutionIdentity) (input : SourcedExpr) (steps array : Nat) :
    (execute id { maxSteps := steps, maxDepth := 0, maxArrayElements := array } input).status = .resource ∧
    (execute id { maxSteps := steps, maxDepth := 0, maxArrayElements := array } input).code = some .depthLimit := by
  cases steps <;> simp [execute, eval, recordNode, resultStatus, resultCode, throwCode, Code.status]

theorem exact_precedence :
    executionOptionValueEq (run precedence).value (some (.rational 7)) = true ∧
    (run precedence).steps = 5 ∧
    (run precedence).trace.map TraceEvent.expression = ["scalar", "scalar", "scalar", "binary", "binary"] := by
  decide +kernel

theorem exact_metre_kilometre_conversion :
    executionOptionValueEq (run convertedSum).value
      (some (.quantity (.difference { length := 1 }) 1001)) = true := by
  decide +kernel

theorem exact_quantity_product :
    executionOptionValueEq (run quantityProduct).value
      (some (.quantity (.difference { length := 1, time := 1 }) 6)) = true := by
  decide +kernel

theorem exact_flat_array :
    executionOptionValueEq (run flatArray).value (some (.array [2, 2]
      [.rational 1, .rational 2, .rational 3, .rational 4])) = true := by
  decide +kernel

theorem exact_intervals :
    executionOptionValueEq (run scalarInterval).value
      (some (.interval (.rational (-1)) (.rational (2 / 3)))) = true ∧
    executionOptionValueEq (run quantityInterval).value
      (some (.interval (.quantity (.difference { length := 1 }) 1000)
        (.quantity (.difference { length := 1 }) 1500))) = true := by
  decide +kernel

theorem exact_comparisons_and_conditionals :
    executionOptionValueEq (run booleanComparison).value (some (.boolean true)) = true ∧
    executionOptionValueEq (run selectedConditional).value
      (some (.quantity (.difference { length := 1 }) 2000)) = true ∧
    executionOptionValueEq (run falseConditional).value (some (.rational (9 / 4))) = true := by
  decide +kernel

theorem conditional_selected_branch_budget :
    let result := execute identity { maxSteps := 3, maxDepth := 10, maxArrayElements := 65536 }
      (sourced selectedOnly)
    executionOptionValueEq result.value (some (.rational 7)) = true ∧ result.steps = 3 ∧
    result.trace.map TraceEvent.expression = ["boolean", "scalar", "conditional"] := by
  decide +kernel

theorem unsupported_point_and_effectful :
    (run pointQuantity).status = .unsupported ∧ (run pointQuantity).code = some .unsupportedPointQuantity ∧
    (run unsupportedRecord).code = some .unsupportedExpression ∧
    (run sampledLaw).code = some .unsupportedEffectfulExecution ∧
    (run effectfulArithmetic).code = some .unsupportedEffectfulExecution := by
  decide +kernel

theorem invalid_comparison_and_conditional_execution :
    (run invalidComparison).status = .failure ∧ (run invalidComparison).code = some .comparisonType ∧
    (run invalidCondition).code = some .conditionType ∧
    (run invalidConditionalBranches).code = some .conditionalType ∧
    (run effectfulConditional).status = .unsupported ∧
    (run effectfulConditional).code = some .unsupportedEffectfulExecution := by
  decide +kernel

theorem reversed_interval_fails :
    (run reversedInterval).status = .failure ∧ (run reversedInterval).code = some .intervalOrder := by
  decide +kernel

theorem array_budget_fails :
    (execute identity { maxSteps := 100, maxDepth := 10, maxArrayElements := 3 }
      (sourced flatArray)).code = some .arrayLimit := by
  decide +kernel

theorem source_mismatch_preserves_other_identities :
    let other : ExecutionIdentity := ⟨"sha256:9999999999999999999999999999999999999999999999999999999999999999",
      irDigest, environmentDigest⟩
    let result := execute other defaultLimits (sourced (.rational 1))
    result.code = some .sourceMismatch ∧ result.identity = other := by
  decide +kernel

/-- Closed correspondence controls only; no general equivalence theorem is claimed. -/
theorem successful_denotation_correspondence :
    executionOptionValueEq (run precedence).value (TypedIR.denote precedence) = true ∧
    executionOptionValueEq (run convertedSum).value (TypedIR.denote convertedSum) = true ∧
    executionOptionValueEq (run flatArray).value (TypedIR.denote flatArray) = true ∧
    executionOptionValueEq (run booleanComparison).value (TypedIR.denote booleanComparison) = true ∧
    executionOptionValueEq (run selectedConditional).value (TypedIR.denote selectedConditional) = true ∧
    executionOptionValueEq (run falseConditional).value (TypedIR.denote falseConditional) = true := by
  decide +kernel

def nativeContract : Bool :=
  executionOptionValueEq (run precedence).value (some (.rational 7)) &&
  executionOptionValueEq (run convertedSum).value
    (some (.quantity (.difference { length := 1 }) 1001)) &&
  executionOptionValueEq (run quantityProduct).value
    (some (.quantity (.difference { length := 1, time := 1 }) 6)) &&
  (run flatArray).value.isSome && (run scalarInterval).value.isSome &&
  (run quantityInterval).value.isSome &&
  executionOptionValueEq (run booleanComparison).value (some (.boolean true)) &&
  executionOptionValueEq (run selectedConditional).value
    (some (.quantity (.difference { length := 1 }) 2000)) &&
  executionOptionValueEq (run falseConditional).value (some (.rational (9 / 4))) &&
  (execute identity { maxSteps := 3, maxDepth := 10 } (sourced selectedOnly)).steps == 3 &&
  (run invalidComparison).code == some .comparisonType &&
  (run invalidCondition).code == some .conditionType &&
  (run invalidConditionalBranches).code == some .conditionalType &&
  (run effectfulConditional).code == some .unsupportedEffectfulExecution &&
  (run pointQuantity).code == some .unsupportedPointQuantity &&
  (run unsupportedRecord).code == some .unsupportedExpression &&
  (run sampledLaw).code == some .unsupportedEffectfulExecution &&
  (run reversedInterval).code == some .intervalOrder &&
  (execute identity { maxSteps := 0, maxDepth := 1 } (sourced precedence)).code == some .stepLimit &&
  (execute identity { maxSteps := 100, maxDepth := 0 } (sourced precedence)).code == some .depthLimit &&
  (execute identity { maxSteps := 100, maxDepth := 10, maxArrayElements := 3 }
    (sourced flatArray)).code == some .arrayLimit

#print axioms identity_preserved
#print axioms zero_step_budget
#print axioms zero_depth_budget
#print axioms exact_precedence
#print axioms exact_metre_kilometre_conversion
#print axioms exact_quantity_product
#print axioms exact_flat_array
#print axioms exact_intervals
#print axioms exact_comparisons_and_conditionals
#print axioms conditional_selected_branch_budget
#print axioms unsupported_point_and_effectful
#print axioms invalid_comparison_and_conditional_execution
#print axioms reversed_interval_fails
#print axioms array_budget_fails
#print axioms source_mismatch_preserves_other_identities
#print axioms successful_denotation_correspondence

end SciCert.Language.Semantics
