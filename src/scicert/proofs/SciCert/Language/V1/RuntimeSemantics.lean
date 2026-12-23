import SciCert.Language.Types

/-! # Source-bound operational semantics for a bounded SciCert 1.0 fragment

This is an independent, fuel-bounded evaluator for exact scalar and quantity
expressions, source-ordered immutable globals, and direct nonrecursive pure calls.
It is not the Python interpreter, a parser, a type checker, or a scientific
qualification result. Numeric literal decoding and AST construction are part of
the explicitly retained host bridge. Every represented source span carries the
module's source-byte identity. Internal fuel exhaustion is distinct from every
source runtime outcome and therefore cannot silently agree with a host result.
-/

namespace SciCert.Language.V1.RuntimeSemantics

structure SourceSpan where
  sourceSha256 : String
  sourceBytes : Nat
  start : Nat
  finish : Nat
  line : Nat
  column : Nat
  deriving DecidableEq

def SourceSpan.Valid (span : SourceSpan) : Bool :=
  span.sourceSha256.length = 71 && span.start ≤ span.finish &&
  span.finish ≤ span.sourceBytes && 0 < span.line && 0 < span.column

structure Limits where
  maxSteps : Nat := 100000
  maxDepth : Nat := 64
  maxBits : Nat := 16384
  maxCalls : Nat := 10000
  maxTraceEvents : Nat := 100000
  deriving DecidableEq

def defaultLimits : Limits := {}

inductive UnaryOp where | plus | minus | not deriving DecidableEq
inductive BinaryOp where
  | add | sub | mul | div | pow
  | eq | ne | lt | le | gt | ge | and | or
  deriving DecidableEq

inductive Expr where
  | number (span : SourceSpan) (text : String) (explicitExponent : Int)
      (exponentDigits : Nat) (value : ℚ)
  | quantity (span : SourceSpan) (text : String) (explicitExponent : Int)
      (exponentDigits : Nat) (value scale : ℚ) (dimension : List Int)
  | boolean (span : SourceSpan) (value : Bool)
  | name (span : SourceSpan) (name : String)
  | unary (span : SourceSpan) (operator : UnaryOp) (operand : Expr)
  | binary (span : SourceSpan) (operator : BinaryOp) (left right : Expr)
  | conditional (span : SourceSpan) (condition thenBranch otherwiseBranch : Expr)
  | call (span : SourceSpan) (callee : Expr) (arguments : List (SourceSpan × Option String × Expr))

inductive Statement where
  | letBinding (span : SourceSpan) (name : String) (value : Expr)
  | returnValue (span : SourceSpan) (value : Expr)

inductive Declaration where
  | letBinding (span : SourceSpan) (name : String) (value : Expr)
  | function (span : SourceSpan) (name : String) (parameters : List String)
      (body : List Statement)

structure Module where
  sourceSha256 : String
  sourceBytes : Nat
  declarations : List Declaration

inductive Value where
  | number (value : ℚ)
  | quantity (value : ℚ) (dimension : List Int)
  | boolean (value : Bool)
  | function (name : String)
  deriving DecidableEq

def dimensionless : List Int := [0, 0, 0, 0, 0, 0, 0]

def validDimension (dimension : List Int) : Bool :=
  dimension.length = 7 && dimension.all (fun axis => -127 ≤ axis && axis ≤ 127)

def addDimensions (left right : List Int) : List Int := left.zipWith (· + ·) right
def subDimensions (left right : List Int) : List Int := left.zipWith (· - ·) right
def scaleDimension (exponent : Int) (dimension : List Int) : List Int :=
  dimension.map (fun axis => axis * exponent)

inductive TraceEvent where
  | binding (sourceStart : Nat) (name : String)
  | branch (sourceStart : Nat) (selected : String)
  | call (sourceStart : Nat) (function : String)
  | returned (sourceStart : Nat) (function : String)
  | callFailed (sourceStart : Nat) (function : String) (reason : String)
  deriving DecidableEq

structure Failure where
  code : String
  message : String
  span : SourceSpan
  deriving DecidableEq

inductive Outcome where
  | success (value : Value)
  | failure (failure : Failure)
  deriving DecidableEq

structure ExecutionResult where
  outcome : Outcome
  steps : Nat
  trace : List TraceEvent
  deriving DecidableEq

def Expr.at : Expr → SourceSpan
  | .number span _ _ _ _ | .quantity span _ _ _ _ _ _ | .boolean span _ | .name span _ |
    .unary span _ _ | .binary span _ _ _ | .conditional span _ _ _ | .call span _ _ => span

def Statement.at : Statement → SourceSpan
  | .letBinding span _ _ | .returnValue span _ => span

def Declaration.at : Declaration → SourceSpan
  | .letBinding span _ _ | .function span _ _ _ => span

mutual
  def Expr.validSpans (module : Module) : Expr → Bool
    | .number span _ _ _ _ | .quantity span _ _ _ _ _ _ | .boolean span _ | .name span _ =>
        span.Valid && span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes
    | .unary span _ operand => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module operand
    | .binary span _ left right => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module left && Expr.validSpans module right
    | .conditional span condition thenBranch otherwiseBranch => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module condition && Expr.validSpans module thenBranch &&
        Expr.validSpans module otherwiseBranch
    | .call span callee arguments => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module callee && Arguments.validSpans module arguments

  def Arguments.validSpans (module : Module) :
      List (SourceSpan × Option String × Expr) → Bool
    | [] => true
    | (span, _, value) :: rest => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module value && Arguments.validSpans module rest

  def Statements.validSpans (module : Module) : List Statement → Bool
    | [] => true
    | .letBinding span _ value :: rest | .returnValue span value :: rest => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module value && Statements.validSpans module rest

  def Declarations.validSpans (module : Module) : List Declaration → Bool
    | [] => true
    | .letBinding span _ value :: rest => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Expr.validSpans module value && Declarations.validSpans module rest
    | .function span _ _ body :: rest => span.Valid &&
        span.sourceSha256 = module.sourceSha256 && span.sourceBytes = module.sourceBytes &&
        Statements.validSpans module body && Declarations.validSpans module rest
end

def Module.Valid (module : Module) : Bool :=
  module.sourceSha256.length = 71 && Declarations.validSpans module module.declarations

structure State where
  steps : Nat := 0
  depth : Nat := 0
  calls : Nat := 0
  globals : List (String × Value) := []
  trace : List TraceEvent := []

inductive Result (α : Type) where
  | success (value : α) (state : State)
  | failure (failure : Failure) (state : State)

abbrev EvalM (α : Type) := State → Result α

instance : Monad EvalM where
  pure value state := .success value state
  bind action next state :=
    match action state with
    | .success value following => next value following
    | .failure failure following => .failure failure following

def throwFailure (failure : Failure) : EvalM α := fun state => .failure failure state
def fail (span : SourceSpan) (code message : String) : EvalM α := throwFailure ⟨code, message, span⟩

def getState : EvalM State := fun state => .success state state
def setState (following : State) : EvalM Unit := fun _ => .success () following

def modifyState (change : State → State) : EvalM Unit := fun state => .success () (change state)

/-- Convert an outcome to data while retaining its exact post-failure state. -/
def attempt (action : EvalM α) : EvalM (Except Failure α) := fun state =>
  match action state with
  | .success value following => .success (.ok value) following
  | .failure failure following => .success (.error failure) following

def resume (outcome : Except Failure α) : EvalM α := fun state =>
  match outcome with
  | Except.ok value => .success value state
  | Except.error failure => throwFailure failure state

def tick (limits : Limits) (span : SourceSpan) : EvalM Unit := fun state =>
  let steps := state.steps + 1
  if steps > limits.maxSteps then
    .failure ⟨"RESOURCE_LIMIT", "execution step budget exhausted", span⟩ { state with steps := steps }
  else
    .success () { state with steps := steps }

def emit (limits : Limits) (span : SourceSpan) (event : TraceEvent) : EvalM Unit := fun state =>
  if state.trace.length ≥ limits.maxTraceEvents then
    .failure ⟨"RESOURCE_LIMIT", "trace event budget exhausted", span⟩ state
  else
    .success () { state with trace := state.trace ++ [event] }

def lookup (name : String) : List (String × Value) → Option Value
  | [] => none
  | (key, value) :: rest => if key = name then some value else lookup name rest

def findFunction (name : String) : List Declaration → Option Declaration
  | [] => none
  | .function span key parameters body :: rest =>
      if key = name then some (.function span key parameters body) else findFunction name rest
  | _ :: rest => findFunction name rest

def natBitLength (value : Nat) : Nat := if value = 0 then 0 else Nat.log2 value + 1
def rationalBits (value : ℚ) : Nat :=
  max (natBitLength value.num.natAbs) (natBitLength value.den)

def bounded (limits : Limits) (span : SourceSpan) (value : Value) : EvalM Value :=
  match value with
  | .number number | .quantity number _ =>
      if rationalBits number > limits.maxBits then
        fail span "RESOURCE_LIMIT" "exact arithmetic bit budget exhausted"
      else pure value
  | _ => pure value

def truth (span : SourceSpan) : Value → EvalM Bool
  | .boolean value => pure value
  | _ => fail span "CONDITION_TYPE" "condition must be Bool"

def numeric (span : SourceSpan) : Value → EvalM (ℚ × List Int × Bool)
  | .number value => pure (value, dimensionless, false)
  | .quantity value dimension => pure (value, dimension, true)
  | _ => fail span "NUMERIC_TYPE" "operation requires exact numbers or quantities"

def integer (span : SourceSpan) (label : String) : Value → EvalM Int
  | .number value =>
      if value.den = 1 then pure value.num
      else fail span "INTEGER_REQUIRED" (label ++ " must be an exact integer")
  | _ => fail span "INTEGER_REQUIRED" (label ++ " must be an exact integer")

def numericValue (isQuantity : Bool) (value : ℚ) (dimension : List Int) : Value :=
  if isQuantity then .quantity value dimension else .number value

def transparentEquality : Value → Value → Bool
  | .number left, .number right => left == right
  | .quantity left leftDimension, .quantity right rightDimension =>
      left == right && leftDimension == rightDimension
  | .boolean left, .boolean right => left == right
  | _, _ => false

def hasFunction : Value → Bool
  | .function _ => true
  | _ => false

def binary (limits : Limits) (span : SourceSpan) (operator : BinaryOp)
    (left right : Value) : EvalM Value := do
  match operator with
  | .eq | .ne =>
      if hasFunction left || hasFunction right then
        fail span "UNRESOLVED_COMPARISON" "function equality is not admitted"
      else
        let same := transparentEquality left right
        pure (.boolean (if operator = .eq then same else !same))
  | .and | .or => fail span "UNSUPPORTED_OPERATOR" "short-circuit operator reached strict arithmetic"
  | _ =>
      let (a, ad, aq) ← numeric span left
      let (b, bd, bq) ← numeric span right
      match operator with
      | .lt | .le | .gt | .ge =>
          if ad != bd || aq != bq then
            fail span "UNIT_MISMATCH" "operands require matching quantity dimensions"
          else
            match operator with
            | .lt => pure (.boolean (decide (a < b)))
            | .le => pure (.boolean (decide (a ≤ b)))
            | .gt => pure (.boolean (decide (a > b)))
            | .ge => pure (.boolean (decide (a ≥ b)))
            | _ => fail span "UNSUPPORTED_OPERATOR" "unsupported operator"
      | .add | .sub =>
          if ad != bd || aq != bq then
            fail span "UNIT_MISMATCH" "operands require matching quantity dimensions"
          else
            let value := if operator = .add then a + b else a - b
            bounded limits span (numericValue (aq || bq) value ad)
      | .mul | .div =>
          if operator = .div && b = 0 then
            fail span "DIVISION_BY_ZERO" "division denominator is zero"
          else
            let value := if operator = .mul then a * b else a / b
            let dimension := if operator = .mul then addDimensions ad bd else subDimensions ad bd
            if !validDimension dimension then
              fail span "UNIT_DIMENSION_LIMIT" "result exceeds dimension limits"
            else bounded limits span (numericValue (aq || bq) value dimension)
      | .pow => do
          if bq then fail span "EXPONENT_TYPE" "exponent must be dimensionless Integer"
          else
            let exponent ← integer span "exponent" right
            if a = 0 && exponent < 0 then
              fail span "DIVISION_BY_ZERO" "zero to negative power"
            else if exponent.natAbs > limits.maxBits ||
                rationalBits a * exponent.natAbs > limits.maxBits then
              fail span "RESOURCE_LIMIT" "power would exceed exact arithmetic budget"
            else
              let dimension := scaleDimension exponent ad
              if !validDimension dimension then
                fail span "UNIT_DIMENSION_LIMIT" "result exceeds dimension limits"
              else bounded limits span (numericValue aq (a ^ exponent) dimension)
      | _ => fail span "UNSUPPORTED_OPERATOR" "unsupported operator"

inductive StatementResult where
  | continue (environment : List (String × Value))
  | returned (value : Value)

def arrangeArguments (span : SourceSpan) (names : List String) :
    Nat → Nat → Bool → List (String × Value) → List (Option String × Value) →
      EvalM (List (String × Value))
  | 0, _, _, _, _ => fail span "NATIVE_FUEL_EXHAUSTED" "independent evaluator fuel exhausted"
  | fuel + 1, _, _, bindings, [] =>
      if bindings.length = names.length then pure bindings
      else fail span "ARGUMENT_COUNT" "missing required arguments"
  | fuel + 1, positional, named, bindings, (label, value) :: rest => do
      let (name, nextPositional, nextNamed) ←
        match label with
        | none =>
            if named then fail span "ARGUMENT_ORDER" "positional argument follows named argument"
            else if positional ≥ names.length then fail span "ARGUMENT_COUNT" "too many arguments"
            else
              match names.get? positional with
              | none => fail span "ARGUMENT_COUNT" "too many arguments"
              | some name => pure (name, positional + 1, false)
        | some name => pure (name, positional, true)
      if !names.contains name then fail span "UNKNOWN_ARGUMENT" ("unknown argument " ++ name)
      else if bindings.any (fun binding => binding.1 = name) then
        fail span "DUPLICATE_ARGUMENT" ("duplicate argument " ++ name)
      else arrangeArguments span names fuel nextPositional nextNamed (bindings ++ [(name, value)]) rest

mutual
  def evalArguments (module : Module) (limits : Limits) (span : SourceSpan) :
      Nat → List (String × Value) → List (SourceSpan × Option String × Expr) →
        EvalM (List (Option String × Value))
    | 0, _, _ => fail span "NATIVE_FUEL_EXHAUSTED" "independent evaluator fuel exhausted"
    | fuel + 1, _, [] => pure []
    | fuel + 1, environment, (_, name, value) :: rest => do
        let evaluated ← evalExpr module limits fuel environment value
        let following ← evalArguments module limits span fuel environment rest
        pure ((name, evaluated) :: following)

  def evalStatements (module : Module) (limits : Limits) (span : SourceSpan) :
      Nat → List (String × Value) → List Statement → EvalM StatementResult
    | 0, _, _ => fail span "NATIVE_FUEL_EXHAUSTED" "independent evaluator fuel exhausted"
    | fuel + 1, environment, [] => pure (.continue environment)
    | fuel + 1, environment, .letBinding span name value :: rest => do
        tick limits span
        let evaluated ← evalExpr module limits fuel environment value
        evalStatements module limits span fuel ((name, evaluated) :: environment) rest
    | fuel + 1, environment, .returnValue span value :: _ => do
        tick limits span
        let evaluated ← evalExpr module limits fuel environment value
        pure (.returned evaluated)

  def callFunction (module : Module) (limits : Limits) (span : SourceSpan) :
      Nat → String → List (Option String × Value) → EvalM Value
    | 0, _, _ => fail span "NATIVE_FUEL_EXHAUSTED" "independent evaluator fuel exhausted"
    | fuel + 1, name, arguments => do
        modifyState (fun state => { state with calls := state.calls + 1 })
        let state ← getState
        if state.calls > limits.maxCalls then
          fail span "RESOURCE_LIMIT" "function call budget exhausted"
        else
          match findFunction name module.declarations with
          | none => fail span "NOT_CALLABLE" "value is not callable"
          | some (.function declaration _ parameters body) =>
              let bindings ← arrangeArguments span parameters fuel 0 false [] arguments
              emit limits span (.call span.start name)
              let outcome ← attempt (do
                let result ← evalStatements module limits span fuel bindings body
                match result with
                | .continue _ => fail declaration "MISSING_RETURN" "function terminated without a return value"
                | .returned value =>
                    emit limits span (.returned span.start name)
                    pure value)
              match outcome with
              | .ok value => pure value
              | .error original =>
                  -- The trace may already be full. Retain the first fault
                  -- and only append this secondary event if it fits.
                  let _ ← attempt (emit limits span (.callFailed span.start name original.code))
                  throwFailure original
          | _ => fail span "NOT_CALLABLE" "value is not callable"

  def evalExpr (module : Module) (limits : Limits) :
      Nat → List (String × Value) → Expr → EvalM Value
    | 0, _, expression => fail expression.at "NATIVE_FUEL_EXHAUSTED" "independent evaluator fuel exhausted"
    | fuel + 1, environment, expression => do
        tick limits expression.at
        modifyState (fun state => { state with depth := state.depth + 1 })
        let entered ← getState
        if entered.depth > limits.maxDepth then
          modifyState (fun state => { state with depth := state.depth - 1 })
          fail expression.at "RESOURCE_LIMIT" "evaluation nesting budget exhausted"
        else
          let outcome ← attempt (do
            let value ←
              match expression with
              | .number span _ exponent digits value =>
                  if digits > 6 || exponent.natAbs * 4 > limits.maxBits then
                    fail span "RESOURCE_LIMIT" "numeric exponent exceeds arithmetic budget"
                  else pure (.number value)
              | .quantity span text exponent digits value scale dimension => do
                  let numberValue ← evalExpr module limits fuel environment
                    (.number span text exponent digits value)
                  match numberValue with
                  | .number number =>
                      if !validDimension dimension then
                        fail span "UNIT_DIMENSION_LIMIT" "result exceeds dimension limits"
                      else pure (.quantity (number * scale) dimension)
                  | _ => fail span "NUMERIC_TYPE" "operation requires exact numbers or quantities"
              | .boolean _ value => pure (.boolean value)
              | .name span name => do
                  let state ← getState
                  match lookup name environment with
                  | some value => pure value
                  | none =>
                      match lookup name state.globals with
                      | some value => pure value
                      | none =>
                          match findFunction name module.declarations with
                          | some _ => pure (.function name)
                          | none => fail span "UNKNOWN_NAME" ("unknown name " ++ name)
              | .unary span operator operand => do
                  let value ← evalExpr module limits fuel environment operand
                  match operator with
                  | .not => pure (.boolean (!(← truth span value)))
                  | .plus | .minus =>
                      let (number, dimension, isQuantity) ← numeric span value
                      let result := if operator = .plus then number else -number
                      pure (numericValue isQuantity result dimension)
              | .binary span operator left right => do
                  let leftValue ← evalExpr module limits fuel environment left
                  match operator with
                  | .and =>
                      if ← truth span leftValue then
                        let rightValue ← evalExpr module limits fuel environment right
                        pure (.boolean (← truth span rightValue))
                      else pure (.boolean false)
                  | .or =>
                      if ← truth span leftValue then pure (.boolean true)
                      else
                        let rightValue ← evalExpr module limits fuel environment right
                        pure (.boolean (← truth span rightValue))
                  | _ =>
                      let rightValue ← evalExpr module limits fuel environment right
                      binary limits span operator leftValue rightValue
              | .conditional span condition thenBranch otherwiseBranch => do
                  let selected ← truth span (← evalExpr module limits fuel environment condition)
                  emit limits span (.branch span.start (if selected then "then" else "otherwise"))
                  if selected then evalExpr module limits fuel environment thenBranch
                  else evalExpr module limits fuel environment otherwiseBranch
              | .call span callee arguments => do
                  let function ← evalExpr module limits fuel environment callee
                  let values ← evalArguments module limits span fuel environment arguments
                  match function with
                  | .function name => callFunction module limits span fuel name values
                  | _ =>
                      modifyState (fun state => { state with calls := state.calls + 1 })
                      let state ← getState
                      if state.calls > limits.maxCalls then
                        fail span "RESOURCE_LIMIT" "function call budget exhausted"
                      else fail span "NOT_CALLABLE" "value is not callable"
            bounded limits expression.at value)
          modifyState (fun state => { state with depth := state.depth - 1 })
          resume outcome
  termination_by structural fuel _ _ => fuel
end

def initializeGlobals (module : Module) (limits : Limits) : List Declaration → EvalM Unit
  | [] => pure ()
  | .letBinding span name value :: rest => do
      let evaluated ← evalExpr module limits (limits.maxSteps + 8) [] value
      emit limits span (.binding span.start name)
      modifyState (fun state => { state with globals := state.globals ++ [(name, evaluated)] })
      initializeGlobals module limits rest
  | .function _ _ _ _ :: rest => initializeGlobals module limits rest

def execute (module : Module) (binding : String) (limits : Limits) : ExecutionResult :=
  if !module.Valid then
    let span : SourceSpan := ⟨module.sourceSha256, module.sourceBytes, 0, 0, 1, 1⟩
    { outcome := .failure ⟨"INVALID_SOURCE_SPAN", "source span or module byte identity is invalid", span⟩,
      steps := 0, trace := [] }
  else
    let action := do
      initializeGlobals module limits module.declarations
      let state ← getState
      match lookup binding state.globals with
      | some value => pure value
      | none => fail (⟨module.sourceSha256, module.sourceBytes, 0, 0, 1, 1⟩ : SourceSpan) "UNKNOWN_NAME" ("unknown name " ++ binding)
    match action {} with
    | .success value state => { outcome := .success value, steps := state.steps, trace := state.trace }
    | .failure failure state => { outcome := .failure failure, steps := state.steps, trace := state.trace }

end SciCert.Language.V1.RuntimeSemantics
