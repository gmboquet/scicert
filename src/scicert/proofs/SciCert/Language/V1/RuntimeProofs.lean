import SciCert.Language.V1.RuntimeSemantics

/-! Closed kernel controls for the bounded SciCert 1.0 operational evaluator. -/

namespace SciCert.Language.V1.RuntimeProofs

open SciCert.Language.V1.RuntimeSemantics

def digest : String := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
def span (start finish : Nat) : SourceSpan := ⟨digest, 256, start, finish, 1, start + 1⟩
def number (offset : Nat) (value : ℚ) : Expr := .number (span offset offset) (toString offset) 0 1 value
def boolean (offset : Nat) (value : Bool) : Expr := .boolean (span offset offset) value
def name (offset : Nat) (value : String) : Expr := .name (span offset offset) value

def arithmeticModule : Module :=
  ⟨digest, 256, [
    .letBinding (span 0 10) "result"
      (.binary (span 1 9) .add (number 2 (1 / 3)) (number 4 (1 / 6)))
  ]⟩

def arithmeticResult : ExecutionResult :=
  ⟨.success (.number (1 / 2)), 3, [.binding 0 "result"]⟩

theorem exact_arithmetic : execute arithmeticModule "result" defaultLimits = arithmeticResult := by
  decide +kernel

def divisionModule : Module :=
  ⟨digest, 256, [
    .letBinding (span 0 10) "result"
      (.binary (span 1 9) .div (number 2 1) (number 4 0))
  ]⟩

def divisionResult : ExecutionResult :=
  ⟨.failure ⟨"DIVISION_BY_ZERO", "division denominator is zero", span 1 9⟩, 3, []⟩

theorem division_failure_retained : execute divisionModule "result" defaultLimits = divisionResult := by
  decide +kernel

def functionModule : Module :=
  ⟨digest, 256, [
    .function (span 0 40) "twicePlus" ["x"] [
      .letBinding (span 2 12) "y" (.binary (span 4 10) .add (name 5 "x") (number 7 1)),
      .returnValue (span 14 24) (.binary (span 16 22) .mul (name 17 "y") (number 20 2))
    ],
    .letBinding (span 42 60) "result"
      (.call (span 43 59) (name 43 "twicePlus") [(span 52 53, none, number 52 3)])
  ]⟩

def functionResult : ExecutionResult :=
  ⟨.success (.number 8), 11, [.call 43 "twicePlus", .returned 43 "twicePlus", .binding 42 "result"]⟩

theorem function_trace_retained : execute functionModule "result" defaultLimits = functionResult := by
  decide +kernel

theorem zero_step_budget :
    execute arithmeticModule "result" { maxSteps := 0 } =
      ⟨.failure ⟨"RESOURCE_LIMIT", "execution step budget exhausted", span 1 9⟩, 1, []⟩ := by
  decide +kernel

def metre : List Int := [1, 0, 0, 0, 0, 0, 0]
def second : List Int := [0, 0, 1, 0, 0, 0, 0]
def quantity (offset : Nat) (value scale : ℚ) (dimension : List Int) : Expr :=
  .quantity (span offset offset) "1" 0 1 value scale dimension

def quantityModule : Module :=
  ⟨digest, 256, [
    .letBinding (span 0 20) "result"
      (.binary (span 1 19) .add (quantity 2 1 1 metre) (quantity 4 1 (1 / 100) metre))
  ]⟩

theorem quantity_arithmetic : execute quantityModule "result" defaultLimits =
    ⟨.success (.quantity (101 / 100) metre), 5, [.binding 0 "result"]⟩ := by
  decide +kernel

def quantityMismatchModule : Module :=
  ⟨digest, 256, [
    .letBinding (span 0 20) "result"
      (.binary (span 1 19) .add (quantity 2 1 1 metre) (quantity 4 1 1 second))
  ]⟩

theorem quantity_unit_mismatch : execute quantityMismatchModule "result" defaultLimits =
    ⟨.failure ⟨"UNIT_MISMATCH", "operands require matching quantity dimensions", span 1 19⟩, 5, []⟩ := by
  decide +kernel

#print axioms exact_arithmetic
#print axioms division_failure_retained
#print axioms function_trace_retained
#print axioms zero_step_budget
#print axioms quantity_arithmetic
#print axioms quantity_unit_mismatch

end SciCert.Language.V1.RuntimeProofs
