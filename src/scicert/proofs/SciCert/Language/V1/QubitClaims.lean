import SciCert.Scientific.QubitInstrument

/-! Bounded, pure source claims for ideal single-qubit experiments. The canonical
source encoding and evaluator share the same typed program. A per-input theorem
relates the original bytes to the predicate on that program's exact law. -/
namespace SciCert.Language.V1.QubitClaims

open SciCert.Qubit

inductive Initial where
  | bloch (state : BlochVector)
  | density (matrix : HermitianEntries)

structure Rotation where
  row0 : BlochVector
  row1 : BlochVector
  row2 : BlochVector

inductive Operation where
  | discard (axis : BlochVector)
  | select (plus : Bool) (axis : BlochVector)
  | rotate (rotation : Rotation)

inductive Scope where
  | unconditional | conditional | joint

structure Claim where
  moduleName : String
  name : String
  initial : Initial
  operations : List Operation
  observable : BlochVector
  plus : Bool
  scope : Scope
  asserted : ℚ

structure Finding where
  selectionProbability : ℚ
  outcomeProbability : ℚ
  claimProbability : ℚ
  deriving DecidableEq

private def quoted (s : String) : String := "\"" ++ s ++ "\""

private def array (values : List String) : String :=
  "[" ++ String.intercalate ", " values ++ "]"

private def decimal : Int → String
  | .ofNat n => toString n
  | .negSucc n => String.mk ('-' :: (toString n.succ).toList)

private def rational (q : ℚ) : String := quoted (decimal q.num ++ "/" ++ toString q.den)

private def vector (v : BlochVector) : String := array [rational v.x, rational v.y, rational v.z]

private def Initial.source : Initial → String
  | .bloch v => "bloch(" ++ vector v ++ ")"
  | .density m => "density(" ++ array [rational m.diagonal00, rational m.diagonal11,
      rational m.real01, rational m.imag01] ++ ")"

private def Operation.source : Operation → String
  | .discard axis => "discard(" ++ vector axis ++ ")"
  | .select plus axis => (if plus then "select_plus(" else "select_minus(") ++ vector axis ++ ")"
  | .rotate r => "rotate(" ++ array [vector r.row0, vector r.row1, vector r.row2] ++ ")"

private def Scope.source : Scope → String
  | .unconditional => "unconditional"
  | .conditional => "conditional"
  | .joint => "joint"

def Claim.source (c : Claim) : String :=
  "language \"1.0\";\nmodule " ++ c.moduleName ++ " version \"1\";\n\nclaim " ++ c.name ++
  " {\n  initial = " ++ c.initial.source ++ ";\n  operations = " ++
  array (c.operations.map Operation.source) ++ ";\n  observable = " ++ vector c.observable ++
  ";\n  outcome = " ++ quoted (if c.plus then "plus" else "minus") ++
  ";\n  scope = " ++ quoted c.scope.source ++ ";\n  equals = " ++ rational c.asserted ++ ";\n}\n"

private def identifierStart (c : Char) : Bool :=
  c == '_' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def identifier (qualified : Bool) : Bool → List Char → Bool
  | start, [] => !start
  | true, c :: rest => identifierStart c && identifier qualified false rest
  | false, c :: rest =>
    if qualified && c == '.' then identifier qualified true rest
    else (identifierStart c || ('0' ≤ c && c ≤ '9')) && identifier qualified false rest

private def Initial.toState (i : Initial) : Option BlochVector := do
  let state ← match i with
    | .bloch v => some v
    | .density m => if m.trace == 1 then some (ofDensity m) else none
  if state.normSq ≤ 1 then some state else none

private def Rotation.apply (r : Rotation) (v : BlochVector) : Option BlochVector := do
  let a : BlochVector := ⟨r.row0.x, r.row1.x, r.row2.x⟩
  let b : BlochVector := ⟨r.row0.y, r.row1.y, r.row2.y⟩
  let c : BlochVector := ⟨r.row0.z, r.row1.z, r.row2.z⟩
  let det := a.x * (b.y * c.z - b.z * c.y) - b.x * (a.y * c.z - a.z * c.y) +
    c.x * (a.y * b.z - a.z * b.y)
  guard (a.normSq == 1 && b.normSq == 1 && c.normSq == 1 &&
    a.dot b == 0 && a.dot c == 0 && b.dot c == 0 && det == 1)
  return ⟨r.row0.dot v, r.row1.dot v, r.row2.dot v⟩

private def probability (plus : Bool) (state axis : BlochVector) : ℚ :=
  if plus then plusProbability state axis else minusProbability state axis

private structure Run where
  state : BlochVector
  selectionProbability : ℚ := 1
  selected : Bool := false

private def Run.step (run : Run) : Operation → Option Run
  | .discard axis => do
    guard (axis.normSq == 1)
    return {run with state := unconditionalState run.state axis}
  | .select plus axis => do
    guard (axis.normSq == 1)
    let state ← conditionalState plus run.state axis
    return ⟨state, run.selectionProbability * probability plus run.state axis, true⟩
  | .rotate rotation => do
    let state ← rotation.apply run.state
    return {run with state := state}

def Claim.evaluate (c : Claim) : Option Finding := do
  guard (identifier true true c.moduleName.toList && identifier false true c.name.toList &&
    c.operations.length ≤ 8 && c.observable.normSq == 1)
  let state ← c.initial.toState
  let run ← c.operations.foldlM Run.step {state := state}
  let p := probability c.plus run.state c.observable
  let reported ← match c.scope with
    | .unconditional => if run.selected then none else some p
    | .conditional => if run.selected then some p else none
    | .joint => if run.selected then some (p * run.selectionProbability) else none
  return ⟨run.selectionProbability, p, reported⟩

def Claim.proves (c : Claim) (original : List UInt8) (finding : Finding) : Prop :=
  c.source.toUTF8.data.toList = original ∧ c.evaluate = some finding ∧
    finding.claimProbability = c.asserted

end SciCert.Language.V1.QubitClaims
