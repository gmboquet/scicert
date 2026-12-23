"""Build the GeoLean input for an original local quantity comparison."""
from __future__ import annotations

import json

from scicert.core.codec import raw_digest

from .compiler import digest
from .quantity_comparison import prepare_quantity_comparison


FORMAT = "scicert-geolean-quantity-comparison-input/1"
IMPORT = "GeoLean.Scientific.QuantityComparison"
METHOD = "GeoLean.Language.TypedIR.SourcedExpr.checked_quantity_comparison_readings"
THEOREM = "SciCert.W38QuantityComparison.checked_reference_comparison"

_CONTEXT = (("frame", "Frame", "FrameId"), ("coordinate", "Coordinate", "CoordinateId"),
            ("time", "Time", "TimeId"))


def _reading_definitions(role, operand):
    reading = operand["reading"]
    typ = reading["type"]
    measure = typ["unit"]["type"]
    axes = "⟨" + ", ".join(map(str, measure["dimension"])) + "⟩"
    carrier = (f'.point {axes} {json.dumps(measure["origin"])}' if measure["kind"] == "point"
               else f".difference {axes}")
    numerator, denominator = reading["denotation"]["reference_value"].split("/")
    lines = [f"def {role}Unit : GeoLean.Language.TypedIR.Unit := ⟨{carrier}, 1, 0⟩"]
    for key, name, lean_type in _CONTEXT:
        value = "none" if typ[key] is None else f"some ⟨{json.dumps(typ[key])}⟩"
        lines.append(f"def {role}{name} : Option {lean_type} := {value}")
    lines += [
        f"def {role}Reading : ℚ := ({numerator} : ℚ) / ({denominator} : ℚ)",
        f"def {role}Type : Ty := .quantity {role}Unit {role}Frame {role}Coordinate {role}Time",
        f"def {role}Expr : Expr := .quantity {role}Type {role}Reading",
    ]
    return "\n".join(lines)


def _render(preparation):
    left, right = (_reading_definitions(role, preparation["operands"][role]) for role in ("left", "right"))
    span = preparation["comparison"]["span"]
    original = f"⟨{json.dumps(span['source'])}, {span['start']}, {span['end']}⟩"
    expected = str(preparation["comparison"]["denotation"]["value"]).lower()
    request_pin = json.dumps(preparation["request_sha256"])
    compilation_pin = json.dumps(preparation["compilation"]["identity"])
    preparation_pin = json.dumps(preparation["identity"])
    return f"""import {IMPORT}

namespace SciCert.W38QuantityComparison
open GeoLean.Language.TypedIR

{left}

{right}

def requestIdentity : String := {request_pin}
def compilationIdentity : String := {compilation_pin}
def preparationIdentity : String := {preparation_pin}
def comparisonOperator : CompareOp := .{preparation["operator"]}
def sourceComparison : SourcedExpr := ⟨{original}, .comparison comparisonOperator leftExpr rightExpr⟩

private def checkedBoolean : Option Bool :=
  match sourceComparison.checkPure with
  | some (.boolean, .boolean b) => some b
  | _ => none

theorem checked_reference_comparison :
    requestIdentity = {request_pin} ∧
    compilationIdentity = {compilation_pin} ∧
    preparationIdentity = {preparation_pin} ∧
    sourceComparison.span = {original} ∧
    sourceComparison.span.Valid = true ∧
    sourceComparison.checkPure = some (.boolean, .boolean {expected}) ∧
    Value.boolean {expected} = .boolean (applyComparison comparisonOperator leftReading rightReading) ∧
    leftUnit.type = rightUnit.type ∧ leftFrame = rightFrame ∧
    leftCoordinate = rightCoordinate ∧ leftTime = rightTime := by
  have observed : checkedBoolean = some {expected} := by decide +kernel
  have accepted : sourceComparison.checkPure = some (.boolean, .boolean {expected}) := by
    unfold checkedBoolean at observed
    split at observed <;> simp_all
  have leftDenoted : denote leftExpr = some (.quantity leftUnit.type leftReading) := by
    have valid : leftUnit.Valid := by decide +kernel
    simp only [leftExpr, leftType, denote, if_pos valid] <;> simp [leftUnit]
  have rightDenoted : denote rightExpr = some (.quantity rightUnit.type rightReading) := by
    have valid : rightUnit.Valid := by decide +kernel
    simp only [rightExpr, rightType, denote, if_pos valid] <;> simp [rightUnit]
  obtain ⟨validSpan, readingResult, measure, frame, coordinate, time⟩ :=
    SourcedExpr.checked_quantity_comparison_readings
      (sourced := sourceComparison) (left := leftExpr) (right := rightExpr)
      (operator := comparisonOperator) (leftUnit := leftUnit) (rightUnit := rightUnit)
      (leftFrame := leftFrame) (rightFrame := rightFrame)
      (leftCoordinate := leftCoordinate) (rightCoordinate := rightCoordinate)
      (leftTime := leftTime) (rightTime := rightTime)
      rfl rfl rfl leftDenoted rightDenoted accepted
  exact ⟨rfl, rfl, rfl, rfl, validSpan, accepted, readingResult, measure, frame, coordinate, time⟩

end SciCert.W38QuantityComparison

#print axioms {METHOD}
#print axioms {THEOREM}
"""


def prepare_geolean_quantity_comparison(source: bytes, request: bytes, *, request_sha256: str) -> dict:
    """Render the formal input from freshly reconstructed original comparison evidence."""
    preparation = prepare_quantity_comparison(source, request, request_sha256=request_sha256)
    lean = _render(preparation)
    result = {
        "format": FORMAT,
        "preparation": preparation,
        "lean": {
            "import": IMPORT,
            "method": METHOD,
            "theorem": THEOREM,
            "source": lean,
            "source_sha256": raw_digest(lean.encode("utf-8")),
        },
        "authority": {"kernel_checked": False, "formal_handoff_accepted": False, "scientific_qualification": False},
    }
    result["identity"] = digest(result)
    return result
