"""Prepare a source-bound local quantity comparison for formal intake."""
from __future__ import annotations

from scicert.core.codec import raw_digest
from scicert.core.errors import require
from scicert.language import typed_ir as ir

from .affine import AffinePoint
from .compiler import compile_source, decode_json, decode_value, digest, run_compiled
from .runtime import Quantity


REQUEST_FORMAT = "scicert-quantity-comparison-request/1"
PREPARATION_FORMAT = "scicert-quantity-comparison-preparation/1"
MAX_REQUEST_BYTES = 16_384

_OPERATORS = {
    "==": ir.ComparisonOperator.EQ,
    "!=": ir.ComparisonOperator.NE,
    "<": ir.ComparisonOperator.LT,
    "<=": ir.ComparisonOperator.LE,
    ">": ir.ComparisonOperator.GT,
    ">=": ir.ComparisonOperator.GE,
}


def _selected_context(side: dict) -> tuple:
    require(type(side) is dict and set(side) == {"binding", "frame", "coordinate", "time"}
            and type(side["binding"]) is str, "COMPARISON_REQUEST", "Expected a named operand and its context")
    return tuple(
        None if side[field] is None else constructor(side[field])
        for field, constructor in (("frame", ir.FrameId), ("coordinate", ir.CoordinateId), ("time", ir.TimeId))
    )


def _quantity_type(node: dict, context: tuple) -> ir.QuantityType:
    checked = node["type"]
    arguments = checked["arguments"]
    if checked["name"] == "Quantity" and len(arguments) == 1:
        measure = ir.MeasureType(ir.AffineKind.DIFFERENCE, tuple(arguments[0]))
    else:
        require(checked["name"] == "AffinePoint" and len(arguments) == 2,
                "COMPARISON_OPERAND", "Expected a dimensioned difference or an affine point")
        measure = ir.MeasureType(ir.AffineKind.POINT, tuple(arguments[0]), arguments[1])
    return ir.QuantityType(ir.Unit.reference(measure), *context)


def _span(source: bytes, source_sha256: str, node: dict) -> ir.SourceSpan:
    start, end = node["span"]["start"], node["span"]["end"]
    require(0 <= start < end <= len(source), "COMPARISON_SOURCE_SPAN")
    return ir.SourceSpan(source_sha256, start, end)


def prepare_quantity_comparison(source: bytes, request: bytes, *, request_sha256: str) -> dict:
    """Bind a closed local comparison to the host-selected context and exact source readings."""
    require(type(request) is bytes and len(request) <= MAX_REQUEST_BYTES and raw_digest(request) == request_sha256,
            "COMPARISON_REQUEST_PIN", "The original request differs from its selected digest")
    selected = decode_json(request)
    require(type(selected) is dict and set(selected) == {"format", "source_sha256", "binding", "left", "right"}
            and selected["format"] == REQUEST_FORMAT and type(selected["binding"]) is str, "COMPARISON_REQUEST")
    contexts = [_selected_context(selected[role]) for role in ("left", "right")]
    source_sha256 = selected["source_sha256"]
    require(type(source) is bytes and raw_digest(source) == source_sha256,
            "COMPARISON_SOURCE_PIN", "The source differs from the selected original")
    compiled = compile_source(source)
    declarations = compiled["typed_ir"]
    require("scientific" not in compiled and all(declaration["kind"] == "let" for declaration in declarations),
            "COMPARISON_PROFILE", "Expected a closed module containing only local let declarations")
    values = {row["fields"]["name"]: row["fields"]["value"] for row in declarations}
    binding = selected["binding"]
    node = values.get(binding)
    require(node is not None and node["kind"] == "binary" and node["fields"]["op"] in _OPERATORS,
            "COMPARISON_BINDING", "Expected a top-level comparison binding")
    comparison_span = _span(source, source_sha256, node)
    operator = _OPERATORS[node["fields"]["op"]]

    selected_operands = {}
    for role, context in zip(("left", "right"), contexts, strict=True):
        operand = node["fields"][role]
        name = selected[role]["binding"]
        require(operand["kind"] == "name" and operand["fields"]["name"] == name and name in values,
                "COMPARISON_OPERAND_BINDING", f"The selected {role} binding differs from the source operand")
        selected_operands[role] = (name, _quantity_type(operand, context), _span(source, source_sha256, operand))
    left_type, right_type = (selection[1] for selection in selected_operands.values())
    require(left_type.semantic_key == right_type.semantic_key, "COMPARISON_TYPE",
            "The readings must share a measure type, frame, coordinate and clock")

    executions = {}
    names = (selection[0] for selection in selected_operands.values())
    for name in dict.fromkeys((*names, binding)):
        receipt = run_compiled(source, compiled, binding=name)
        require(receipt["outcome"] == "SUCCESS", "COMPARISON_EXECUTION",
                f"The selected binding {name} failed: {receipt['diagnostic']}")
        executions[name] = receipt

    operands = {}
    for role, (name, typ, span) in selected_operands.items():
        value = decode_value(executions[name]["value"])
        expected = typ.unit.measure_type
        carrier = AffinePoint if expected.kind is ir.AffineKind.POINT else Quantity
        require(type(value) is carrier and value.dimension == expected.dimension
                and getattr(value, "origin", None) == expected.origin, "COMPARISON_EXECUTION_TYPE")
        operands[role] = ir.QuantityLiteral(typ, value.reference_value, span)
    comparison = ir.ComparisonExpr(operator, operands["left"], operands["right"], comparison_span)
    result = ir.export(comparison)
    require(executions[binding]["value"] == {"kind": "bool", "value": result["denotation"]["value"]},
            "COMPARISON_DENOTATION_MISMATCH")

    bundle = {
        "format": PREPARATION_FORMAT,
        "request_sha256": request_sha256,
        "source_sha256": source_sha256,
        "binding": binding,
        "operator": operator.value,
        "compilation": {
            "identity": compiled["identity"],
            "implementation": compiled["implementation"],
            "execution_plan_sha256": digest(compiled["execution_plan"]),
            "module_lock_sha256": compiled["execution_plan"]["module_lock_sha256"],
        },
        "operands": {
            role: {
                "binding": name,
                "definition_span": _span(source, source_sha256, values[name]).export(),
                "execution_identity": executions[name]["identity"],
                "reading": ir.export(operands[role]),
            }
            for role, (name, _, _) in selected_operands.items()
        },
        "comparison": result,
        "execution_identity": executions[binding]["identity"],
        "authority": {
            "reference_execution_agrees": True,
            "formal_handoff_accepted": False,
            "verified_compilation": False,
            "scientific_qualification": False,
        },
    }
    bundle["identity"] = digest(bundle)
    return bundle
