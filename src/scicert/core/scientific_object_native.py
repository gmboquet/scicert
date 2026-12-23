"""Optional Lean denotation/replay for bounded exact W38 scientific objects.

The committed host object and language modules are not changed. This disjoint
adapter canonicalizes live host objects, requires an exact approved
LeanInstallation, and asks owned Lean code to canonical-encode and byte-compare
the original packet and recheck its mathematical meaning. SHA-256 identities are
freshly recomputed and host-bound; Lean is not claimed to compute SHA-256.

Native success covers only the admitted one-frame rational/integer/quantity
fragment below. It is not physical validity, empirical qualification, full W38,
reviewer acceptance, native model execution, or production admission.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import tempfile
from typing import Any, Mapping

from .budget import Budget, Limits
from .codec import canonical, ingress, raw_digest
from .errors import VerificationError, require
from .lean_bridge import LeanInstallation
from .owned_kernel import check_owned_source
from . import scientific_objects as host


NATIVE_PROFILE = "bounded-exact-scientific-object-denotation/v1"
PACKET_FORMAT = "scicert-w38-scientific-object-replay/0.1"
CONTEXT_FORMAT = "scicert-w38-native-context/0.1"
RESULT_FORMAT = "scicert-w38-scientific-object-native-result/0.1"
KERNEL_SCOPE = (
    "one-frame-exact-rational-integer-quantity-context-units-closed-arithmetic-"
    "equations-and-finite-probability-only"
)
MAX_SOURCE_BYTES = 4096
MAX_PACKET_BYTES = 12_000
MODULES = [
    "SciCert.Units",
    "SciCert.Scientific.Measures",
    "SciCert.Scientific.Dimensions",
    "SciCert.Wire.StrictJson",
    "SciCert.Wire.FormalGrammar",
    "SciCert.Wire.GrammarLemmas",
    "SciCert.Wire.ParserSoundness",
    "SciCert.Wire.RecursiveSoundness",
    "SciCert.Wire.ResourceSoundness",
    "SciCert.Wire.RationalText",
    "SciCert.Wire.Fields",
    "SciCert.Scientific.ObjectReplay",
]
METHOD_AUDITS = [
    "SciCert.Scientific.ObjectReplay.conversion_preserves_reference",
    "SciCert.Scientific.ObjectReplay.evaluate_literal",
    "SciCert.Scientific.ObjectReplay.evaluate_same_dimension_quantity_addition",
    "SciCert.Scientific.ObjectReplay.probability_empty",
]
INPUT_AUDITS = [
    "SciCert.ScientificObjectInput.original_packet",
    "SciCert.ScientificObjectInput.source_context_identity",
    "SciCert.ScientificObjectInput.conclusion",
    "SciCert.ScientificObjectInput.original_meaning",
]
_CODEC_LIMITS = Limits(
    bytes=MAX_PACKET_BYTES, depth=128, nodes=200_000,
    string_chars=8192, seconds=280,
)
_NATIVE_LIMITS = Limits(seconds=280)


def _fraction(value: Any, code: str = "W38_NATIVE_EXACT_RATIONAL") -> Fraction:
    require(type(value) in (int, Fraction) and type(value) is not bool, code)
    return value if type(value) is Fraction else Fraction(value)


def _q(value: Any) -> str:
    exact = _fraction(value)
    return f"{exact.numerator}/{exact.denominator}"


def _safe_name(value: Any) -> str:
    require(type(value) is str and bool(value), "W38_NATIVE_NAME")
    require(
        ("A" <= value[0] <= "Z" or "a" <= value[0] <= "z" or value[0] == "_")
        and all(
            "A" <= character <= "Z" or "a" <= character <= "z"
            or "0" <= character <= "9" or character == "_"
            for character in value[1:]
        ), "W38_NATIVE_NAME",
    )
    return value


def _dimension(dimension: Any) -> list[str]:
    require(type(dimension) is host.Dimension, "W38_NATIVE_DIMENSION")
    return [_q(entry) for entry in dimension.exponents]


def _type(value_type: Any) -> dict[str, Any]:
    if value_type == host.INTEGER:
        return {"kind": "integer", "dimension": None}
    if value_type == host.RATIONAL:
        return {"kind": "rational", "dimension": None}
    require(type(value_type) is host.QuantityType, "W38_NATIVE_TYPE")
    return {"kind": "quantity", "dimension": _dimension(value_type.dimension)}


def _infer_type(value: Any):
    if type(value) is host.Quantity:
        return host.QuantityType(value.dimension)
    exact = _fraction(value)
    return host.INTEGER if exact.denominator == 1 else host.RATIONAL


def _value(value: Any, value_type: Any = None) -> dict[str, Any]:
    value_type = _infer_type(value) if value_type is None else value_type
    require(host.value_matches(value, value_type), "W38_NATIVE_VALUE_TYPE")
    exact = value.reference_value if type(value) is host.Quantity else _fraction(value)
    return {"type": _type(value_type), "value": _q(exact)}


def _same_value(first: Any, second: Any) -> bool:
    if type(first) is type(second) is host.Quantity:
        return first.dimension == second.dimension and first.reference_value == second.reference_value
    if type(first) is host.Quantity or type(second) is host.Quantity:
        return False
    if type(first) in (int, Fraction) and type(second) in (int, Fraction):
        return _fraction(first) == _fraction(second)
    return False


def _context_document(context: Any) -> dict[str, Any]:
    require(type(context) is host.ScientificContext, "W38_NATIVE_CONTEXT")
    require(context.parent is None, "W38_NATIVE_CONTEXT_SCOPE",
            "The admitted native fragment uses one explicit context frame")
    variables = []
    spaces = []
    distributions = []
    for item in context.objects.values():
        if type(item) is host.Variable:
            require(item.space is None and item.initializer is None, "W38_NATIVE_VARIABLE")
            _type(item.value_type)
            variables.append({"name": item.name, "type": _type(item.value_type), "role": item.role})
        elif type(item) is host.Space:
            require(item.domain is None and item.members is not None, "W38_NATIVE_SPACE")
            _type(item.value_type)
            spaces.append({
                "name": item.name, "type": _type(item.value_type),
                "members": [_value(member, item.value_type) for member in item.members],
            })
        elif type(item) is host.FiniteDistribution:
            require(context.lookup(item.sample_space.name, host.Space) is item.sample_space,
                    "W38_NATIVE_OBJECT_IDENTITY")
            require(item.sample_space.members is not None, "W38_NATIVE_SPACE")
            distributions.append({
                "name": item.name, "sample_space": item.sample_space.name,
                "atoms": [
                    {"value": _value(atom.value, item.sample_space.value_type), "mass": _q(atom.mass)}
                    for atom in item.atoms
                ],
            })
        else:
            raise VerificationError(
                "W38_NATIVE_OBJECT", f"Unsupported context object: {type(item).__name__}",
            )
    for rows in (variables, spaces, distributions):
        rows.sort(key=lambda row: row["name"])
    return {
        "format": CONTEXT_FORMAT, "variables": variables,
        "spaces": spaces, "distributions": distributions,
    }


def _expression(expression: Any, context: host.ScientificContext, depth: int = 0) -> dict[str, Any]:
    require(depth <= 64, "W38_NATIVE_EXPRESSION_DEPTH")
    if type(expression) is host.Literal:
        return {"tag": "literal", "value": _value(expression.value, expression.value_type)}
    if type(expression) is host.VariableReference:
        require(context.lookup(expression.variable.name, host.Variable) is expression.variable,
                "W38_NATIVE_OBJECT_IDENTITY")
        return {"tag": "variable", "name": expression.variable.name}
    if type(expression) is host.UnaryExpression:
        require(expression.operator in {"+", "-"}, "W38_NATIVE_OPERATOR")
        rebuilt = host.unary(expression.operator, expression.operand)
        require(rebuilt.result_type == expression.result_type, "W38_NATIVE_EXPRESSION_TYPE")
        return {
            "tag": "unary", "operator": expression.operator,
            "operand": _expression(expression.operand, context, depth + 1),
        }
    if type(expression) is host.BinaryExpression:
        if expression.operator == "^":
            require(type(expression.right) is host.Literal, "W38_NATIVE_EXPONENT")
            exponent = _fraction(expression.right.value, "W38_NATIVE_EXPONENT")
            require(exponent.denominator == 1 and abs(exponent.numerator) <= 32,
                    "W38_NATIVE_EXPONENT")
            rebuilt = host.binary("^", expression.left, expression.right)
            require(rebuilt.result_type == expression.result_type, "W38_NATIVE_EXPRESSION_TYPE")
            return {
                "tag": "power", "base": _expression(expression.left, context, depth + 1),
                "exponent": exponent.numerator,
            }
        require(expression.operator in {"+", "-", "*", "/"}, "W38_NATIVE_OPERATOR")
        rebuilt = host.binary(expression.operator, expression.left, expression.right)
        require(rebuilt.result_type == expression.result_type, "W38_NATIVE_EXPRESSION_TYPE")
        return {
            "tag": "binary", "operator": expression.operator,
            "left": _expression(expression.left, context, depth + 1),
            "right": _expression(expression.right, context, depth + 1),
        }
    raise VerificationError(
        "W38_NATIVE_EXPRESSION", f"Unsupported expression: {type(expression).__name__}",
    )


def _binding_documents(context: host.ScientificContext, bindings: Any) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    require(isinstance(bindings, Mapping), "W38_NATIVE_BINDINGS")
    documents = []
    actual = {}
    for name, value in bindings.items():
        require(type(name) is str, "W38_NATIVE_BINDING_NAME")
        variable = context.lookup(name, host.Variable)
        require(host.value_matches(value, variable.value_type), "W38_NATIVE_BINDING_TYPE")
        documents.append({"name": name, "value": _value(value, variable.value_type)})
        actual[name] = value
    documents.sort(key=lambda row: row["name"])
    return documents, actual


def _evaluated_expression(expression: host.Expression, bindings: Mapping[str, Any]) -> dict[str, Any]:
    value = host.evaluate(expression, bindings)
    return _value(value, expression.scientific_type)


def _unit_documents(units: Any, readings: Any) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    require(isinstance(units, Mapping) and isinstance(readings, Mapping), "W38_NATIVE_UNITS")
    require(set(units) == set(readings), "W38_NATIVE_UNIT_READINGS")
    documents = []
    quantities = {}
    for name, unit in units.items():
        require(type(name) is str and type(unit) is host.Unit, "W38_NATIVE_UNIT")
        quantity = unit.read(readings[name])
        quantities[name] = quantity
        documents.append({
            "name": name, "dimension": _dimension(unit.dimension),
            "scale": _q(unit.scale), "reading": _q(readings[name]),
            "reference": _q(quantity.reference_value),
        })
    documents.sort(key=lambda row: row["name"])
    conversions = []
    for source in sorted(units):
        for destination in sorted(units):
            if units[source].dimension == units[destination].dimension:
                converted = units[source].convert(quantities[source], units[destination])
                conversions.append({
                    "source": source, "destination": destination,
                    "value": _q(converted.reference_value),
                })
    return documents, conversions


def _documents(
    context: Any, *, source: bytes | None, units: Any, unit_readings: Any,
    bindings: Any, expressions: Any, equations: Any,
) -> tuple[dict[str, Any], bytes]:
    require(source is None or type(source) is bytes, "W38_NATIVE_SOURCE")
    require(source is None or len(source) <= MAX_SOURCE_BYTES, "W38_NATIVE_SOURCE_BYTES")
    context_document = _context_document(context)
    context_raw = canonical(context_document, _CODEC_LIMITS)
    binding_documents, actual_bindings = _binding_documents(context, bindings)
    unit_documents, conversion_documents = _unit_documents(units, unit_readings)

    require(isinstance(expressions, Mapping), "W38_NATIVE_EXPRESSIONS")
    expression_documents = []
    for name, expression in expressions.items():
        require(type(name) is str and isinstance(expression, host.Expression),
                "W38_NATIVE_EXPRESSION")
        expression_documents.append({
            "name": name, "expression": _expression(expression, context),
            "value": _evaluated_expression(expression, actual_bindings),
        })
    expression_documents.sort(key=lambda row: row["name"])

    require(type(equations) is tuple, "W38_NATIVE_EQUATIONS")
    equation_documents = []
    for equation in equations:
        require(type(equation) is host.Equation, "W38_NATIVE_EQUATION")
        left = host.evaluate(equation.left, actual_bindings)
        right = host.evaluate(equation.right, actual_bindings)
        equation_documents.append({
            "name": equation.name, "left": _expression(equation.left, context),
            "right": _expression(equation.right, context),
            "left_value": _value(left, equation.left.scientific_type),
            "right_value": _value(right, equation.right.scientific_type),
            "holds": _same_value(left, right),
        })
    equation_documents.sort(key=lambda row: row["name"])

    probability_documents = []
    for item in sorted(context.objects.values(), key=lambda value: value.name):
        if type(item) is not host.FiniteDistribution:
            continue
        members = item.sample_space.members
        assert members is not None
        events = [(member,) for member in members] + [tuple(members)]
        for event in events:
            probability_documents.append({
                "distribution": item.name,
                "event": [_value(value, item.sample_space.value_type) for value in event],
                "value": _q(item.probability(event)),
            })

    packet = {
        "format": PACKET_FORMAT, "profile": NATIVE_PROFILE,
        "source_sha256": None if source is None else raw_digest(source),
        "source_bytes": 0 if source is None else len(source),
        "context_sha256": raw_digest(context_raw), "context": context_document,
        "units": unit_documents, "conversions": conversion_documents,
        "bindings": binding_documents, "expressions": expression_documents,
        "equations": equation_documents, "probabilities": probability_documents,
    }
    for row in (
        packet["context"]["variables"] + packet["context"]["spaces"]
        + packet["context"]["distributions"] + packet["units"]
        + packet["bindings"] + packet["expressions"] + packet["equations"]
    ):
        _safe_name(row["name"])
    raw = canonical(packet, _CODEC_LIMITS)
    require(ingress(raw, _CODEC_LIMITS) == packet, "W38_NATIVE_CANONICAL_PACKET")
    require(len(raw) <= MAX_PACKET_BYTES, "W38_NATIVE_PACKET_BYTES")
    return packet, raw


def canonical_scientific_object_packet(
    context: Any, *, source: bytes | None = None, units: Any = None,
    unit_readings: Any = None, bindings: Any = None, expressions: Any = None,
    equations: Any = (),
) -> bytes:
    """Return the exact canonical packet for the admitted live host objects."""
    _, raw = _documents(
        context, source=source, units={} if units is None else units,
        unit_readings={} if unit_readings is None else unit_readings,
        bindings={} if bindings is None else bindings,
        expressions={} if expressions is None else expressions, equations=equations,
    )
    return raw


def _lean_string(value: str) -> str:
    return json.dumps(value, ensure_ascii=True)


def _lean_q(value: str) -> str:
    exact = Fraction(value)
    return f"({exact.numerator}/{exact.denominator} : ℚ)"


def _lean_dimension(values: list[str]) -> str:
    return "![" + ",".join(_lean_q(value) for value in values) + "]"


def _lean_type(document: dict[str, Any]) -> str:
    if document["kind"] == "integer":
        return ".integer"
    if document["kind"] == "rational":
        return ".rational"
    return f"(.quantity {_lean_dimension(document['dimension'])})"


def _lean_value(document: dict[str, Any]) -> str:
    return f"⟨{_lean_type(document['type'])},{_lean_q(document['value'])}⟩"


def _lean_list(values: list[str]) -> str:
    return "[" + ",".join(values) + "]"


def _lean_expression(document: dict[str, Any]) -> str:
    tag = document["tag"]
    if tag == "literal":
        return f"(.literal {_lean_value(document['value'])})"
    if tag == "variable":
        return f"(.variable {_lean_string(document['name'])})"
    if tag == "unary":
        return f"(.unary {_lean_string(document['operator'])} {_lean_expression(document['operand'])})"
    if tag == "binary":
        return (
            f"(.binary {_lean_string(document['operator'])} "
            f"{_lean_expression(document['left'])} {_lean_expression(document['right'])})"
        )
    require(tag == "power", "W38_NATIVE_RENDER")
    return f"(.power {_lean_expression(document['base'])} ({document['exponent']} : Int))"


def _lean_expected(packet: dict[str, Any]) -> str:
    context = packet["context"]
    variables = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_type(row['type'])},{_lean_string(row['role'])}⟩"
        for row in context["variables"]
    ])
    spaces = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_type(row['type'])},"
        f"{_lean_list([_lean_value(value) for value in row['members']])}⟩"
        for row in context["spaces"]
    ])
    distributions = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_string(row['sample_space'])},"
        f"{_lean_list([f'⟨{_lean_value(atom["value"])},{_lean_q(atom["mass"])}⟩' for atom in row['atoms']])}⟩"
        for row in context["distributions"]
    ])
    context_lean = f"⟨{variables},{spaces},{distributions}⟩"
    source_identity = "none" if packet["source_sha256"] is None else f"some {_lean_string(packet['source_sha256'])}"
    units = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_dimension(row['dimension'])},"
        f"{_lean_q(row['scale'])},{_lean_q(row['reading'])},{_lean_q(row['reference'])}⟩"
        for row in packet["units"]
    ])
    conversions = _lean_list([
        f"⟨{_lean_string(row['source'])},{_lean_string(row['destination'])},{_lean_q(row['value'])}⟩"
        for row in packet["conversions"]
    ])
    bindings = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_value(row['value'])}⟩"
        for row in packet["bindings"]
    ])
    expressions = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_expression(row['expression'])},{_lean_value(row['value'])}⟩"
        for row in packet["expressions"]
    ])
    equations = _lean_list([
        f"⟨{_lean_string(row['name'])},{_lean_expression(row['left'])},{_lean_expression(row['right'])},"
        f"{_lean_value(row['left_value'])},{_lean_value(row['right_value'])},{str(row['holds']).lower()}⟩"
        for row in packet["equations"]
    ])
    probabilities = _lean_list([
        f"⟨{_lean_string(row['distribution'])},"
        f"{_lean_list([_lean_value(value) for value in row['event']])},{_lean_q(row['value'])}⟩"
        for row in packet["probabilities"]
    ])
    return (
        f"⟨{source_identity},{packet['source_bytes']},{_lean_string(packet['context_sha256'])},"
        f"{context_lean},{units},{conversions},{bindings},{expressions},{equations},{probabilities}⟩"
    )


def _byte_literal(raw: bytes) -> str:
    return ",".join(str(byte) for byte in raw)


def render_scientific_object_certificate(packet_raw: bytes, source: bytes | None = None) -> str:
    """Render the verifier-owned Lean replay for one canonical packet."""
    require(type(packet_raw) is bytes and type(source) in (bytes, type(None)), "W38_NATIVE_RENDER_INPUT")
    packet = ingress(packet_raw, _CODEC_LIMITS)
    require(canonical(packet, _CODEC_LIMITS) == packet_raw, "W38_NATIVE_CANONICAL_PACKET")
    require(packet["format"] == PACKET_FORMAT and packet["profile"] == NATIVE_PROFILE,
            "W38_NATIVE_PACKET_FORMAT")
    require(all(byte < 128 for byte in packet_raw), "W38_NATIVE_ASCII_PACKET")
    source_raw = b"" if source is None else source
    require(len(source_raw) == packet["source_bytes"], "W38_NATIVE_SOURCE_BYTES")
    expected_source_identity = "none" if source is None else f"some {_lean_string(raw_digest(source))}"
    require(packet["source_sha256"] == (None if source is None else raw_digest(source)),
            "W38_NATIVE_SOURCE_IDENTITY")
    return f"""import SciCert.Scientific.ObjectReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace SciCert.ScientificObjectInput
open SciCert.Scientific.ObjectReplay

def packetBytes : List UInt8 := [{_byte_literal(packet_raw)}]
def sourceBytes : List UInt8 := [{_byte_literal(source_raw)}]
def sourceIdentity : Option String := {expected_source_identity}
def expected : Packet := {_lean_expected(packet)}

theorem original_packet : encodePacketBytes expected = packetBytes := by
  decide +kernel

theorem source_context_identity : sourceBytes.length = expected.sourceBytes ∧
    expected.sourceSha256 = sourceIdentity ∧
    expected.contextSha256 = {_lean_string(packet['context_sha256'])} := by
  decide +kernel

theorem conclusion : expected.Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem original_meaning : encodePacketBytes expected = packetBytes ∧
    expected.Valid := ⟨original_packet, conclusion⟩

#print axioms original_packet
#print axioms source_context_identity
#print axioms conclusion
#print axioms original_meaning
end SciCert.ScientificObjectInput
"""


def _fresh_packet(context, source, units, unit_readings, bindings, expressions, equations) -> bytes:
    return canonical_scientific_object_packet(
        context, source=source, units=units, unit_readings=unit_readings,
        bindings=bindings, expressions=expressions, equations=equations,
    )


def replay_scientific_objects(
    context: Any, installation: Any, *, source: bytes | None = None,
    units: Any = None, unit_readings: Any = None, bindings: Any = None,
    expressions: Any = None, equations: Any = (), expected_packet: bytes | None = None,
    proof_source: Any = None, budget: Budget | None = None,
) -> dict[str, Any]:
    """Replay live host objects, rejecting stale packets and changed contexts."""
    require(type(installation) is LeanInstallation, "W38_NATIVE_BACKEND")
    require(type(budget) in (Budget, type(None)), "W38_NATIVE_BUDGET")
    budget = Budget(_NATIVE_LIMITS) if budget is None else budget
    units = {} if units is None else units
    unit_readings = {} if unit_readings is None else unit_readings
    bindings = {} if bindings is None else bindings
    expressions = {} if expressions is None else expressions
    packet_raw = _fresh_packet(context, source, units, unit_readings, bindings, expressions, equations)
    if expected_packet is not None:
        require(type(expected_packet) is bytes, "W38_NATIVE_STALE_PACKET")
        require(expected_packet == packet_raw, "W38_NATIVE_STALE_PACKET")
    if proof_source is None:
        with tempfile.TemporaryDirectory(prefix="scicert-w38-object-proof-") as folder:
            return replay_scientific_objects(
                context, installation, source=source, units=units, unit_readings=unit_readings,
                bindings=bindings, expressions=expressions, equations=equations,
                expected_packet=packet_raw, proof_source=Path(folder) / "Certificate.lean",
                budget=budget,
            )
    generated = render_scientific_object_certificate(packet_raw, source)
    require(len(generated.encode("utf-8")) <= 100_000, "W38_NATIVE_GENERATED_SOURCE_LIMIT")
    evidence = check_owned_source(
        installation, MODULES, METHOD_AUDITS, INPUT_AUDITS, generated,
        proof_source, budget, helpers=[Path(__file__), Path(host.__file__)],
    )
    require(
        evidence["accepted"] is True and evidence["kernel_checked"] is True
        and set(evidence["input_audits"]) == set(INPUT_AUDITS)
        and set(evidence["method_audits"]) == set(METHOD_AUDITS)
        and all(
            row["passed"] is True and "sorryAx" not in row["axioms"]
            for audits in (evidence["input_audits"], evidence["method_audits"])
            for row in audits.values()
        ), "W38_NATIVE_AUDIT",
    )
    fresh = _fresh_packet(context, source, units, unit_readings, bindings, expressions, equations)
    require(fresh == packet_raw, "W38_NATIVE_STALE_CONTEXT")
    packet = ingress(packet_raw, _CODEC_LIMITS)
    # Report only directly witnessed closed expression entries, not the mere
    # presence of a quantity-typed variable or the broader host-side fragment.
    quantity_addition_count = sum(
        row["expression"]["tag"] == "binary"
        and row["expression"]["operator"] == "+"
        and row["value"]["type"]["kind"] == "quantity"
        for row in packet["expressions"]
    )
    return {
        "format": RESULT_FORMAT, **evidence,
        "native_profile": NATIVE_PROFILE, "kernel_scope": KERNEL_SCOPE,
        "canonical_packet_sha256": raw_digest(packet_raw),
        "context_sha256": packet["context_sha256"], "source_sha256": packet["source_sha256"],
        "canonical_packet_bytes": len(packet_raw), "canonical_source_bytes": packet["source_bytes"],
        "variable_count": len(packet["context"]["variables"]),
        "space_count": len(packet["context"]["spaces"]),
        "distribution_count": len(packet["context"]["distributions"]),
        "unit_count": len(packet["units"]), "conversion_count": len(packet["conversions"]),
        "expression_count": len(packet["expressions"]), "equation_count": len(packet["equations"]),
        "probability_query_count": len(packet["probabilities"]),
        "same_dimension_quantity_addition_count": quantity_addition_count,
        "native_original_canonical_byte_encoding_replay_established": True,
        "native_original_canonical_byte_decode_established": False,
        "native_exact_mathematical_correspondence_established": True,
        "native_dimension_unit_quantity_replay_established": bool(
            quantity_addition_count or packet["units"] or packet["conversions"] or any(
                variable["type"]["dimension"] is not None
                for variable in packet["context"]["variables"]
            )
        ),
        "native_same_dimension_quantity_addition_replay_established": bool(
            quantity_addition_count
        ),
        "native_typed_context_expression_equation_replay_established": True,
        "native_finite_probability_replay_established": bool(packet["probabilities"]),
        "native_sha256_computation_established": False,
        "host_raw_sha256_binding_in_tcb": True,
        "host_object_capture_in_tcb": True,
        "host_fallback_used": False,
        "real_scalar_or_continuous_probability_supported": False,
        "symbolic_operators_or_models_executed": False,
        "physical_validity_established": False,
        "empirical_qualification_established": False,
        "independent_external_review_established": False,
        "full_w38_established": False,
        "production_admitted": False,
        "qualification_status": "NOT_QUALIFIED",
    }


__all__ = [
    "INPUT_AUDITS", "KERNEL_SCOPE", "METHOD_AUDITS", "MODULES", "NATIVE_PROFILE",
    "PACKET_FORMAT", "RESULT_FORMAT", "canonical_scientific_object_packet",
    "render_scientific_object_certificate", "replay_scientific_objects",
]
