"""Source-bound ordinary derivatives and separate scalar approximation bounds."""

from collections.abc import Mapping
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from .dynamics_certificates import _fields
from .model_relations import _original_indices
from .rational import format_q, rational


REQUEST = "geolean-scalar-analytic-derivative-request/1"
PACKET = "geolean-scalar-analytic-derivative/1"
RESULT = "scicert-scalar-analytic-derivative-result/1"
_TERMS = ("square", "linear", "offset")
_MODELS = ("primal", "approximation")


def _model_indices(declaration):
    models = {role: _fields(declaration[role], {"original", *_TERMS}, "ANALYTIC_DERIVATIVE_MODEL") for role in _MODELS}
    indices = {role: entry["original"] for role, entry in models.items()}
    indices.update({role: declaration[role] for role in ("differentiation_variable", "normalization")})
    return models, indices


def _contexts(declaration, attachments, budget, used_bytes):
    models, indices = _model_indices(declaration)
    originals = _original_indices(indices, attachments, budget, used_bytes, "ANALYTIC_DERIVATIVE")
    documents = {role: decode(attachments[index["sha256"]], budget.limits) for role, index in originals.items()}
    units = declaration["units"]
    variable = _fields(documents["differentiation_variable"], {"format", "name", "unit"}, "ANALYTIC_DERIVATIVE_VARIABLE")
    require(variable["format"] == "scicert-analytic-scalar-variable/1"
            and type(variable["name"]) is str and re.fullmatch(r"[a-zA-Z_][a-zA-Z_0-9]{0,127}", variable["name"])
            and unit_type(variable["unit"]) == unit_type(units["variable"]), "ANALYTIC_DERIVATIVE_VARIABLE")
    normalization = {
        "format": "scicert-analytic-scalar-normalization/1", "basis": "exact-si-power-basis", "origin_si": "0/1",
        "variable_unit": units["variable"], "output_unit": units["output"],
    }
    require(canonical(documents["normalization"], budget.limits) == canonical(normalization, budget.limits),
            "ANALYTIC_DERIVATIVE_NORMALIZATION")
    for role in _MODELS:
        expected = {
            "format": "scicert-scalar-quadratic-model/1",
            "variable_digest": originals["differentiation_variable"]["sha256"],
            "normalization_digest": originals["normalization"]["sha256"],
            "coefficients": {key: models[role][key] for key in _TERMS},
        }
        require(documents[role] == expected, "ANALYTIC_DERIVATIVE_MODEL_MEANING", role)
    return models, originals


def _report(models, extent, budget, bits):
    primal, approximation = [tuple(rational(models[role][key], bits) for key in _TERMS) for role in _MODELS]
    square, linear, offset = (abs(a - b) for a, b in zip(primal, approximation, strict=True))
    forward = budget.fraction(square * extent**2 + linear * extent + offset)
    derivative = budget.fraction(2 * square * extent + linear)
    slopes = [budget.fraction(2 * point[0]) for point in (primal, approximation)]
    require(all(max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits
                for value in (forward, derivative, *slopes)), "ANALYTIC_DERIVATIVE_REPORT_LIMIT")
    return {
        "primal_derivative": {"slope": format_q(slopes[0]), "offset": format_q(primal[1])},
        "approximation_derivative": {"slope": format_q(slopes[1]), "offset": format_q(approximation[1])},
        "forward_error": format_q(forward),
        "derivative_error": format_q(derivative),
    }, forward, derivative


def _request(raw, pin, limits, *, used_bytes):
    require(type(raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(used_bytes <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(raw) == pin, "ANALYTIC_DERIVATIVE_REQUEST_PIN")
    return _fields(decode(raw, limits), {"format", "declaration", "maximum_forward_error", "maximum_derivative_error"},
                   "ANALYTIC_DERIVATIVE_REQUEST")


def _declaration(value):
    return _fields(value, {
        *_MODELS, "differentiation_variable", "normalization", "units", "domain", "derivative_notion",
        "approximation_relation", "evidence",
    }, "ANALYTIC_DERIVATIVE_DECLARATION")


def _calculate(declaration, attachments, budget, used_bytes):
    limits = budget.limits
    require(declaration["derivative_notion"] == "ordinary" and declaration["approximation_relation"] == "analytic",
            "ANALYTIC_DERIVATIVE_PROFILE")
    evidence = _fields(declaration["evidence"], {"event_and_reset", "implicit_solve", "estimator_statistics"},
                       "ANALYTIC_DERIVATIVE_EVIDENCE")
    require(all(value == "not_applicable" for value in evidence.values()), "ANALYTIC_DERIVATIVE_EVIDENCE")
    units = _fields(declaration["units"], {"variable", "output", "derivative"}, "ANALYTIC_DERIVATIVE_UNITS")
    variable, output, derivative_unit = (unit_type(units[key]) for key in ("variable", "output", "derivative"))
    require(derivative_unit == tuple(a - b for a, b in zip(output, variable, strict=True)), "ANALYTIC_DERIVATIVE_UNITS")
    bits = min(256, limits.input_integer_bits)
    domain = _fields(declaration["domain"], {"lower", "upper"}, "ANALYTIC_DERIVATIVE_DOMAIN")
    lower, upper = (rational(domain[key], bits) for key in ("lower", "upper"))
    require(lower < upper, "ANALYTIC_DERIVATIVE_DOMAIN")
    models, originals = _contexts(declaration, attachments, budget, used_bytes)
    report, forward, derivative = _report(models, max(abs(lower), abs(upper)), budget, bits)
    return report, originals, forward, derivative


def produce_analytic_derivative(request_raw: bytes, *, adopted_digest: str, attachments: Mapping[str, bytes],
                                limits: Limits | None = None):
    """Construct the exact analytic packet and preserve separate limit outcomes."""
    require(type(request_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "ANALYTIC_DERIVATIVE_ATTACHMENTS")
    budget = Budget(limits)
    limits = budget.limits
    request = _request(request_raw, adopted_digest, limits, used_bytes=len(request_raw))
    require(request["format"] == REQUEST, "ANALYTIC_DERIVATIVE_FORMAT")
    declaration = _declaration(request["declaration"])
    report, originals, forward, derivative = _calculate(declaration, attachments, budget, len(request_raw))
    packet = canonical({"format": PACKET, "declaration": declaration, "report": report}, limits)
    require(len(request_raw) + len(packet) + sum(index["bytes"] for index in originals.values()) <= limits.bytes,
            "BYTE_LIMIT")
    bits = min(256, limits.input_integer_bits)
    cap_checks = {
        "forward": forward <= rational(request["maximum_forward_error"], bits),
        "derivative": derivative <= rational(request["maximum_derivative_error"], bits),
    }
    return packet, {
        "request_sha256": adopted_digest, "packet_sha256": raw_digest(packet),
        "limits_met": cap_checks, "native_kernel_checked": False, "empirical_qualification_established": False,
    }


def verify_analytic_derivative(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                               attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Check both original scalar models on the adopted ordinary analytic domain."""
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "ANALYTIC_DERIVATIVE_ATTACHMENTS")
    budget = Budget(limits)
    limits = budget.limits
    used_bytes = len(request_raw) + len(packet_raw)
    request = _request(request_raw, adopted_digest, limits, used_bytes=used_bytes)
    packet = _fields(decode(packet_raw, limits), {"format", "declaration", "report"}, "ANALYTIC_DERIVATIVE_PACKET")
    require(request["format"] == REQUEST and packet["format"] == PACKET, "ANALYTIC_DERIVATIVE_FORMAT")
    declaration = _declaration(request["declaration"])
    require(canonical(packet["declaration"], limits) == canonical(declaration, limits), "ANALYTIC_DERIVATIVE_BINDING")
    report, originals, forward, derivative = _calculate(declaration, attachments, budget, used_bytes)
    bits = min(256, limits.input_integer_bits)
    require(packet["report"] == report, "ANALYTIC_DERIVATIVE_REPORT_MISMATCH")
    require(forward <= rational(request["maximum_forward_error"], bits), "ANALYTIC_FORWARD_ERROR_EXCEEDED")
    require(derivative <= rational(request["maximum_derivative_error"], bits), "ANALYTIC_DERIVATIVE_ERROR_EXCEEDED")
    return {
        "format": RESULT,
        "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "originals": originals,
        "declaration": declaration,
        "report": report,
        "native_kernel_checked": False,
        "empirical_qualification_established": False,
    }
