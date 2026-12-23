"""Finite evaluation and explicit ordered limits of the normalized regulator model."""

from collections.abc import Mapping
from fractions import Fraction
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from .dynamics_certificates import _fields
from .rational import format_q, rational


REQUEST = "geolean-model-relation-request/1"
PACKET = "geolean-model-relation-report/1"
RESULT = "scicert-regulated-model-relation-result/1"
AFFINE_MODEL = "scicert-finite-affine-reduction-model/1"
AFFINE_REGIME = "scicert-finite-affine-reduction-regime/1"
AFFINE_OBSERVABLE = "scicert-finite-affine-reduction-observable/1"
AFFINE_RESULT = "scicert-finite-affine-reduction-result/1"
AFFINE_INTENDED_USE = "scicert-finite-affine-intended-use/1"
AFFINE_USE_RESULT = "scicert-finite-affine-intended-use-result/1"
_AFFINE_REDUCTION_KIND = "finite_affine_term_reduction"
_AFFINE_USE_KIND = "finite_affine_intended_use"
_USE_ROLES = ("intended_use", "structural_reference")
_COORDINATE_ID = re.compile(r"[A-Za-z][A-Za-z0-9_-]{0,63}")
_AFFINE_ASSUMPTIONS = b"Use shared dimensionless input coordinates on the exact finite box. Compare affine outputs in the same declared frame and output dimension.\n"
_CONTEXT_ROLES = ("source_model", "target_model", "observable_map", "regime", "assumptions")
_REGULATED_CONTEXT = {
    "source_model": b"Normalized scalar response r(epsilon,N)=epsilon*N/(1+epsilon*N).\n",
    "observable_map": b"Read the dimensionless scalar response itself.\n",
    "regime": b"Finite pairs have epsilon>0 and N>=0. Limiting filters are epsilon down to 0 on positive reals and N to +infinity.\n",
    "assumptions": b"Exact analytic profile. No truncated expansion or external remainder.\n",
}
_ORDERS = {
    "regulator_then_cutoff": ("0/1", b"Actual inner removal of epsilon followed by outer increase of cutoff N.\n"),
    "cutoff_then_regulator": ("1/1", b"Actual inner increase of cutoff N followed by outer removal of epsilon.\n"),
}


def _relation_documents(request_raw, packet_raw, adopted_digest, attachments, budget, prefix):
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), f"{prefix}_ATTACHMENTS")
    limits = budget.limits
    used_bytes = len(request_raw) + len(packet_raw)
    require(used_bytes <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, f"{prefix}_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {"format", "declaration"}, f"{prefix}_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "declaration", "report"}, f"{prefix}_PACKET")
    require(request["format"] == REQUEST and packet["format"] == PACKET, f"{prefix}_FORMAT")
    declaration = _fields(request["declaration"], {
        *_CONTEXT_ROLES, "relation", "authority", "truncation", "correlated_remainder",
    }, f"{prefix}_DECLARATION")
    require(canonical(packet["declaration"], limits) == canonical(declaration, limits), f"{prefix}_DECLARATION_BINDING")
    return declaration, packet["report"], used_bytes


def _original_indices(indices, attachments, budget, used_bytes, prefix, *, retained=None):
    originals = {}
    for role, value in indices.items():
        index = _fields(value, {"bytes", "sha256"}, f"{prefix}_INDEX")
        digest = index["sha256"]
        require(type(digest) is str and type(index["bytes"]) is int and index["bytes"] > 0,
                f"{prefix}_INDEX", role)
        raw = attachments.get(digest)
        require(type(raw) is bytes and len(raw) == index["bytes"], f"{prefix}_ORIGINAL", role)
        used_bytes += len(raw)
        require(used_bytes <= budget.limits.bytes, "BYTE_LIMIT")
        budget.tick()
        require(raw_digest(raw) == digest, f"{prefix}_ORIGINAL", role)
        originals[role] = index
        if retained is not None:
            retained[role] = raw
    return originals


def _relation_indices(declaration, attachments, budget, used_bytes, prefix):
    return _original_indices({role: declaration[role] for role in _CONTEXT_ROLES},
                             attachments, budget, used_bytes, prefix)


def _regulated_answer(relation, authority, budget):
    require(type(relation) is dict, "MODEL_RELATION_KIND")
    kind = relation.get("kind")
    if kind == "finite":
        _fields(relation, {"kind", "regulator", "cutoff"}, "MODEL_RELATION_FINITE_FIELDS")
        require(authority == "exact_evaluation", "MODEL_RELATION_AUTHORITY")
        bits = min(256, budget.limits.input_integer_bits)
        regulator, cutoff = (rational(relation[key], bits) for key in ("regulator", "cutoff"))
        require(regulator > 0 and cutoff >= 0, "MODEL_RELATION_REGIME")
        product = budget.fraction(regulator * cutoff)
        value = budget.fraction(product / (1 + product))
        require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits, "MODEL_RELATION_REPORT_LIMIT")
        target = f"Exact finite scalar response at epsilon={regulator} and N={cutoff}.\n".encode("ascii")
        return {"kind": "finite", "value": format_q(value)}, target

    require(kind == "iterated_limit", "MODEL_RELATION_KIND")
    _fields(relation, {"kind", "order"}, "MODEL_RELATION_LIMIT_FIELDS")
    require(authority == "analytic_limit", "MODEL_RELATION_AUTHORITY")
    order = relation["order"]
    require(type(order) is str and order in _ORDERS, "MODEL_RELATION_LIMIT_ORDER")
    value, target = _ORDERS[order]
    return {"kind": "iterated_limit", "value": value}, target


def verify_regulated_model_relation(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                                    attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Bind exact original model, scope and ordered target before checking its report."""
    budget = Budget(limits)
    declaration, report, used_bytes = _relation_documents(
        request_raw, packet_raw, adopted_digest, attachments, budget, "MODEL_RELATION",
    )
    require(declaration["truncation"] == "not_applicable" and declaration["correlated_remainder"] == "not_applicable",
            "MODEL_RELATION_ERROR_SCOPE")
    expected, target = _regulated_answer(declaration["relation"], declaration["authority"], budget)
    originals = _relation_indices(declaration, attachments, budget, used_bytes, "MODEL_RELATION")
    for role, raw in {**_REGULATED_CONTEXT, "target_model": target}.items():
        require(attachments[originals[role]["sha256"]] == raw, "MODEL_RELATION_CONTEXT_SEMANTICS", role)
    require(report == expected, "MODEL_RELATION_REPORT_MISMATCH")
    return {
        "format": RESULT,
        "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "originals": originals,
        "relation": declaration["relation"],
        "authority": declaration["authority"],
        "report": expected,
        "native_kernel_checked": False,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }


def _coordinate_order(value, code):
    require(type(value) is list and 0 < len(value) <= 16
            and all(type(name) is str and _COORDINATE_ID.fullmatch(name) for name in value)
            and len(set(value)) == len(value), code)
    return value


def _exact_row(value, size, bits, code):
    require(type(value) is list and len(value) == size, code)
    return tuple(rational(entry, bits) for entry in value)


def _box_image(row, bounds, budget):
    # A single choice of coordinates is shared by every output. Project a
    # linear observable before taking its box image.
    pairs = [tuple(sorted(budget.fraction(coefficient * endpoint) for endpoint in interval))
             for coefficient, interval in zip(row, bounds, strict=True)]
    return tuple(budget.fraction(sum(values, Fraction(0))) for values in zip(*pairs, strict=True))


def _read_affine_box(document, frame, coordinates, bits, code):
    require(document["frame"] == frame and document["coordinates"] == coordinates
            and type(document["bounds"]) is list and len(document["bounds"]) == len(coordinates), code)
    bounds = [_exact_row(interval, 2, bits, code) for interval in document["bounds"]]
    require(all(lower <= upper for lower, upper in bounds), code)
    return bounds


def _affine_rows(model, outputs, coordinates, bits, code):
    require(type(model["rows"]) is list and len(model["rows"]) == len(outputs), code)
    rows = [_fields(value, {"offset", "coefficients"}, code) for value in model["rows"]]
    return [
        (rational(row["offset"], bits), *_exact_row(row["coefficients"], len(coordinates), bits, code))
        for row in rows
    ]


def _project_rows(rows, weights, budget):
    return tuple(budget.fraction(sum(
        (budget.fraction(weight * coefficient) for weight, coefficient in zip(weights, column, strict=True)),
        Fraction(0),
    )) for column in zip(*rows, strict=True))


def _use_enclosure(affine, bounds, budget):
    offset, *coefficients = affine
    interval = tuple(budget.fraction(offset + value) for value in _box_image(coefficients, bounds, budget))
    return {
        "offset": format_q(offset), "coefficients": list(map(format_q, coefficients)),
        "interval": list(map(format_q, interval)),
    }, max(map(abs, interval))


def verify_affine_model_reduction(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                                  attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Check a term-erased affine model and any independently selected use domain."""
    budget = Budget(limits)
    code = "AFFINE_MODEL_REDUCTION"
    declaration, report, used_bytes = _relation_documents(
        request_raw, packet_raw, adopted_digest, attachments, budget, code,
    )
    require(declaration["authority"] == "exact_finite_reduction"
            and declaration["truncation"] == "selected_affine_terms"
            and declaration["correlated_remainder"] == "shared_affine_coordinates", code + "_SCOPE")
    require(type(declaration["relation"]) is dict, code + "_RELATION")
    intended = declaration["relation"].get("kind") == _AFFINE_USE_KIND
    relation_fields = {"kind", "omitted_coordinates", "maximum_observable_error"}
    if intended:
        relation_fields.update((*_USE_ROLES, "maximum_intended_use_error"))
    relation = _fields(declaration["relation"], relation_fields, code + "_RELATION")
    require(relation["kind"] in (_AFFINE_REDUCTION_KIND, _AFFINE_USE_KIND), code + "_RELATION")
    indices = {role: declaration[role] for role in _CONTEXT_ROLES}
    if intended:
        indices.update({role: relation[role] for role in _USE_ROLES})
    retained = {}
    context = _original_indices(indices, attachments, budget, used_bytes, code, retained=retained)
    require(retained["assumptions"] == _AFFINE_ASSUMPTIONS, code + "_ASSUMPTIONS")

    def original(role, fields, kind):
        data = _fields(decode(retained[role], budget.limits), fields, code + "_ORIGINAL")
        require(data["format"] == kind, code + "_ORIGINAL", role)
        return data

    model_fields = {"format", "frame", "coordinates", "outputs", "output_dimension", "rows"}
    reduced = original("source_model", model_fields, AFFINE_MODEL)
    target = original("target_model", model_fields, AFFINE_MODEL)
    frame = target["frame"]
    require(type(frame) is str and _COORDINATE_ID.fullmatch(frame), code + "_FRAME")
    coordinates = _coordinate_order(target["coordinates"], code + "_COORDINATES")
    outputs = _coordinate_order(target["outputs"], code + "_OUTPUTS")
    output_unit = unit_type(target["output_dimension"])

    def require_matching_model(model, error):
        require(all(model[field] == target[field] for field in ("frame", "coordinates", "outputs"))
                and unit_type(model["output_dimension"]) == output_unit, error)

    require_matching_model(reduced, code + "_MODEL_BINDING")
    omitted = _coordinate_order(relation["omitted_coordinates"], code + "_OMISSION")
    require(set(omitted) <= set(coordinates), code + "_OMISSION")
    bits = min(256, budget.limits.input_integer_bits)
    tolerance = rational(relation["maximum_observable_error"], bits)
    require(tolerance >= 0, code + "_ACCURACY")

    regime = original("regime", {"format", "frame", "coordinates", "bounds"}, AFFINE_REGIME)
    bounds = _read_affine_box(regime, frame, coordinates, bits, code + "_REGIME")
    observable = original("observable_map", {"format", "frame", "outputs", "weights"}, AFFINE_OBSERVABLE)
    require(observable["frame"] == frame and observable["outputs"] == outputs, code + "_OBSERVABLE")
    weights = _exact_row(observable["weights"], len(outputs), bits, code + "_OBSERVABLE")
    require(any(weights), code + "_OBSERVABLE")

    target_rows, reduced_rows = (
        _affine_rows(model, outputs, coordinates, bits, code + "_ROWS") for model in (target, reduced)
    )
    differences = []
    for (target_offset, *original_row), (reduced_offset, *lowered_row) in zip(
        target_rows, reduced_rows, strict=True
    ):
        require(target_offset == reduced_offset
                and lowered_row == [Fraction(0) if name in omitted else value
                                    for name, value in zip(coordinates, original_row, strict=True)], code + "_OMISSION")
        differences.append(tuple(budget.fraction(a - b) for a, b in zip(original_row, lowered_row, strict=True)))
    require(all(any(column) for name, column in zip(coordinates, zip(*differences, strict=True), strict=True)
                if name in omitted), code + "_OMISSION")

    projection = _project_rows(differences, weights, budget)
    interval = _box_image(projection, bounds, budget)
    require(max(map(abs, interval)) <= tolerance, code + "_ACCURACY")
    expected = {
        "kind": relation["kind"],
        "coordinate_order": coordinates,
        "output_order": outputs,
        "output_dimension": list(output_unit),
        "shared_remainder_coefficients": [list(map(format_q, row)) for row in differences],
        "component_intervals": [list(map(format_q, _box_image(row, bounds, budget))) for row in differences],
        "observable_coefficients": list(map(format_q, projection)),
        "observable_interval": list(map(format_q, interval)),
    }
    if intended:
        use = original("intended_use", {"format", "frame", "coordinates", "bounds", "purpose"}, AFFINE_INTENDED_USE)
        purpose = use["purpose"]
        require(type(purpose) is str and _COORDINATE_ID.fullmatch(purpose), code + "_INTENDED_USE")
        use_bounds = _read_affine_box(use, frame, coordinates, bits, code + "_INTENDED_USE")
        require(all(lower <= use_lower <= use_upper <= upper
                    for (lower, upper), (use_lower, use_upper) in zip(bounds, use_bounds, strict=True)),
                code + "_OUT_OF_DOMAIN")
        reference = original("structural_reference", model_fields, AFFINE_MODEL)
        require_matching_model(reference, code + "_STRUCTURAL_REFERENCE")
        reference_rows = _affine_rows(reference, outputs, coordinates, bits, code + "_STRUCTURAL_REFERENCE")
        discrepancy_rows = [
            tuple(budget.fraction(a - b) for a, b in zip(reference_row, target_row, strict=True))
            for reference_row, target_row in zip(reference_rows, target_rows, strict=True)
        ]
        structural = _project_rows(discrepancy_rows, weights, budget)
        reduction = (Fraction(0), *projection)
        # Both claims depend on the same original coordinates. Add them before
        # taking the image so opposite terms from one input can cancel exactly.
        combined = tuple(budget.fraction(a + b) for a, b in zip(reduction, structural, strict=True))
        reduction_report, _ = _use_enclosure(reduction, use_bounds, budget)
        structural_report, _ = _use_enclosure(structural, use_bounds, budget)
        combined_report, radius = _use_enclosure(combined, use_bounds, budget)
        cap = rational(relation["maximum_intended_use_error"], bits)
        require(radius <= cap, code + "_INTENDED_USE_ACCURACY")
        expected["intended_use"] = {
            "purpose": purpose,
            "bounds": [list(map(format_q, interval)) for interval in use_bounds],
            "reduction_error": reduction_report,
            "structural_discrepancy": structural_report,
            "combined_error": combined_report,
            "maximum_absolute_error": format_q(radius),
        }
    require(canonical(report, budget.limits) == canonical(expected, budget.limits), code + "_REPORT_MISMATCH")
    return {
        "format": AFFINE_USE_RESULT if intended else AFFINE_RESULT, "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest, "packet_digest": raw_digest(packet_raw),
        "originals": context, "relation": relation, "authority": declaration["authority"], "report": expected,
        "native_kernel_checked": False, "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
