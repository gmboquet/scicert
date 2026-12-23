"""Reconstruct finite model targets and check an adopted map on their actual states."""

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "scicert-finite-target-map-request/1"
BOUNDED_REQUEST = "scicert-finite-target-map-request/2"
TARGET = "scicert-finite-target/1"
STATE = "scicert-finite-target-state/1"
PREDICATE = "scicert-finite-target-predicate/1"
PROJECTION = "scicert-finite-target-projection/1"
MAP = "scicert-finite-target-map/1"
BOUNDED_MAP = "scicert-finite-target-map/2"
DISCREPANCY = "scicert-finite-target-map-discrepancy/1"
BOUNDED_RESULT = "scicert-finite-target-map-result/2"
RESULT = "scicert-finite-target-map-result/1"
_PREFIX = "FINITE_TARGET_MAP"


@dataclass(frozen=True)
class FiniteState:
    value: Fraction
    output: Fraction


def _bounded_list(value, budget, code):
    require(type(value) is list and len(value) <= budget.limits.objects, code)
    return value


def _number(value, budget):
    return budget.fraction(rational(value, budget.limits.input_integer_bits))


def _affine(value, budget, code):
    fields(value, ("scale", "offset"), code)
    return _number(value["scale"], budget), _number(value["offset"], budget)


def _apply(affine, value, budget):
    scale, offset = affine
    return budget.fraction(budget.fraction(scale * value) + offset)


def read_finite_predicate(value, budget):
    """Decode a selected predicate over the original finite state values."""
    code = _PREFIX + "_PREDICATE"
    fields(value, ("format", "kind", "parameters"), code)
    require(value["format"] == PREDICATE and value["kind"] in ("included", "interval"), code)
    parameters = value["parameters"]
    if value["kind"] == "included":
        allowed = {_number(item, budget) for item in _bounded_list(parameters, budget, code)}
        require(len(allowed) == len(parameters), code)
        return allowed.__contains__
    fields(parameters, ("lower", "upper"), code)
    lower, upper = (_number(parameters[key], budget) for key in ("lower", "upper"))
    require(lower <= upper, code)
    return lambda point: lower <= point <= upper


def read_finite_target(ref, original, budget):
    """Return the original coordinate and the reconstructed admitted states."""
    code = _PREFIX + "_TARGET"
    _, raw = original(ref)
    model = fields(decode(raw, budget.limits), ("format", "coordinate", "states", "assumptions", "output"), code)
    require(model["format"] == TARGET, code)
    coordinate, _ = original(model["coordinate"])
    assumption_refs = _bounded_list(model["assumptions"], budget, code)
    predicates = []
    checked_assumptions = set()
    for premise in assumption_refs:
        pin, raw = original(premise)
        require(pin not in checked_assumptions, _PREFIX + "_PREDICATE")
        checked_assumptions.add(pin)
        predicates.append(read_finite_predicate(decode(raw, budget.limits), budget))
    _, raw = original(model["output"])
    projection = fields(decode(raw, budget.limits), ("format", "affine"), code)
    require(projection["format"] == PROJECTION, code)
    output = _affine(projection["affine"], budget, code)
    seen, admitted = set(), {}
    for state_ref in _bounded_list(model["states"], budget, code):
        pin, raw = original(state_ref)
        state = fields(decode(raw, budget.limits), ("format", "value"), _PREFIX + "_STATE")
        require(state["format"] == STATE and pin not in seen, _PREFIX + "_STATE")
        seen.add(pin)
        point = _number(state["value"], budget)
        budget.tick(len(predicates))
        if all(holds(point) for holds in predicates):
            admitted[pin] = FiniteState(point, _apply(output, point, budget))
    return coordinate, admitted


def _state_images(rows, source, destination, output, original, budget):
    code = _PREFIX + "_STATE_IMAGE"
    images = {}
    for row in _bounded_list(rows, budget, code):
        fields(row, ("source", "destination"), code)
        before, _ = original(row["source"])
        after, _ = original(row["destination"])
        require(before in source and before not in images and after in destination, code)
        require(_apply(output, source[before].output, budget) == destination[after].output, _PREFIX + "_OUTPUT_IMAGE")
        images[before] = after
    require(images.keys() == source.keys(), code)
    return images


def _discrepancy(mapping, coordinate, original, budget):
    code = _PREFIX + "_DISCREPANCY"
    pin, raw = original(mapping["discrepancy"])
    discrepancy = fields(
        decode(raw, budget.limits), ("format", "source", "destination", "output_map", "coordinate", "basis", "bound"),
        code,
    )
    require(discrepancy["format"] == DISCREPANCY, code)
    for field in ("source", "destination", "output_map"):
        require(canonical(discrepancy[field], budget.limits) == canonical(mapping[field], budget.limits), code)
    bound_coordinate, _ = original(discrepancy["coordinate"])
    basis, _ = original(discrepancy["basis"])
    require(bound_coordinate == coordinate
            and basis not in {pin, coordinate, mapping["source"]["sha256"], mapping["destination"]["sha256"]}, code)
    radius = _number(discrepancy["bound"], budget)
    require(radius >= 0, code)
    return pin, basis, radius


def _bounded_relation(mapping, output, source, destination, discrepancy, original, budget):
    code = _PREFIX + "_STATE_RELATION"
    relation, sources, destinations = {}, set(), set()
    predicted = {pin: _apply(output, state.output, budget) for pin, state in source.items()}
    for row in _bounded_list(mapping["state_map"], budget, code):
        fields(row, ("source", "destination"), code)
        before, _ = original(row["source"])
        after, _ = original(row["destination"])
        pair = (before, after)
        require(before in source and after in destination and pair not in relation, code)
        residual = budget.fraction(abs(predicted[before] - destination[after].output))
        require(residual <= discrepancy, _PREFIX + "_DISCREPANCY_EXCEEDED")
        relation[pair] = residual
        sources.add(before)
        destinations.add(after)
    require(sources == source.keys() and destinations == destination.keys(), _PREFIX + "_RELATION_COVERAGE")
    return relation, predicted


def _check_bounded_transport(selection, mapping, identity, coordinate, source, destination, output, original, budget):
    code = _PREFIX + "_SOURCE_ERROR"
    selected = _number(selection["selected"], budget)
    estimate = _number(selection["source_estimate"], budget)
    source_error = _number(selection["source_error"], budget)
    require(source_error >= 0 and all(
        budget.fraction(abs(estimate - state.output)) <= source_error for state in source.values()
    ), code)
    proof, basis, discrepancy = _discrepancy(mapping, coordinate, original, budget)
    relation, predicted = _bounded_relation(mapping, output, source, destination, discrepancy, original, budget)
    selected_rows = [(before, after) for before, after in relation if source[before].output == selected]
    require(selected_rows, _PREFIX + "_MEMBER")
    scale, offset = output
    destination_estimate = _apply(output, estimate, budget)
    destination_error = budget.fraction(budget.fraction(abs(scale) * source_error) + discrepancy)

    return {
        "format": BOUNDED_RESULT, "status": "LOCAL_BOUNDED_FINITE_TARGET_TRANSPORT_CHECKED",
        **identity, "coordinate_sha256": coordinate, "authority": "model-conditional",
        "source_values": [format_q(value) for value in sorted({state.output for state in source.values()})],
        "destination_values": [format_q(value) for value in sorted({state.output for state in destination.values()})],
        "source_estimate": format_q(estimate), "source_absolute_error": format_q(source_error),
        "destination_estimate": format_q(destination_estimate), "destination_absolute_error": format_q(destination_error),
        "affine": {"scale": format_q(scale), "offset": format_q(offset)},
        "discrepancy": {"record_sha256": proof, "basis_sha256": basis, "declared_bound": format_q(discrepancy),
                        "maximum_checked": format_q(max(relation.values()))},
        "state_relation": [
            {"source_state_sha256": before, "source_value": format_q(source[before].output),
             "destination_state_sha256": after, "destination_value": format_q(destination[after].output),
             "affine_image": format_q(predicted[before]), "absolute_discrepancy": format_q(residual)}
            for (before, after), residual in relation.items()
        ],
        "selected_source_value": format_q(selected),
        "selected_membership": [
            {"source_state_sha256": before, "destination_state_sha256": after}
            for before, after in selected_rows
        ],
        "open_obligations": ["physical-correspondence", "causal-identification", "native-formal-admission"],
        "native_kernel_checked": False, "production_admitted": False,
    }


def verify_finite_target_map(request, *, adopted_digest, attachments, restricted=(), budget=None):
    """Check exact images or a discrepancy-bounded relation of original finite states."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_SELECTION"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    request_pin = raw_digest(request)
    blocked = frozenset(restricted)
    require(request_pin == adopted_digest and request_pin not in blocked, code)
    selection = decode(request, limits)
    require(type(selection) is dict and selection.get("format") in (REQUEST, BOUNDED_REQUEST), code)
    bounded = selection["format"] == BOUNDED_REQUEST
    error_fields = ("source_estimate", "source_error") if bounded else ()
    fields(selection, ("format", "source", "destination", "mapping", "selected", *error_fields), code)
    read = original_reader(attachments.__getitem__, blocked | {request_pin}, prefix=_PREFIX)

    def original(ref):
        identity = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return identity, read(identity, ref["bytes"])

    map_pin, raw = original(selection["mapping"])
    code = _PREFIX + "_MAP"
    extra = ("discrepancy",) if bounded else ()
    mapping = fields(decode(raw, limits),
                     ("format", "source", "destination", "claim", "state_map", "output_map", *extra), code)
    require(mapping["format"] == (BOUNDED_MAP if bounded else MAP), code)
    for endpoint in ("source", "destination"):
        require(canonical(mapping[endpoint], limits) == canonical(selection[endpoint], limits), code)
    claim = mapping["claim"]
    claims = ("model-conditional",) if bounded else ("model-conditional", "invariant")
    require(claim in claims, _PREFIX + "_AUTHORITY")
    output = _affine(mapping["output_map"], budget, code)

    source_coordinate, source = read_finite_target(selection["source"], original, budget)
    destination_coordinate, destination = read_finite_target(selection["destination"], original, budget)
    require(source and destination, _PREFIX + "_EMPTY_TARGET")
    require(source_coordinate == destination_coordinate, _PREFIX + "_COORDINATE")
    identity = {"request_sha256": request_pin, "mapping_sha256": map_pin,
                "source_sha256": selection["source"]["sha256"], "destination_sha256": selection["destination"]["sha256"]}
    if bounded:
        result = _check_bounded_transport(
            selection, mapping, identity, source_coordinate, source, destination, output, original, budget,
        )
        canonical(result, limits)
        return result

    selected = _number(selection["selected"], budget)
    witness = next((pin for pin, state in source.items() if state.output == selected), None)
    require(witness is not None, _PREFIX + "_MEMBER")
    images = _state_images(mapping["state_map"], source, destination, output, original, budget)
    source_values = {state.output for state in source.values()}
    destination_values = {state.output for state in destination.values()}
    require(destination_values == {destination[pin].output for pin in images.values()},
            _PREFIX + "_COMPLETE_IMAGE")
    if claim == "invariant":
        require(all(source[pin].output == destination[after].output for pin, after in images.items()),
                _PREFIX + "_INVARIANCE")

    result = {
        "format": RESULT,
        "status": "LOCAL_FINITE_TARGET_MAP_CHECKED",
        **identity,
        "coordinate_sha256": source_coordinate,
        "claim": claim,
        "authority": "model-conditional",
        "source_values": [format_q(point) for point in sorted(source_values)],
        "destination_values": [format_q(point) for point in sorted(destination_values)],
        "membership": {
            "source_state_sha256": witness,
            "source_value": format_q(selected),
            "destination_state_sha256": images[witness],
            "destination_value": format_q(destination[images[witness]].output),
        },
        "native_kernel_checked": False,
        "production_admitted": False,
    }
    canonical(result, limits)
    return result
