"""Exact scoped Lorentz transport in normalized flat 1+1 and 3+1 coordinates."""

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.temporal_frames import proper_time_model
from .dynamics_certificates import _fields
from .rational import format_q, rational


REQUEST = "scicert-relativity-conformance-fixture/1"
PACKET = "scicert-relativity-conformance-report/1"
RESULT = "scicert-relativistic-frame-result/1"
GRAPH_REQUEST = "scicert-relativity-causal-graph/1"
GRAPH_PACKET = "scicert-relativity-causal-graph-report/1"
GRAPH_RESULT = "scicert-relativistic-causal-graph-result/1"
_LEGACY_REFERENCE = "flat-1+1-c-equals-1"
_COORDINATE_ROLES = {
    _LEGACY_REFERENCE: ("coordinate-time", "position"),
    "flat-3+1-c-equals-1": ("coordinate-time", "position-x", "position-y", "position-z"),
}


def _vector(value, size, budget, code):
    require(type(value) is list and len(value) == size, code)
    bits = min(256, budget.limits.input_integer_bits)
    return tuple(rational(item, bits) for item in value)


def _matrix(value, size, budget, code):
    require(type(value) is list and len(value) == size, code)
    return tuple(_vector(row, size, budget, code) for row in value)


def _dot(left, right, budget):
    return budget.fraction(sum(a * b for a, b in zip(left, right, strict=True)))


def _transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def _multiply(left, right, budget):
    columns = _transpose(right)
    return tuple(tuple(_dot(row, col, budget) for col in columns) for row in left)


def _apply(matrix, vector, budget):
    return tuple(_dot(row, vector, budget) for row in matrix)


def _lower(vector):
    return (-vector[0], *vector[1:])


def _determinant(matrix):
    if len(matrix) == 2:
        (a, b), (c, d) = matrix
        return a * d - b * c
    determinant = 0
    for column, coefficient in enumerate(matrix[0]):
        minor = tuple(row[:column] + row[column + 1:] for row in matrix[1:])
        determinant += (-1)**column * coefficient * _determinant(minor)
    return determinant


def _vector_report(vector):
    return [format_q(value) for value in vector]


def _name(value, code):
    require(type(value) is str and 0 < len(value) <= 128 and value == value.strip(), code)
    return value


def _adopted_transform(request, budget, *, graph):
    reference = request["reference"]
    require(type(reference) is str and reference in _COORDINATE_ROLES
            and (graph or reference == _LEGACY_REFERENCE), "RELATIVITY_METRIC")
    roles = _COORDINATE_ROLES[reference]
    size = len(roles)
    metric = _matrix(request["metric"], size, budget, "RELATIVITY_METRIC")
    expected_metric = tuple(
        _lower(tuple(int(row == column) for column in range(size)))
        for row in range(size)
    )
    require(metric == expected_metric, "RELATIVITY_METRIC")
    adopted = _fields(request["adopted_transform"], {
        "source_frame", "source_chart", "destination_frame", "destination_chart",
        "coordinate_roles", "matrix", "time_orientation",
    }, "RELATIVITY_TRANSFORM")
    source_chart = _name(adopted["source_chart"], "RELATIVITY_CHARTS")
    destination_chart = _name(adopted["destination_chart"], "RELATIVITY_CHARTS")
    require(adopted["source_frame"] == "A" and adopted["destination_frame"] == "B"
            and source_chart != destination_chart
            and adopted["coordinate_roles"] == list(roles), "RELATIVITY_CHARTS")
    transform = _matrix(adopted["matrix"], size, budget, "RELATIVITY_TRANSFORM")
    require(_multiply(_multiply(_transpose(transform), metric, budget), transform, budget) == metric
            and budget.fraction(_determinant(transform)) == 1, "RELATIVITY_PROPER_ISOMETRY")
    require(adopted["time_orientation"] == "future" and transform[0][0] > 0, "REFUSE_TIME_REVERSAL")
    return adopted, transform


def _causal_relation(vector, interval):
    if interval > 0:
        return "spacelike"
    if not any(vector):
        return "coincident"
    direction = "future" if vector[0] > 0 else "past"
    return f"{direction}-{'timelike' if interval < 0 else 'null'}"


def _pair_report(source, destination, budget):
    interval = _dot(source, _lower(source), budget)
    causal = _causal_relation(source, interval)
    require(_dot(destination, _lower(destination), budget) == interval
            and _causal_relation(destination, interval) == causal, "RELATIVITY_CAUSAL_TRANSPORT")
    return {
        "delta_A": _vector_report(source), "delta_B": _vector_report(destination),
        "interval": format_q(interval), "causal_relation": causal,
        "coordinate_order_reverses": source[0] * destination[0] < 0,
    }


def _event_reports(pairs, transform, budget):
    require(type(pairs) is list and 0 < len(pairs) <= 32, "RELATIVITY_EVENT_ROSTER")
    events = {}
    for raw in pairs:
        pair = _fields(raw, {"id", "delta_A"}, "RELATIVITY_EVENT_PAIR")
        name = _name(pair["id"], "RELATIVITY_EVENT_PAIR")
        require(name not in events, "RELATIVITY_EVENT_ROSTER")
        source = _vector(pair["delta_A"], len(transform), budget, "RELATIVITY_EVENT_PAIR")
        events[name] = _pair_report(source, _apply(transform, source, budget), budget)
    return events


def _graph_reports(originals, pairs, transform, budget):
    require(type(originals) is dict and 0 < len(originals) <= 64, "RELATIVITY_EVENT_ROSTER")
    require(type(pairs) is list and 0 < len(pairs) <= 32, "RELATIVITY_EVENT_ROSTER")
    size = len(transform)
    source = {
        _name(name, "RELATIVITY_EVENT_NAME"): _vector(value, size, budget, "RELATIVITY_EVENT_COORDINATE")
        for name, value in originals.items()
    }
    destination = {name: _apply(transform, coordinate, budget) for name, coordinate in source.items()}
    reports = {}
    for raw in pairs:
        pair = _fields(raw, {"id", "first", "second", "causal_relation"}, "RELATIVITY_EVENT_PAIR")
        name = _name(pair["id"], "RELATIVITY_EVENT_PAIR")
        first, second = (_name(pair[key], "RELATIVITY_EVENT_ENDPOINT") for key in ("first", "second"))
        require(name not in reports, "RELATIVITY_EVENT_ROSTER")
        require(first in source and second in source, "RELATIVITY_EVENT_ENDPOINT", name)
        delta_a, delta_b = (
            tuple(budget.fraction(b - a) for a, b in zip(chart[first], chart[second], strict=True))
            for chart in (source, destination)
        )
        report = _pair_report(delta_a, delta_b, budget)
        require(pair["causal_relation"] == report["causal_relation"], "RELATIVITY_DECLARED_RELATION", name)
        reports[name] = {"first": first, "second": second, **report}
    return reports, {
        name: {"A": _vector_report(coordinate), "B": _vector_report(destination[name])}
        for name, coordinate in source.items()
    }


def _proper_time(raw, adopted, events):
    clock = proper_time_model(raw)
    event = events.get(clock.worldline)
    require(event is not None and clock.observer_frame == adopted["destination_frame"]
            and clock.chart == adopted["destination_chart"]
            and clock.causal_relation == event["causal_relation"] == "future-timelike"
            and all(component == "0/1" for component in event["delta_B"][1:]), "RELATIVITY_INERTIAL_REST_CLOCK")
    return {**clock.to_dict(), "elapsed": event["delta_B"][0]}


def _stress_energy(request, transform, budget):
    size = len(transform)
    tensor = _matrix(request["stress_energy_A"], size, budget, "RELATIVITY_STRESS_ENERGY")
    require(tensor == _transpose(tensor), "RELATIVITY_STRESS_ENERGY")
    transported = _multiply(_multiply(transform, tensor, budget), _transpose(transform), budget)
    observers = request["observer_velocities_A"]
    require(type(observers) is dict and 0 < len(observers) <= 16, "RELATIVITY_OBSERVER_ROSTER")
    energies = {}
    for name, raw in observers.items():
        _name(name, "RELATIVITY_OBSERVER_ROSTER")
        source = _vector(raw, size, budget, "RELATIVITY_OBSERVER_VELOCITY")
        require(source[0] > 0 and _dot(source, _lower(source), budget) == -1,
                "RELATIVITY_OBSERVER_VELOCITY", name)
        destination = _apply(transform, source, budget)
        source_covector, destination_covector = _lower(source), _lower(destination)
        source_energy = _dot(source_covector, _apply(tensor, source_covector, budget), budget)
        destination_energy = _dot(destination_covector, _apply(transported, destination_covector, budget), budget)
        require(source_energy == destination_energy, "RELATIVITY_OBSERVER_TRANSPORT", name)
        energies[name] = format_q(source_energy)
    return [_vector_report(row) for row in transported], energies


def verify_relativistic_frame(request_raw: bytes, packet_raw: bytes, *,
                             adopted_digest: str, limits: Limits | None = None) -> dict:
    """Check original event, tensor and observer transport in the selected charts."""
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    budget = Budget(limits)
    limits = budget.limits
    require(len(request_raw) + len(packet_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "RELATIVITY_REQUEST_PIN")
    request = decode(request_raw, limits)
    graph = type(request) is dict and request.get("format") == GRAPH_REQUEST
    fields = {
        "format", "reference", "metric", "adopted_transform", "pairs", "proper_time",
        "stress_energy_A", "observer_velocities_A",
    }
    if graph:
        fields.add("event_coordinates_A")
    request = _fields(request, fields, "RELATIVITY_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "report"}, "RELATIVITY_PACKET")
    request_format, packet_format = (GRAPH_REQUEST, GRAPH_PACKET) if graph else (REQUEST, PACKET)
    require(request["format"] == request_format and packet["format"] == packet_format, "RELATIVITY_FORMAT")
    require(packet["request_digest"] == adopted_digest, "RELATIVITY_PACKET_BINDING")
    adopted, transform = _adopted_transform(request, budget, graph=graph)
    if graph:
        events, coordinates = _graph_reports(request["event_coordinates_A"], request["pairs"], transform, budget)
    else:
        events = _event_reports(request["pairs"], transform, budget)
    tensor, energies = _stress_energy(request, transform, budget)
    clock = request["proper_time"]
    proper_time = None if graph and clock is None else _proper_time(clock, adopted, events)
    expected = {
        "source_chart": adopted["source_chart"], "destination_chart": adopted["destination_chart"],
        "events": events, "proper_time": proper_time,
        "stress_energy_B": tensor, "observer_energies_in_either_chart": energies,
    }
    if graph:
        expected["event_coordinates"] = coordinates
    reported = _fields(packet["report"], set(expected), "RELATIVITY_REPORT")
    require(type(reported["events"]) is dict, "RELATIVITY_REPORT")
    for name, event in events.items():
        claim = reported["events"].get(name)
        if event["causal_relation"] == "spacelike" and type(claim) is dict:
            require("order_in_all_charts" not in claim, "REFUSE_GLOBAL_SPACELIKE_ORDER", name)
    require(reported["stress_energy_B"] == tensor, "REFUSE_COMPONENT_SUBSTITUTION")
    require(canonical(reported, limits) == canonical(expected, limits), "RELATIVITY_REPORT_MISMATCH")
    return {
        "format": GRAPH_RESULT if graph else RESULT, "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest, "packet_digest": raw_digest(packet_raw),
        "report": expected, "native_kernel_checked": False, "empirical_qualification_established": False,
    }
