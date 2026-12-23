"""Conservative stock histories driven by original moving-grid exchange weights."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _fields
from .multirate_coupling import _moving_box_exchange_schedule
from .rational import format_q, rational


MODEL = "scicert-moving-box-stock-model/1"
REQUEST = "scicert-moving-box-history-request/1"
REPORT = "scicert-moving-box-history-report/1"
RESULT = "scicert-moving-box-history-result/1"
_ZERO = (Fraction(0), Fraction(0))
_STOCK_FIELDS = {"left", "right"}
_DIRECTION_FIELDS = {"left_to_right", "right_to_left"}


def _original(store, pin, code, budget):
    _digest(pin, code)
    raw = store.get(pin)
    require(type(raw) is bytes and len(raw) <= budget.limits.bytes, code)
    require(raw_digest(raw) == pin, code)
    return raw


def _amount(raw, budget):
    return rational(raw, budget.limits.input_integer_bits)


def _nonnegative(raw, budget, code):
    value = _amount(raw, budget)
    require(value >= 0, code)
    return value


def _stock_pair(raw, budget, code):
    row = _fields(raw, _STOCK_FIELDS, code)
    return tuple(_nonnegative(row[key], budget, code) for key in ("left", "right"))


def _wire_pair(values):
    return {"left": format_q(values[0]), "right": format_q(values[1])}


def _select(request_raw, adopted_digest, attachments, budget, packet_size):
    require(type(request_raw) is bytes and isinstance(attachments, Mapping), "MOVING_BOX_HISTORY_INPUT")
    limits = budget.limits
    size = len(request_raw) + packet_size
    require(size <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "MOVING_BOX_HISTORY_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {"format", "geometry_request_digest", "model_digest", "target"},
                      "MOVING_BOX_HISTORY_REQUEST")
    require(request["format"] == REQUEST, "MOVING_BOX_HISTORY_REQUEST")
    model_raw = _original(attachments, request["model_digest"], "MOVING_BOX_STOCK_MODEL_PIN", budget)
    geometry_raw = _original(attachments, request["geometry_request_digest"], "MOVING_BOX_GEOMETRY_REQUEST_PIN", budget)
    require(size + len(model_raw) + len(geometry_raw) <= limits.bytes, "BYTE_LIMIT")
    geometry = decode(geometry_raw, limits)
    require(type(geometry) is dict, "MOVING_BOX_GEOMETRY_REQUEST")
    grids = [_original(attachments, geometry.get(key), "MOVING_BOX_GRID_PIN", budget)
             for key in ("source_grid", "destination_grid")]
    require(size + len(model_raw) + len(geometry_raw) + sum(map(len, grids)) <= limits.bytes, "BYTE_LIMIT")
    schedule = _moving_box_exchange_schedule(geometry_raw, request["geometry_request_digest"], attachments, budget)

    stages = schedule["exchange_schedule"]
    target = _fields(request["target"], {"time_s", "box", "maximum_absolute_error_kg"}, "MOVING_BOX_HISTORY_TARGET")
    require(target["time_s"] == stages[-1]["interval_s"][1]
            and type(target["box"]) is str and target["box"] in _STOCK_FIELDS, "MOVING_BOX_HISTORY_TARGET")
    tolerance = _nonnegative(target["maximum_absolute_error_kg"], budget, "MOVING_BOX_HISTORY_TARGET")

    model = _fields(decode(model_raw, limits), {
        "format", "opening_stocks_kg", "opening_error_radii_kg", "exchange_error_radius_kg", "events",
    }, "MOVING_BOX_STOCK_MODEL")
    require(model["format"] == MODEL, "MOVING_BOX_STOCK_MODEL")
    stocks = _stock_pair(model["opening_stocks_kg"], budget, "MOVING_BOX_OPENING_STOCK")
    radii = _stock_pair(model["opening_error_radii_kg"], budget, "MOVING_BOX_OPENING_ERROR")
    exchange_error = _nonnegative(model["exchange_error_radius_kg"], budget, "MOVING_BOX_EXCHANGE_ERROR")
    allowed_events = {row["interval_s"][1] for row in stages[:-1]}
    require(type(model["events"]) is list and len(model["events"]) <= len(allowed_events),
            "MOVING_BOX_EVENT_SCHEDULE")
    events = {}
    previous_event = _amount(stages[0]["interval_s"][0], budget)
    for item in model["events"]:
        row = _fields(item, {"time_s", "signed_left_to_right_kg", "error_radius_kg"}, "MOVING_BOX_EVENT_FIELDS")
        event_time = _amount(row["time_s"], budget)
        require(event_time > previous_event and row["time_s"] in allowed_events, "MOVING_BOX_EVENT_SCHEDULE")
        events[row["time_s"]] = (_amount(row["signed_left_to_right_kg"], budget),
                                 _nonnegative(row["error_radius_kg"], budget, "MOVING_BOX_EVENT_ERROR"))
        previous_event = event_time
    return request, schedule, stocks, radii, exchange_error, events, tolerance


def _advance(stocks, net, budget):
    return budget.fraction(stocks[0] - net), budget.fraction(stocks[1] + net)


def _fractions(geometry, budget):
    return tuple(_amount(geometry[key], budget) for key in ("left_to_right_fraction", "right_to_left_fraction"))


def _flows(stocks, fractions, budget):
    forward, reverse = fractions
    return budget.fraction(stocks[0] * forward), budget.fraction(stocks[1] * reverse)


def _wire_stage(geometry, flows, event, stocks):
    return {
        "interval_s": geometry["interval_s"],
        "directed_transfers_kg": {"left_to_right": format_q(flows[0]), "right_to_left": format_q(flows[1])},
        "event_left_to_right_kg": None if event is None else format_q(event),
        "closing_stocks_kg": _wire_pair(stocks),
    }


def produce_moving_box_history(request_raw: bytes, *, adopted_digest: str,
                               attachments: Mapping[str, bytes], limits: Limits | None = None) -> bytes:
    """Execute the selected finite two-box recurrence and serialize its realized history."""
    return _produce_moving_box_history(request_raw, adopted_digest, attachments, Budget(limits))


def _produce_moving_box_history(request_raw, adopted_digest, attachments, budget):
    _, schedule, stocks, _, _, events, _ = _select(request_raw, adopted_digest, attachments, budget, 0)
    stages = []
    for geometry in schedule["exchange_schedule"]:
        flows = _flows(stocks, _fractions(geometry, budget), budget)
        stocks = _advance(stocks, flows[0] - flows[1], budget)
        selected_event = events.get(geometry["interval_s"][1])
        event = None if selected_event is None else selected_event[0]
        if event is not None:
            stocks = _advance(stocks, event, budget)
        require(min(stocks) >= 0, "MOVING_BOX_NEGATIVE_STOCK")
        stage = _wire_stage(geometry, flows, event, stocks)
        _stock_pair(stage["closing_stocks_kg"], budget, "MOVING_BOX_CLOSING_STOCK")
        stages.append(stage)
    return canonical({"format": REPORT, "request_digest": adopted_digest, "stages": stages}, budget.limits)


def _channels_advance(channels, fractions, exchange_error, budget):
    propagated = {}
    for name, prior in channels.items():
        outgoing, incoming = _flows(prior, fractions, budget)
        error = exchange_error if name == "exchange" else 0
        left, right = _advance(prior, outgoing - incoming, budget)
        propagated[name] = budget.fraction(left + error), budget.fraction(right + error)
    return propagated


def _check_domain(stocks, channels):
    require(all(stock >= radius for stock, radius in zip(stocks, map(sum, zip(*channels.values())), strict=True)),
            "MOVING_BOX_STOCK_ENCLOSURE_DOMAIN")


def _check_stage(payload, geometry, stocks, exchange_error, selected_event, channels, budget):
    stage = _fields(payload, {"interval_s", "directed_transfers_kg", "event_left_to_right_kg", "closing_stocks_kg"},
                    "MOVING_BOX_HISTORY_STAGE")
    require(stage["interval_s"] == geometry["interval_s"], "MOVING_BOX_HISTORY_STAGE_CLOCK")
    transfers = _fields(stage["directed_transfers_kg"], _DIRECTION_FIELDS, "MOVING_BOX_DIRECTION_COVERAGE")
    actual = tuple(_nonnegative(transfers[role], budget, "MOVING_BOX_NEGATIVE_TRANSFER")
                   for role in ("left_to_right", "right_to_left"))
    fractions = _fractions(geometry, budget)
    expected = _flows(stocks, fractions, budget)
    require(all(amount <= stock for amount, stock in zip(actual, stocks, strict=True)), "MOVING_BOX_OVERDRAW")
    require(sum(abs(observed - reference) for observed, reference in zip(actual, expected, strict=True)) <= exchange_error,
            "MOVING_BOX_EXCHANGE_ERROR")
    stocks = _advance(stocks, actual[0] - actual[1], budget)
    channels = _channels_advance(channels, fractions, exchange_error, budget)
    _check_domain(stocks, channels)

    event = stage["event_left_to_right_kg"]
    require((event is None) == (selected_event is None), "MOVING_BOX_EVENT_COVERAGE")
    if selected_event is not None:
        actual_event = _amount(event, budget)
        expected_event, radius = selected_event
        require(abs(actual_event - expected_event) <= radius, "MOVING_BOX_EVENT_ERROR")
        stocks = _advance(stocks, actual_event, budget)
        channels["event"] = tuple(budget.fraction(error + radius) for error in channels["event"])
        _check_domain(stocks, channels)
    require(stocks == _stock_pair(stage["closing_stocks_kg"], budget, "MOVING_BOX_CLOSING_STOCK"),
            "MOVING_BOX_HISTORY_CONSERVATION")
    return stocks, channels


def verify_moving_box_history(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                              attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Check the realized finite history and bound the selected stock error across every stage."""
    return _verify_moving_box_history(request_raw, packet_raw, adopted_digest, attachments, Budget(limits))


def _verify_moving_box_history(request_raw, packet_raw, adopted_digest, attachments, budget):
    require(type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    request, schedule, stocks, opening_radii, exchange_error, events, tolerance = _select(
        request_raw, adopted_digest, attachments, budget, len(packet_raw),
    )
    packet = _fields(decode(packet_raw, budget.limits), {"format", "request_digest", "stages"}, "MOVING_BOX_HISTORY_REPORT")
    require(packet["format"] == REPORT and packet["request_digest"] == adopted_digest, "MOVING_BOX_HISTORY_REPORT_PIN")
    selected_stages = schedule["exchange_schedule"]
    stages = packet["stages"]
    require(type(stages) is list and len(stages) == len(selected_stages), "MOVING_BOX_HISTORY_STAGE_COVERAGE")
    channels = {"opening": opening_radii, "exchange": _ZERO, "event": _ZERO}
    _check_domain(stocks, channels)
    inventory = sum(stocks)
    trace = []
    for stage, geometry in zip(stages, selected_stages, strict=True):
        stocks, channels = _check_stage(stage, geometry, stocks, exchange_error,
                                        events.get(geometry["interval_s"][1]), channels, budget)
        trace.append({
            **stage,
            "geometry": geometry,
            "error_radii_kg": {key: _wire_pair(value) for key, value in channels.items()},
        })
    target = request["target"]
    index = ("left", "right").index(target["box"])
    center = stocks[index]
    radius = budget.fraction(sum(error[index] for error in channels.values()))
    return {
        "format": RESULT,
        "status": "CONDITIONAL_FINITE_STOCK_BOUND" if radius <= tolerance else "OPEN",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "model_digest": request["model_digest"],
        "geometry_schedule": schedule,
        "stages": trace,
        "constant_inventory_kg": format_q(inventory),
        "target": {**target, "value_kg": format_q(center), "bound_kg": format_q(radius),
                   "enclosure_kg": [format_q(center - radius), format_q(center + radius)]},
        "native_kernel_checked": False,
        "continuum_correspondence_established": False,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
