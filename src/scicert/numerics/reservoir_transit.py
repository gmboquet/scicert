"""Check the exact clock, mass and custody of two-way reservoir transit."""

from collections.abc import Mapping
from dataclasses import replace
from heapq import heappop, heappush

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _fields
from .rational import format_q, rational


REQUEST = "scicert-reservoir-transit-request/1"
PACKET = "scicert-reservoir-transit-report/1"
RESULT = "scicert-reservoir-transit-result/1"
WINDOW_REQUEST = "scicert-reservoir-transit-window-request/1"
WINDOW_RESULT = "scicert-reservoir-transit-window-result/1"
CLOCK = "scicert-reservoir-transit-clock/1"
ROUTE = "scicert-reservoir-transit-route/1"
OPENING = "scicert-reservoir-transit-opening/1"
ROSTER = "scicert-reservoir-transit-event-roster/1"
PULSE = "scicert-reservoir-transit-pulse/1"
MAX_EVENTS = 4096
MAX_WINDOWS = 4096


def _named(value):
    return type(value) is str and 0 < len(value) <= 128 and value.strip() == value


def _index(pin, raw):
    return {"sha256": pin, "bytes": len(raw)}


def _stock_report(stocks, in_flight, total):
    return {
        "source_kg": format_q(stocks[0]), "reservoir_kg": format_q(stocks[1]),
        "in_flight_kg": format_q(in_flight), "total_kg": format_q(total),
    }


def verify_reservoir_transit(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                             attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Replay independently selected dispatches and receipts on one elapsed-seconds clock."""
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "RESERVOIR_TRANSIT_ATTACHMENTS")
    remaining = limits.bytes - len(request_raw) - len(packet_raw)
    require(remaining >= 0, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "RESERVOIR_TRANSIT_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {
        "format", "clock_digest", "forward_route_digest", "reverse_route_digest",
        "opening_digest", "roster_digest", "maximum_events",
    }, "RESERVOIR_TRANSIT_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "closing"},
                     "RESERVOIR_TRANSIT_PACKET")
    require(request["format"] == REQUEST and packet["format"] == PACKET, "RESERVOIR_TRANSIT_FORMAT")
    require(packet["request_digest"] == adopted_digest, "RESERVOIR_TRANSIT_REQUEST_BINDING")

    def number(value):
        return budget.fraction(rational(value, limits.input_integer_bits))

    originals = {}

    def original(pin, document_format, fields):
        nonlocal remaining
        _digest(pin, "RESERVOIR_TRANSIT_DIGEST")
        if pin not in originals:
            raw = attachments.get(pin)
            require(type(raw) is bytes, "RESERVOIR_TRANSIT_ORIGINAL")
            remaining -= len(raw)
            require(remaining >= 0, "BYTE_LIMIT")
            require(raw_digest(raw) == pin, "RESERVOIR_TRANSIT_ORIGINAL_PIN")
            originals[pin] = (decode(raw, limits), _index(pin, raw))
        document, index = originals[pin]
        _fields(document, {"format"} | fields, "RESERVOIR_TRANSIT_ORIGINAL_FIELDS")
        require(document["format"] == document_format, "RESERVOIR_TRANSIT_ORIGINAL_FORMAT")
        return document, index

    clock_pin = request["clock_digest"]
    clock, clock_index = original(clock_pin, CLOCK, {"source", "reservoir", "frame", "epoch", "unit", "start", "finish"})
    endpoints = (clock["source"], clock["reservoir"])
    require(all(_named(clock[name]) for name in ("source", "reservoir", "frame", "epoch"))
            and endpoints[0] != endpoints[1] and clock["unit"] == "s", "RESERVOIR_TRANSIT_CLOCK")
    start, finish = (number(clock[name]) for name in ("start", "finish"))
    require(start < finish, "RESERVOIR_TRANSIT_HORIZON")

    routes = {}
    route_wires = []
    for origin, role in enumerate(("forward_route_digest", "reverse_route_digest")):
        destination = 1 - origin
        pin = request[role]
        route, index = original(pin, ROUTE, {"clock_digest", "from", "to", "mass_unit", "lag"})
        require(route["clock_digest"] == clock_pin and (route["from"], route["to"]) ==
                (endpoints[origin], endpoints[destination]) and route["mass_unit"] == "kg",
                "RESERVOIR_TRANSIT_ROUTE_SCOPE")
        lag = number(route["lag"])
        require(lag > 0, "RESERVOIR_TRANSIT_ROUTE_LAG")
        routes[pin] = (origin, destination, lag)
        route_wires.append({"original": index, "from": route["from"], "to": route["to"],
                            "lag_seconds": route["lag"]})

    opening, opening_index = original(
        request["opening_digest"], OPENING, {"clock_digest", "mass_unit", "source_kg", "reservoir_kg"},
    )
    require(opening["clock_digest"] == clock_pin and opening["mass_unit"] == "kg", "RESERVOIR_TRANSIT_OPENING_SCOPE")
    stocks = [number(opening["source_kg"]), number(opening["reservoir_kg"])]
    require(all(value >= 0 for value in stocks), "RESERVOIR_TRANSIT_OPENING_STOCK")
    total = budget.fraction(sum(stocks))
    opening_stock = _stock_report(stocks, 0, total)
    roster, roster_index = original(request["roster_digest"], ROSTER, {"clock_digest", "events"})
    require(roster["clock_digest"] == clock_pin, "RESERVOIR_TRANSIT_ROSTER_SCOPE")
    events, maximum = roster["events"], request["maximum_events"]
    require(type(maximum) is int and 0 < maximum <= MAX_EVENTS
            and type(events) is list and len(events) <= maximum, "RESERVOIR_TRANSIT_EVENT_LIMIT")

    in_flight = 0
    time = start
    pending = {}
    deadlines = []
    dispatched = []
    known = set()
    trace = []
    for event in events:
        _fields(event, {"kind", "pulse_digest"}, "RESERVOIR_TRANSIT_EVENT")
        kind, pin = event["kind"], event["pulse_digest"]
        require(kind in ("dispatch", "receipt"), "RESERVOIR_TRANSIT_EVENT")
        pulse, pulse_index = original(pin, PULSE, {
            "clock_digest", "route_digest", "pulse_id", "dispatch", "arrival", "mass_kg",
        })
        route_pin, pulse_id = pulse["route_digest"], pulse["pulse_id"]
        _digest(route_pin, "RESERVOIR_TRANSIT_PULSE_SCOPE")
        require(_named(pulse_id) and pulse["clock_digest"] == clock_pin and route_pin in routes,
                "RESERVOIR_TRANSIT_PULSE_SCOPE")
        origin, destination, lag = routes[route_pin]
        dispatch_time, arrival, mass = (number(pulse[k]) for k in ("dispatch", "arrival", "mass_kg"))
        require(dispatch_time >= start and arrival == budget.fraction(dispatch_time + lag) and mass >= 0,
                "RESERVOIR_TRANSIT_PULSE")
        event_time = dispatch_time if kind == "dispatch" else arrival
        require(time <= event_time <= finish, "RESERVOIR_TRANSIT_EVENT_CLOCK")
        require(not deadlines or event_time <= deadlines[0][0], "RESERVOIR_TRANSIT_OVERDUE")
        if kind == "dispatch":
            require(pulse_id not in known, "RESERVOIR_TRANSIT_DUPLICATE")
            require(stocks[origin] >= mass, "RESERVOIR_TRANSIT_INSUFFICIENT_STOCK")
            known.add(pulse_id)
            dispatched.append(pulse_index)
            pending[pin] = {"original": pulse_index, "route_digest": route_pin, "pulse_id": pulse_id,
                            "dispatch": pulse["dispatch"], "arrival": pulse["arrival"], "mass_kg": pulse["mass_kg"]}
            heappush(deadlines, (arrival, pin))
            stocks[origin] = budget.fraction(stocks[origin] - mass)
            in_flight = budget.fraction(in_flight + mass)
        else:
            require(pin in pending, "RESERVOIR_TRANSIT_UNMATCHED_RECEIPT")
            del pending[pin]
            stocks[destination] = budget.fraction(stocks[destination] + mass)
            in_flight = budget.fraction(in_flight - mass)
            while deadlines and deadlines[0][1] not in pending:
                budget.tick()
                heappop(deadlines)
        require(budget.fraction(sum(stocks) + in_flight) == total and in_flight >= 0,
                "RESERVOIR_TRANSIT_BALANCE")
        time = event_time
        trace.append({"kind": kind, "pulse": pulse_index, "time": format_q(time),
                      "route_digest": route_pin, "mass_kg": format_q(mass),
                      **_stock_report(stocks, in_flight, total)})

    require(not deadlines or finish < deadlines[0][0], "RESERVOIR_TRANSIT_UNSETTLED_CLOSING")
    closing = {"time": format_q(finish), **_stock_report(stocks, in_flight, total),
               "outstanding": list(reversed(pending.values())), "dispatches": list(reversed(dispatched))}
    require(canonical(packet["closing"], limits) == canonical(closing, limits), "RESERVOIR_TRANSIT_REPORT_MISMATCH")
    return {
        "format": RESULT, "status": "HOST_TRANSIT_CLOSING_LEDGER",
        "request_digest": adopted_digest, "packet_digest": raw_digest(packet_raw),
        "scope": {name: clock[name] for name in ("source", "reservoir", "frame", "epoch", "unit", "start", "finish")},
        "clock": clock_index, "routes": route_wires, "opening": opening_index, "opening_stock": opening_stock,
        "roster": roster_index, "maximum_events": maximum, "trace": trace, "closing": closing,
        "native_kernel_checked": False, "physical_qualification_established": False,
        "geological_time_transport_established": False,
    }


def verify_reservoir_transit_windows(request_raw: bytes, transit_raw: bytes, packet_raw: bytes, *,
                                     adopted_digest: str, attachments: Mapping[str, bytes],
                                     limits: Limits | None = None) -> dict:
    """Aggregate each mass transfer exactly once on an independently selected clock partition."""
    budget = Budget(limits)
    limits = budget.limits
    require(all(type(raw) is bytes for raw in (request_raw, transit_raw, packet_raw)), "BYTE_INPUT_REQUIRED")
    require(len(request_raw) + len(transit_raw) + len(packet_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "RESERVOIR_WINDOW_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {
        "format", "transit_request_digest", "packet_digest", "clock_digest", "cut_times", "maximum_windows",
    }, "RESERVOIR_WINDOW_REQUEST")
    require(request["format"] == WINDOW_REQUEST, "RESERVOIR_WINDOW_FORMAT")
    require(raw_digest(transit_raw) == request["transit_request_digest"]
            and raw_digest(packet_raw) == request["packet_digest"], "RESERVOIR_WINDOW_TRANSIT_BINDING")
    cuts, maximum = request["cut_times"], request["maximum_windows"]
    require(type(maximum) is int and 0 < maximum <= MAX_WINDOWS
            and type(cuts) is list and 2 <= len(cuts) <= maximum + 1, "RESERVOIR_WINDOW_COUNT")

    def number(value):
        return budget.fraction(rational(value, limits.input_integer_bits))

    cuts = [number(value) for value in cuts]
    require(all(left < right for left, right in zip(cuts, cuts[1:])), "RESERVOIR_WINDOW_PARTITION")
    transit = verify_reservoir_transit(
        transit_raw, packet_raw, adopted_digest=request["transit_request_digest"], attachments=attachments,
        limits=replace(limits, bytes=limits.bytes - len(request_raw)),
    )
    require(request["clock_digest"] == transit["clock"]["sha256"], "RESERVOIR_WINDOW_CLOCK")
    require((cuts[0], cuts[-1]) == (number(transit["scope"]["start"]), number(transit["scope"]["finish"])),
            "RESERVOIR_WINDOW_PARTITION")

    route_by_digest = {row["original"]["sha256"]: index for index, row in enumerate(transit["routes"])}
    stock_fields = ("source_kg", "reservoir_kg", "in_flight_kg", "total_kg")

    def stocks(row):
        return [budget.fraction(rational(row[key], limits.arithmetic_bits)) for key in stock_fields]

    current = {key: transit["opening_stock"][key] for key in stock_fields}
    rows, position = [], 0
    trace = transit["trace"]
    for left, right in zip(cuts, cuts[1:]):
        before = stocks(current)
        dispatched, received = [0, 0], [0, 0]
        opening = current
        while position < len(trace) and number(trace[position]["time"]) <= right:
            event = trace[position]
            direction = route_by_digest[event["route_digest"]]
            totals = dispatched if event["kind"] == "dispatch" else received
            totals[direction] = budget.fraction(totals[direction] + number(event["mass_kg"]))
            current = {key: event[key] for key in stock_fields}
            position += 1
        after = stocks(current)
        require(after == [
            budget.fraction(before[0] - dispatched[0] + received[1]),
            budget.fraction(before[1] - dispatched[1] + received[0]),
            budget.fraction(before[2] + sum(dispatched) - sum(received)), before[3],
        ], "RESERVOIR_WINDOW_BALANCE")
        duration = budget.fraction(right - left)
        flows = []
        for index, route in enumerate(transit["routes"]):
            sent, arrived = dispatched[index], received[index]
            flows.append({
                "route": route["original"], "from": route["from"], "to": route["to"],
                "dispatched_kg": format_q(sent), "received_kg": format_q(arrived),
                "mean_dispatch_kg_per_s": format_q(budget.fraction(sent / duration)),
                "mean_receipt_kg_per_s": format_q(budget.fraction(arrived / duration)),
            })
        rows.append({"start": format_q(left), "finish": format_q(right), "duration_seconds": format_q(duration),
                     "opening": opening, "closing": current, "flows": flows})
    require(position == len(trace) and all(current[key] == transit["closing"][key] for key in stock_fields),
            "RESERVOIR_WINDOW_BALANCE")
    return {
        "format": WINDOW_RESULT, "status": "HOST_TRANSIT_WINDOW_LEDGER",
        "request_digest": adopted_digest, "transit_request_digest": transit["request_digest"],
        "packet_digest": transit["packet_digest"], "clock": transit["clock"], "scope": transit["scope"],
        "maximum_windows": maximum, "window_convention": "right closed with the opening instant in the first window",
        "event_count": position, "windows": rows, "closing": transit["closing"],
        "native_kernel_checked": False, "physical_qualification_established": False,
        "geological_time_transport_established": False,
    }
