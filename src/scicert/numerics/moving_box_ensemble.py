"""An adopted finite law over checked, original moving-box histories."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..language.v1.stochastic import SamplingRequest, execute
from ..language.v1.stochastic_source import SOURCE_LIMITS
from .dynamics_certificates import _digest, _fields
from .moving_box_history import _produce_moving_box_history, _verify_moving_box_history
from .rational import format_q, rational


REQUEST = "scicert-moving-box-ensemble-request/1"
PACKET = "scicert-moving-box-ensemble-report/1"
RESULT = "scicert-moving-box-ensemble-result/1"


def _case_inputs(request, consume, limits):
    selection = decode(request, limits)
    require(type(selection) is dict, "MOVING_BOX_ENSEMBLE_HISTORY_REQUEST")
    consume(selection.get("model_digest"))
    schedule = decode(consume(selection.get("geometry_request_digest")), limits)
    require(type(schedule) is dict, "MOVING_BOX_ENSEMBLE_HISTORY_GEOMETRY")
    consume(schedule.get("source_grid"))
    consume(schedule.get("destination_grid"))


def _case_readouts(rows, request, threshold, originals, attachments, budget):
    readouts = []
    minimum_mass = maximum_mass = Fraction(0)
    for case, atom in zip(rows, request.law.atoms, strict=True):
        raw_request, raw_packet = originals(case)
        checked = _verify_moving_box_history(
            raw_request, raw_packet, case["history_request_digest"], attachments, budget,
        )
        target = checked["target"]
        geometry = checked["geometry_schedule"]
        require(target["box"] == threshold["box"] and target["time_s"] == threshold["time_s"]
                and geometry["destination_grid"] == threshold["receiver_grid_digest"],
                "MOVING_BOX_ENSEMBLE_TARGET_BINDING", atom.value)
        lo, hi = map(Fraction, target["enclosure_kg"])
        if checked["status"] == "OPEN":
            verdict = "UNRESOLVED_HISTORY"
        elif lo >= threshold["minimum"]:
            verdict = "CERTAIN_AT_OR_ABOVE"
        elif hi < threshold["minimum"]:
            verdict = "CERTAIN_BELOW"
        else:
            verdict = "ENCLOSURE_STRADDLES_THRESHOLD"
        if verdict == "CERTAIN_AT_OR_ABOVE":
            minimum_mass = budget.fraction(minimum_mass + atom.mass)
        if verdict != "CERTAIN_BELOW":
            maximum_mass = budget.fraction(maximum_mass + atom.mass)
        readouts.append({
            **case, "mass": format_q(atom.mass), "history_status": checked["status"],
            "event_status": verdict, "history_target": target,
            "geometry_request_digest": geometry["request_digest"], "model_digest": checked["model_digest"],
            "time_datum": geometry["time_datum"],
        })
    return readouts, {"lower": format_q(minimum_mass), "upper": format_q(maximum_mass)}


def _experiment(request_raw, adopted_digest, attachments, budget, packet_size, *, generated=None, captured=None):
    require(type(request_raw) is bytes and isinstance(attachments, Mapping), "MOVING_BOX_ENSEMBLE_INPUT")
    limits = budget.limits
    consumed_bytes = len(request_raw) + packet_size
    require(consumed_bytes <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "MOVING_BOX_ENSEMBLE_REQUEST_PIN")
    consumed = {} if captured is None else captured

    def retain(pin, raw):
        nonlocal consumed_bytes
        require(type(raw) is bytes, "MOVING_BOX_ENSEMBLE_ORIGINAL", pin)
        if pin not in consumed:
            consumed_bytes += len(raw)
            require(consumed_bytes <= limits.bytes, "BYTE_LIMIT")
            budget.tick()
            require(raw_digest(raw) == pin, "MOVING_BOX_ENSEMBLE_ORIGINAL_PIN", pin)
            consumed[pin] = raw
        return consumed[pin]

    def consume(pin):
        _digest(pin, "MOVING_BOX_ENSEMBLE_ORIGINAL_PIN")
        return consumed[pin] if pin in consumed else retain(pin, attachments.get(pin))

    def case_originals(row):
        packet_pin = row["history_report_digest"]
        request = consume(row["history_request_digest"])
        if generated is None:
            packet = consume(packet_pin)
            _case_inputs(request, consume, limits)
            return request, packet
        _case_inputs(request, consume, limits)
        packet = _produce_moving_box_history(request, row["history_request_digest"], consumed, budget)
        require(raw_digest(packet) == packet_pin, "MOVING_BOX_ENSEMBLE_GENERATED_HISTORY_PIN", row["id"])
        generated[row["id"]] = packet_pin
        return request, retain(packet_pin, packet)

    selection = _fields(decode(request_raw, limits), {
        "format", "sampling_request_digest", "cases", "event_target",
    }, "MOVING_BOX_ENSEMBLE_REQUEST")
    require(selection["format"] == REQUEST, "MOVING_BOX_ENSEMBLE_FORMAT")
    law_request = SamplingRequest.from_document(decode(consume(selection["sampling_request_digest"]), limits))
    require(all(value <= SOURCE_LIMITS[key] for key, value in law_request.limits.to_document().items()),
            "MOVING_BOX_ENSEMBLE_SOURCE_LIMITS")
    rows = selection["cases"]
    require(type(rows) is list and len(rows) == len(law_request.law.atoms), "MOVING_BOX_ENSEMBLE_CASE_COVERAGE")
    for case, atom in zip(rows, law_request.law.atoms, strict=True):
        _fields(case, {"id", "history_request_digest", "history_report_digest"}, "MOVING_BOX_ENSEMBLE_CASE")
        require(type(atom.value) is str and case["id"] == atom.value, "MOVING_BOX_ENSEMBLE_CASE_ORDER")
    require(law_request.stop is None or law_request.stop.value in law_request.law.support,
            "MOVING_BOX_ENSEMBLE_STOP_SCOPE")

    event = _fields(selection["event_target"], {"receiver_grid_digest", "box", "time_s", "minimum_kg"},
                    "MOVING_BOX_ENSEMBLE_TARGET")
    require(event["box"] in ("left", "right"), "MOVING_BOX_ENSEMBLE_TARGET")
    consume(event["receiver_grid_digest"])
    threshold = rational(event["minimum_kg"], limits.input_integer_bits)
    cases, probability = _case_readouts(rows, law_request, {**event, "minimum": threshold}, case_originals, consumed, budget)
    drawn = execute(law_request, tick=budget.tick)
    result = {"format": PACKET, "request_digest": adopted_digest, "sampling": drawn.to_document()}
    identities = [{"sha256": pin, "bytes": len(raw)} for pin, raw in sorted(consumed.items())]
    return selection, cases, probability, identities, drawn, result


def produce_moving_box_ensemble(request_raw: bytes, *, adopted_digest: str,
                                attachments: Mapping[str, bytes], limits: Limits | None = None) -> bytes:
    """Execute the declared bounded sampling procedure and retain every attempt."""
    budget = Budget(limits)
    *_, packet = _experiment(request_raw, adopted_digest, attachments, budget, 0)
    return canonical(packet, budget.limits)


def produce_moving_box_ensemble_from_models(request_raw: bytes, *, adopted_digest: str,
                                             attachments: Mapping[str, bytes], limits: Limits | None = None):
    """Produce every selected history and the sampling packet under one logical budget."""
    budget = Budget(limits)
    generated, captured = {}, {}
    *_, packet = _experiment(
        request_raw, adopted_digest, attachments, budget, 0, generated=generated, captured=captured,
    )
    packet_raw = canonical(packet, budget.limits)
    require(len(request_raw) + len(packet_raw) + sum(map(len, captured.values())) <= budget.limits.bytes,
            "BYTE_LIMIT")
    return packet_raw, generated, captured, {
        "steps": budget.steps, "arithmetic_peak_bits": budget.arithmetic_peak_bits,
        "limits": budget.limits.to_dict(),
    }


def verify_moving_box_ensemble(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                               attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Verify the selected law, original histories and complete realized draw trace."""
    require(type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    budget = Budget(limits)
    selection, cases, probability, identities, drawn, expected = _experiment(
        request_raw, adopted_digest, attachments, budget, len(packet_raw),
    )
    require(canonical(decode(packet_raw, budget.limits), budget.limits) == canonical(expected, budget.limits),
            "MOVING_BOX_ENSEMBLE_SAMPLING_TRACE")
    by_id = {record["id"]: record for record in cases}
    return {
        "format": RESULT,
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "sampling_request_digest": selection["sampling_request_digest"],
        "event_target": selection["event_target"],
        "originals": identities,
        "conditional_cases": cases,
        "nominal_event_probability_enclosure": probability,
        "sampling": expected["sampling"],
        "selected_case_outcomes": [
            {"sample_index": index, "case": name, "event_status": by_id[name]["event_status"]}
            for index, name in enumerate(drawn.samples)
        ],
        "work": {"checked_histories": len(cases), "attempted_draws": len(drawn.attempts),
                 "accepted_draws": len(drawn.samples), "trace_events": len(drawn.trace)},
        "statistical_independence_established": False,
        "population_coverage_established": False,
        "native_kernel_checked": False,
        "empirical_qualification_established": False,
    }
