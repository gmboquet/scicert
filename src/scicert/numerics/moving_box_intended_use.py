"""Conditional stock prediction with original, separately scoped discrepancy premises."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _fields
from .moving_box_history import _verify_moving_box_history
from .rational import format_q, rational


REQUEST = "scicert-moving-box-intended-use-request/1"
REPORT = "scicert-moving-box-intended-use-report/1"
REFERENCE = "scicert-moving-box-observed-reference/1"
DISCREPANCY = "scicert-moving-box-structural-discrepancy/1"
PREMISE = "scicert-moving-box-structural-discrepancy-premise/1"
_CODE = "MOVING_BOX_INTENDED_USE"


def _band(value, budget, code):
    require(type(value) is list and len(value) == 2, code)
    low, high = (rational(edge, budget.limits.input_integer_bits) for edge in value)
    require(low <= high, code)
    return low, high


def _wire(band):
    return [format_q(value) for value in band]


def _add(left, right, budget):
    return tuple(budget.fraction(x + y) for x, y in zip(left, right, strict=True))


def _case(slot, read, budget, retained):
    from ..language.v1.scientific import bind_source

    code = _CODE + "_HISTORY"
    selected = _fields(slot, {"history_source_digest", "binding", "history_request_digest", "history_report_digest"}, code)
    request_pin, report_pin = (selected[key] for key in ("history_request_digest", "history_report_digest"))
    raw = read(request_pin)
    history = _fields(decode(raw, budget.limits), {"format", "geometry_request_digest", "model_digest", "target"}, code)
    original_source = read(selected["history_source_digest"])
    require(type(selected["binding"]) is str and bool(selected["binding"]), code)
    bound = bind_source(original_source).binding(selected["binding"])
    require(bound.profile == "dynamics.moving_box_history" and bound.value == {
        "request_digest": request_pin, "packet_digest": report_pin,
        "geometry_request_digest": history["geometry_request_digest"], "model_digest": history["model_digest"],
    }, _CODE + "_SOURCE")
    schedule = decode(read(history["geometry_request_digest"]), budget.limits)
    require(type(schedule) is dict and {"source_grid", "destination_grid"} <= schedule.keys(), code)
    packet = read(report_pin)
    for pin in (history["model_digest"], schedule["source_grid"], schedule["destination_grid"]):
        read(pin)
    checked = _verify_moving_box_history(raw, packet, request_pin, retained, budget)
    grid = decode(read(schedule["destination_grid"]), budget.limits)
    target = checked["target"]
    observable = {
        "receiver_grid_digest": schedule["destination_grid"], "frame": grid["frame"],
        "time_datum": grid["time_datum"], "time_s": target["time_s"], "box": target["box"], "unit": "kg",
    }
    return observable, checked


def _intended_use(request_raw, adopted_digest, attachments, budget, packet_raw=None):
    active = budget.limits
    require(type(request_raw) is bytes and isinstance(attachments, Mapping), _CODE + "_INPUT")
    used = len(request_raw) + (len(packet_raw) if packet_raw is not None else 0)
    require(used <= active.bytes and raw_digest(request_raw) == adopted_digest, _CODE + "_REQUEST")
    packet_pin = None if packet_raw is None else raw_digest(packet_raw)
    retained = {}

    def read(pin):
        nonlocal used
        _digest(pin, _CODE + "_ORIGINAL")
        require(pin not in (adopted_digest, packet_pin), _CODE + "_ORIGINAL")
        if pin not in retained:
            original = attachments.get(pin)
            require(type(original) is bytes and 0 < len(original) <= active.bytes, _CODE + "_ORIGINAL")
            used += len(original)
            require(used <= active.bytes and len(retained) < active.objects, "BYTE_LIMIT")
            budget.tick()
            require(raw_digest(original) == pin, _CODE + "_ORIGINAL")
            retained[pin] = original
        return retained[pin]

    request = _fields(decode(request_raw, active), {
        "format", "observed", "intended", "reference_digest", "discrepancy_digest",
        "required_mechanisms", "maximum_predictive_width_kg",
    }, _CODE + "_REQUEST")
    width_limit = rational(request["maximum_predictive_width_kg"], active.input_integer_bits)
    require(request["format"] == REQUEST and width_limit > 0, _CODE + "_REQUEST")
    mechanisms = request["required_mechanisms"]
    require(type(mechanisms) is list and 0 < len(mechanisms) <= active.objects
            and all(type(name) is str and name for name in mechanisms)
            and len(mechanisms) == len(set(mechanisms)), _CODE + "_MECHANISMS")
    observed, observed_history = _case(request["observed"], read, budget, retained)
    intended, intended_history = _case(request["intended"], read, budget, retained)
    observed_pin = observed_history["request_digest"]
    intended_pin = intended_history["request_digest"]
    roles = (observed_pin, observed_history["packet_digest"], request["observed"]["history_source_digest"],
             intended_pin, intended_history["packet_digest"], request["intended"]["history_source_digest"],
             request["reference_digest"], request["discrepancy_digest"])
    require(observed == intended and len(set(roles)) == len(roles), _CODE + "_SUPPORT")
    require((observed_history["model_digest"], observed_history["geometry_schedule"]["request_digest"])
            != (intended_history["model_digest"], intended_history["geometry_schedule"]["request_digest"]),
            _CODE + "_REGIME_CHANGE")

    reference = _fields(decode(read(request["reference_digest"]), active), {
        "format", "observed_history_request_digest", "observable", "reference_interval_kg", "reference_basis_digest",
    }, _CODE + "_REFERENCE")
    require(reference["format"] == REFERENCE and reference["observable"] == observed
            and reference["observed_history_request_digest"] == observed_pin, _CODE + "_REFERENCE")
    basis_pin = reference["reference_basis_digest"]
    require(basis_pin not in retained and basis_pin not in roles, _CODE + "_REFERENCE_BASIS")
    read(basis_pin)
    ref_low, ref_high = _band(reference["reference_interval_kg"], budget, _CODE + "_REFERENCE")
    require(ref_low >= 0, _CODE + "_REFERENCE")
    observed_low, observed_high = _band(observed_history["target"]["enclosure_kg"], budget, _CODE + "_HISTORY")
    observed_discrepancy = budget.fraction(ref_low - observed_high), budget.fraction(ref_high - observed_low)

    discrepancy = _fields(decode(read(request["discrepancy_digest"]), active), {
        "format", "observed_history_request_digest", "intended_history_request_digest", "reference_digest",
        "observable", "channels",
    }, _CODE + "_DISCREPANCY")
    require(discrepancy["format"] == DISCREPANCY and discrepancy["observable"] == intended
            and (discrepancy["observed_history_request_digest"], discrepancy["intended_history_request_digest"],
                 discrepancy["reference_digest"]) == (observed_pin, intended_pin, request["reference_digest"]),
            _CODE + "_DISCREPANCY")
    channels = _fields(discrepancy["channels"], mechanisms, _CODE + "_MECHANISMS")
    shift = Fraction(0), Fraction(0)
    open_mechanisms = []
    for name in mechanisms:
        channel = _fields(channels[name], {"interval_kg", "basis_digest"}, _CODE + "_CHANNEL")
        basis = channel["basis_digest"]
        if channel["interval_kg"] is None:
            require(basis is None, _CODE + "_CHANNEL")
            open_mechanisms.append(name)
        else:
            require(basis is not None and basis not in retained, _CODE + "_CHANNEL_BASIS")
            premise = _fields(decode(read(basis), active), {
                "format", "mechanism", "observable", "observed_history_request_digest",
                "intended_history_request_digest", "interval_kg", "basis",
            }, _CODE + "_CHANNEL_BASIS")
            require(premise["format"] == PREMISE and premise["mechanism"] == name
                    and premise["observable"] == intended
                    and (premise["observed_history_request_digest"], premise["intended_history_request_digest"])
                    == (observed_pin, intended_pin)
                    and premise["interval_kg"] == channel["interval_kg"]
                    and type(premise["basis"]) is str and premise["basis"].strip(), _CODE + "_CHANNEL_BASIS")
            shift = _add(shift, _band(channel["interval_kg"], budget, _CODE + "_CHANNEL"), budget)

    target = _band(intended_history["target"]["enclosure_kg"], budget, _CODE + "_HISTORY")
    numerical_support = all(history["status"] == "CONDITIONAL_FINITE_STOCK_BOUND"
                            for history in (observed_history, intended_history))
    prediction = None
    status = "OPEN_NUMERICAL_SUPPORT" if not numerical_support else "OPEN_STRUCTURAL_DISCREPANCY"
    if numerical_support and not open_mechanisms:
        prediction = _add(_add(target, observed_discrepancy, budget), shift, budget)
        status = ("CONDITIONAL_INTENDED_USE_BOUND" if budget.fraction(prediction[1] - prediction[0]) <= width_limit
                  else "OPEN_PREDICTIVE_WIDTH")
    return {
        "format": REPORT, "request_digest": adopted_digest, "status": status,
        "history_selections": {"calibration": request["observed"], "intended": request["intended"]},
        "observable": intended, "originals": {
            "reference_digest": request["reference_digest"], "discrepancy_digest": request["discrepancy_digest"],
            "reference_basis_digest": basis_pin,
        },
        "reference_interval_kg": _wire((ref_low, ref_high)),
        "observed_model_interval_kg": _wire((observed_low, observed_high)),
        "observed_discrepancy_kg": _wire(observed_discrepancy), "intended_model_interval_kg": _wire(target),
        "structural_discrepancy_shift_kg": None if open_mechanisms else _wire(shift),
        "structural_discrepancy_channels": channels, "unbounded_mechanisms": open_mechanisms,
        "prediction_interval_kg": None if prediction is None else _wire(prediction),
        "maximum_predictive_width_kg": format_q(width_limit),
        "structural_premises_independently_justified": False,
        "native_correspondence_established": False, "empirical_qualification_established": False,
    }, used


def produce_moving_box_intended_use(request_raw, *, adopted_digest, attachments, limits=None):
    """Produce a conditional prediction report from the two selected original histories."""
    budget = Budget(limits)
    expected, used = _intended_use(request_raw, adopted_digest, attachments, budget)
    packet = canonical(expected, budget.limits)
    require(used + len(packet) <= budget.limits.bytes, "BYTE_LIMIT")
    return packet


def verify_moving_box_intended_use(request_raw, packet_raw, *, adopted_digest, attachments, limits=None):
    """Recompute the interval conditional on a scoped reference and discrepancy."""
    require(type(packet_raw) is bytes, _CODE + "_INPUT")
    budget = Budget(limits)
    expected, _ = _intended_use(request_raw, adopted_digest, attachments, budget, packet_raw=packet_raw)
    require(decode(packet_raw, budget.limits) == expected, _CODE + "_REPORT")
    return expected
