"""Route a verified, time-dependent field into a continuously draining inventory.

For a footprint A(t) the adopted law is M' = -k M + g ∫_{A(t)} f(x,y,t) dx dy.
Only integrals over the actual swept footprint enter the calculation. The
kernel varies within a slab, so even a zero signed input integral can change M.
"""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.evidence.vector_observations import _digest, _fields, _label
from . import swept_receiver
from .dynamics_certificates import _exp_upper
from .exp_witness import exp_lower
from .rational import rational
from .swept_receiver import _wire

REQUEST = "scicert-routed-inventory-request/1"
LAW = "scicert-continuous-footprint-inventory-law/1"
FORCING = "scicert-swept-inventory-forcings/1"
RESULT = "scicert-routed-inventory-result/1"
ARGUMENTS = ("routing_law_digest", "forcing_schedule_digest", "field", "target", "unit", "window", "maximum_absolute_error")
INVERSE_TIME = (0, 0, -1, 0, 0, 0, 0)
AREA_TIME = (2, 0, 1, 0, 0, 0, 0)


def _interval(values):
    require(type(values) is list and len(values) == 2, "ROUTING_INTERVAL")
    a, b = map(rational, values)
    require(a <= b, "ROUTING_INTERVAL")
    return a, b


def _decay(argument, budget):
    """Bound exp(-argument) using positive Taylor terms and a geometric tail."""
    degree = 12
    lower = 1 / _exp_upper(argument, degree) if argument < degree + 2 else Fraction(0)
    upper = 1 / exp_lower(argument, degree, 0, budget)
    return budget.fraction(lower), budget.fraction(upper)


def _advance(inventory, total, absolute_integral_upper, gain, decay, budget):
    """Bound the variation-of-constants integral without assuming a sign for f."""
    survival_low = decay[0]
    retained = [budget.fraction(m * s) for m in inventory for s in decay]
    # K(t) lies in [survival_low,1]. Write K = center + e, |e| <= radius.
    center, radius = (1 + survival_low) / 2, (1 - survival_low) / 2
    error = budget.fraction(radius * absolute_integral_upper)
    forcing = [budget.fraction(gain * x) for x in (center * total[0] - error, center * total[1] + error)]
    return budget.fraction(min(retained) + min(forcing)), budget.fraction(max(retained) + max(forcing))


def evaluate(request, *, adopted_digest, attachments, limits=None):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments, Mapping),
            "ROUTING_REQUEST_BINDING")
    budget = Budget(limits)
    q = decode(request, budget.limits)
    _fields(q, ("format", *ARGUMENTS), "ROUTING_REQUEST")
    require(q["format"] == REQUEST, "ROUTING_REQUEST")
    _label(q["field"])
    _label(q["target"])
    storage_unit = unit_type(q["unit"])
    start, end = _interval(q["window"])
    tolerance = rational(q["maximum_absolute_error"])
    require(start < end and tolerance >= 0, "ROUTING_REQUEST")

    def original(pin):
        _digest(pin)
        raw = attachments.get(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, "ROUTING_ORIGINAL")
        return raw

    law = decode(original(q["routing_law_digest"]), budget.limits)
    _fields(law, ("format", "target", "unit", "field", "field_unit", "model_digest", "data_digest",
                  "frame", "time_datum", "time_unit", "window", "initial_interval", "stages"), "ROUTING_LAW")
    require(law["format"] == LAW and law["time_unit"] == "s" and unit_type(law["unit"]) == storage_unit
            and all(law[k] == q[k] for k in ("field", "target", "window")), "ROUTING_LAW_BINDING")
    for key in ("model_digest", "data_digest", "frame", "time_datum"):
        _digest(law[key])
    field_unit = unit_type(law["field_unit"])
    gain_unit = tuple(m - f - a for m, f, a in zip(storage_unit, field_unit, AREA_TIME, strict=True))
    inventory = _interval(law["initial_interval"])
    schedule = decode(original(q["forcing_schedule_digest"]), budget.limits)
    _fields(schedule, ("format", "routing_law_digest", "trajectory_digest", "pde_request_digest", "receiver_requests"),
            "ROUTING_SCHEDULE")
    require(schedule["format"] == FORCING and schedule["routing_law_digest"] == q["routing_law_digest"],
            "ROUTING_SCHEDULE")
    for key in ("trajectory_digest", "pde_request_digest"):
        _digest(schedule[key])
    stages, requests = law["stages"], schedule["receiver_requests"]
    require(type(stages) is list and stages and type(requests) is list and len(stages) == len(requests),
            "ROUTING_STAGE_COUNT")
    result = {"format": RESULT, "request_digest": adopted_digest, **{k: q[k] for k in ARGUMENTS},
              "frame": law["frame"], "time_datum": law["time_datum"], "time_unit": "s",
              "initial_interval": law["initial_interval"], "stages": [], "endpoint_interval": None,
              "inventory_enclosure_established": False, "empirical_qualification_established": False,
              "native_proof_established": False}
    verify_receiver = swept_receiver.receiver_series(attachments, limits=budget.limits)
    expected_start = start
    for stage, pin in zip(stages, requests, strict=True):
        _fields(stage, ("window", "receiver", "receiver_grid_digest", "loss_rate", "gain"), "ROUTING_STAGE")
        left, right = _interval(stage["window"])
        require(expected_start == left < right <= end, "ROUTING_TIME_COVERAGE")
        expected_start = right
        _label(stage["receiver"])
        _digest(stage["receiver_grid_digest"])
        for name in ("loss_rate", "gain"):
            _fields(stage[name], ("value", "unit"), "ROUTING_COEFFICIENT")
        loss_rate = rational(stage["loss_rate"]["value"])
        gain = rational(stage["gain"]["value"])
        require(loss_rate >= 0 and unit_type(stage["loss_rate"]["unit"]) == INVERSE_TIME
                and unit_type(stage["gain"]["unit"]) == gain_unit, "ROUTING_COEFFICIENT")
        raw = original(pin)
        upstream = decode(raw, budget.limits)
        require(type(upstream) is dict and all(upstream.get(k) == law[k] for k in ("model_digest", "data_digest", "field"))
                and all(upstream.get(k) == schedule[k] for k in ("pde_request_digest", "trajectory_digest"))
                and upstream.get("target") == stage["receiver"] and upstream.get("window") == stage["window"]
                and upstream.get("receiver_grid_digest") == stage["receiver_grid_digest"]
                and unit_type(upstream.get("unit")) == field_unit, "ROUTING_FORCING_BINDING")
        report = verify_receiver(raw, adopted_digest=pin)
        require(report["frame"] == law["frame"] and report["time_datum"] == law["time_datum"], "ROUTING_DATUM")
        row = {"window": stage["window"], "receiver": stage["receiver"], "receiver_request_digest": pin,
               "upstream_status": report["status"]}
        result["stages"].append(row)
        if not report["receiver_enclosure_established"]:
            return {**result, "status": "INCONCLUSIVE_UPSTREAM", "first_unverified_window": stage["window"]}
        receiver = report["receivers"][stage["receiver"]]
        # These are computed from checked originals, never accepted as submitted bounds.
        total = tuple(rational(receiver[k], budget.limits.arithmetic_bits) for k in ("integral_lower", "integral_upper"))
        variation = rational(receiver["absolute_integral_upper"], budget.limits.arithmetic_bits)
        decay = _decay(budget.fraction(loss_rate * (right - left)), budget)
        inventory = _advance(inventory, total, variation, gain, decay, budget)
        row.update(field_integral_interval=list(map(_wire, total)), absolute_field_integral_upper=_wire(variation),
                   survival_interval=list(map(_wire, decay)), endpoint_interval=list(map(_wire, inventory)))
    require(expected_start == end, "ROUTING_TIME_COVERAGE")
    radius = budget.fraction((inventory[1] - inventory[0]) / 2)
    return {**result, "status": "ENCLOSURE_WITHIN_TOLERANCE" if radius <= tolerance else "ENCLOSURE_TOO_WIDE",
            "inventory_enclosure_established": True, "endpoint_interval": list(map(_wire, inventory)),
            "midpoint": _wire((inventory[1] + inventory[0]) / 2), "absolute_error_upper": _wire(radius)}


def evaluate_source(value, store, request):
    q = decode(request)
    require(type(q) is dict and type(value) is dict and all(k in value and k in q and
            canonical(value[k]) == canonical(q[k]) for k in ARGUMENTS),
            "SCIENTIFIC_ROUTED_INVENTORY_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
