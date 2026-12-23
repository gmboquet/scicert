"""Checked finite affine exchange histories with separate error channels."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from .dynamics_certificates import _digest, _fields
from .rational import format_q, rational


REQUEST = "scicert-affine-coupled-exchange-request/1"
CONSERVATIVE_REQUEST = "scicert-affine-coupled-exchange-request/2"
PACKET = "geolean-affine-coupled-exchange-originals/1"
RESULT = "scicert-affine-coupled-exchange-result/1"
CONSERVATIVE_RESULT = "scicert-affine-coupled-exchange-result/2"
_SCOPE_FIELDS = {"components", "frame", "unit"}
_CHANNELS = ("initial", "solver", "interface")
_ZERO = (Fraction(0), Fraction(0))
_MASS_UNIT = (0, 1, 0, 0, 0, 0, 0)


def _fraction(raw, budget):
    return budget.fraction(rational(raw, budget.limits.input_integer_bits))


def _pair(value, budget, code):
    require(type(value) is list and len(value) == 2, code)
    return tuple(_fraction(raw, budget) for raw in value)


def _affine(previous, delivered, own, cross, forcing, budget):
    return tuple(budget.fraction(a * x + b * y + q) for x, y, a, b, q in
                 zip(previous, delivered, own, cross, forcing, strict=True))


def _wire(vector):
    return [format_q(value) for value in vector]


def _checkpoint(reference, candidate, channels, maximum, budget):
    totals = [budget.fraction(sum(values)) for values in zip(*channels.values(), strict=True)]
    require(all(total <= cap for total, cap in zip(totals, maximum, strict=True)),
            "EXCHANGE_AMPLIFIED_ACCURACY")
    return {
        "reference": _wire(reference), "candidate": _wire(candidate),
        "channels": {name: _wire(channels[name]) for name in _CHANNELS},
    }


def _scope(document):
    components = document["components"]
    require(type(components) is list and len(components) == 2 and
            all(type(item) is str and item for item in components) and components[0] != components[1],
            "EXCHANGE_COMPONENT_SCOPE")
    require(type(document["frame"]) is str and bool(document["frame"]), "EXCHANGE_COMPONENT_SCOPE")
    unit_type(document["unit"])
    return {name: document[name] for name in _SCOPE_FIELDS}


def _mass_checkpoint(time, candidate, reference_total, maximum_defect, budget):
    require(all(value >= 0 for value in candidate), "EXCHANGE_MASS_DOMAIN")
    total = budget.fraction(sum(candidate))
    defect = budget.fraction(total - reference_total)
    require(abs(defect) <= maximum_defect, "EXCHANGE_MASS_DEFECT")
    return {"time": format_q(time), "candidate_total": format_q(total), "signed_defect": format_q(defect)}


def verify_coupled_exchange(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                            attachments: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Recompute the complete selected discrete reference and candidate trace."""
    require(type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    _, result = _reconstruct_exchange(request_raw, packet_raw, adopted_digest, attachments, limits)
    return result


def produce_coupled_exchange_packet(request_raw: bytes, *, adopted_digest: str,
                                    attachments: Mapping[str, bytes], limits: Limits | None = None) -> bytes:
    """Generate the packet over the observed exchange originals selected by the request."""
    packet, _ = _reconstruct_exchange(request_raw, None, adopted_digest, attachments, limits)
    return packet


def _reconstruct_exchange(request_raw, packet_raw, adopted_digest, attachments, limits):
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(attachments, Mapping), "EXCHANGE_ATTACHMENTS")
    remaining = limits.bytes - len(request_raw) - (len(packet_raw) if packet_raw is not None else 0)
    require(remaining >= 0, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "EXCHANGE_REQUEST_PIN")
    request = decode(request_raw, limits)
    requires_conservation = type(request) is dict and request.get("format") == CONSERVATIVE_REQUEST
    request_fields = {
        "format", "clock_digest", "initial_source_digest", "initial_reference",
        "maximum_stages", "maximum_error", "stages",
    }
    if requires_conservation:
        request_fields.add("maximum_mass_defect")
    _fields(request, request_fields, "EXCHANGE_REQUEST_FIELDS")
    packet = None
    if packet_raw is not None:
        packet = _fields(decode(packet_raw, limits), {
            "format", "clock", "initial_source", "initial_field", "stages", "checkpoints",
        }, "EXCHANGE_PACKET_FIELDS")
    require(request["format"] in (REQUEST, CONSERVATIVE_REQUEST) and (packet is None or packet["format"] == PACKET),
            "EXCHANGE_FORMAT")
    cache = {}

    def original(pin, document_format, fields):
        nonlocal remaining
        _digest(pin, "EXCHANGE_ORIGINAL_DIGEST")
        if pin not in cache:
            raw = attachments.get(pin)
            require(type(raw) is bytes, "EXCHANGE_ORIGINAL", pin)
            remaining -= len(raw)
            require(remaining >= 0, "BYTE_LIMIT")
            require(raw_digest(raw) == pin, "EXCHANGE_ORIGINAL_PIN", pin)
            cache[pin] = decode(raw, limits), {"digest": pin, "bytes": len(raw)}
        value, index = cache[pin]
        value = _fields(value, fields | {"format"}, "EXCHANGE_ORIGINAL_FIELDS")
        require(value["format"] == document_format, "EXCHANGE_ORIGINAL_FORMAT")
        return value, index

    clock_pin = request["clock_digest"]
    clock, clock_index = original(clock_pin, "scicert-affine-exchange-clock/1", {"start", "finish"})
    start, finish = (_fraction(clock[key], budget) for key in ("start", "finish"))
    require(start < finish, "EXCHANGE_CLOCK_PATH")
    initial, initial_index = original(
        request["initial_source_digest"], "scicert-affine-exchange-initial/1",
        _SCOPE_FIELDS | {"clock_digest", "values"},
    )
    require(initial["clock_digest"] == clock_pin, "EXCHANGE_ORIGINAL_SCOPE")
    scope = _scope(initial)
    selection = request["stages"]
    maximum_stages = request["maximum_stages"]
    require(type(maximum_stages) is int and type(selection) is list
            and 0 < len(selection) <= maximum_stages, "EXCHANGE_STAGE_LIMIT")
    maximum = _pair(request["maximum_error"], budget, "EXCHANGE_ERROR_BUDGET")
    require(all(value >= 0 for value in maximum), "EXCHANGE_ERROR_BUDGET")
    reference = _pair(request["initial_reference"], budget, "EXCHANGE_INITIAL_REFERENCE")
    candidate = _pair(initial["values"], budget, "EXCHANGE_INITIAL_CANDIDATE")
    mass_checkpoints = []
    if requires_conservation:
        require(unit_type(scope["unit"]) == _MASS_UNIT, "EXCHANGE_MASS_UNIT")
        require(all(value >= 0 for value in reference), "EXCHANGE_MASS_DOMAIN")
        reference_total = budget.fraction(sum(reference))
        maximum_defect = _fraction(request["maximum_mass_defect"], budget)
        require(maximum_defect >= 0, "EXCHANGE_MASS_BUDGET")
        mass_checkpoints.append(_mass_checkpoint(start, candidate, reference_total, maximum_defect, budget))
    initial_wire = _wire(candidate)
    channels = {
        "initial": tuple(budget.fraction(abs(c - r)) for c, r in zip(candidate, reference, strict=True)),
        "solver": _ZERO,
        "interface": _ZERO,
    }
    checkpoints = [_checkpoint(reference, candidate, channels, maximum, budget)]
    records, local_errors = [], []
    time = start
    for row in selection:
        row = _fields(row, {"model_digest", "exchange_digest", "start", "finish"}, "EXCHANGE_STAGE_FIELDS")
        left, right = (_fraction(row[key], budget) for key in ("start", "finish"))
        require(time == left < right <= finish, "EXCHANGE_CLOCK_PATH")
        model_pin = row["model_digest"]
        model, model_index = original(model_pin, "scicert-affine-exchange-model/1",
                                     _SCOPE_FIELDS | {"own", "cross", "forcing"})
        require(_scope(model) == scope, "EXCHANGE_MODEL_SCOPE")
        observed, exchange_index = original(
            row["exchange_digest"], "scicert-affine-exchange-observation/1",
            {"clock_digest", "model_digest", "start", "finish", "received", "after"},
        )
        require(observed["clock_digest"] == clock_pin and observed["model_digest"] == model_pin
                and observed["start"] == row["start"] and observed["finish"] == row["finish"],
                "EXCHANGE_OBSERVATION_SCOPE")
        own, cross, forcing = (_pair(model[key], budget, "EXCHANGE_MODEL_ROW")
                               for key in ("own", "cross", "forcing"))
        received = _pair(observed["received"], budget, "EXCHANGE_OBSERVED_INTERFACE")
        after = _pair(observed["after"], budget, "EXCHANGE_CANDIDATE_STATE")
        if requires_conservation:
            # Nonnegative columns summing to one preserve total mass and give
            # an induced L1 norm of one on signed state differences.
            require(all(value >= 0 for value in (*own, *cross))
                    and all(budget.fraction(a + b) == 1
                            for a, b in zip(own, cross[::-1], strict=True))
                    and forcing == _ZERO, "EXCHANGE_CONSERVATIVE_OPERATOR")
            require(all(value >= 0 for value in received), "EXCHANGE_MASS_DOMAIN")
            mass_checkpoints.append(_mass_checkpoint(right, after, reference_total, maximum_defect, budget))
        predicted = _affine(candidate, received, own, cross, forcing, budget)
        residual = tuple(budget.fraction(abs(a - p)) for a, p in zip(after, predicted, strict=True))
        mismatch = tuple(budget.fraction(abs(coefficient * (actual - previous)))
                         for coefficient, actual, previous in zip(cross, received, candidate[::-1], strict=True))
        absolute_own, absolute_cross = tuple(map(abs, own)), tuple(map(abs, cross))
        additions = {"initial": _ZERO, "solver": residual, "interface": mismatch}
        channels = {
            name: _affine(vector, vector[::-1], absolute_own, absolute_cross, additions[name], budget)
            for name, vector in channels.items()
        }
        reference = _affine(reference, reference[::-1], own, cross, forcing, budget)
        candidate, time = after, right
        checkpoints.append(_checkpoint(reference, candidate, channels, maximum, budget))
        records.append({
            "model": model_index, "exchange": exchange_index, "start": format_q(left), "finish": format_q(right),
            "received": _wire(received), "after": _wire(after),
        })
        local_errors.append({"finish": format_q(right), "solver": _wire(residual), "interface": _wire(mismatch)})

    require(time == finish, "EXCHANGE_CLOCK_PATH")
    expected = {"format": PACKET, "clock": clock_index, "initial_source": initial_index,
                "initial_field": initial_wire, "stages": records, "checkpoints": checkpoints}
    generated = canonical(expected, limits)
    if packet is None:
        require(len(generated) <= remaining, "BYTE_LIMIT")
        packet_raw = generated
    else:
        require(canonical(packet, limits) == generated, "EXCHANGE_REPORT_MISMATCH")
    conservation = {}
    if requires_conservation:
        conservation = {"conservation": {
            "unit": scope["unit"],
            "reference_total": format_q(reference_total),
            "maximum_mass_defect": format_q(maximum_defect),
            "maximum_l1_gain": "1/1",
            "checkpoints": mass_checkpoints,
        }}
    return packet_raw, {
        "format": CONSERVATIVE_RESULT if requires_conservation else RESULT,
        "status": "CONDITIONAL_HOST_EXCHANGE_ENCLOSURE",
        "request_digest": adopted_digest, "packet_digest": raw_digest(packet_raw),
        "scope": scope, "clock": clock_index, "initial_source": initial_index,
        "stages": records, "checkpoints": checkpoints, "local_errors": local_errors,
        "maximum_error": request["maximum_error"],
        **conservation,
        "native_kernel_checked": False,
        "continuous_correspondence_established": False,
        "physical_qualification_established": False,
        "not_established": [
            "continuous_well_posedness",
            "long_horizon_or_chaotic_growth",
            "empirical_or_physical_qualification",
        ],
    }
