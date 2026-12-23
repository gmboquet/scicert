"""Exact two-store balances under an independently selected finite rate law."""

from collections import defaultdict
from fractions import Fraction

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..language.v1.stochastic import FiniteLaw
from .dynamics_certificates import _fields
from .rational import format_q, rational


MODEL = "scicert-stochastic-two-store-model/1"
REQUEST = "scicert-stochastic-two-store-request/1"
REPORT = "scicert-stochastic-two-store-report/1"
RESULT = "scicert-stochastic-two-store-result/1"
_STATES = ("surface", "groundwater")


def _volumes(initial, rate, duration, budget):
    transfer = budget.fraction(rate * duration)
    return budget.fraction(initial[0] - transfer), budget.fraction(initial[1] + transfer)


def _check_law(law, initial, duration, at, selected_state, threshold, budget):
    original_rows = []
    masses = defaultdict(Fraction)
    for atom in law.atoms:
        require(type(atom.value) is Fraction, "STOCHASTIC_STORAGE_RATE_TYPE")
        rate = atom.value
        closing = _volumes(initial, rate, duration, budget)
        # Each store is affine between the initial and closing stocks.
        require(all(value >= 0 for value in closing), "STOCHASTIC_STORAGE_NEGATIVE_STOCK")
        observed = _volumes(initial, rate, at, budget)
        value = observed[selected_state]
        masses[value] = budget.fraction(masses[value] + atom.mass)
        original_rows.append({
            "rate_m3_per_s": format_q(rate),
            "mass": format_q(atom.mass),
            "volume_at_target_m3": dict(zip(_STATES, map(format_q, observed), strict=True)),
            "closing_volume_m3": dict(zip(_STATES, map(format_q, closing), strict=True)),
        })

    mean = event_mass = Fraction(0)
    distribution = []
    for value, mass in sorted(masses.items()):
        mean = budget.fraction(mean + value * mass)
        if value >= threshold:
            event_mass = budget.fraction(event_mass + mass)
        distribution.append({"volume_m3": format_q(value), "mass": format_q(mass)})
    return {
        "conditional_states": original_rows,
        "distribution": distribution,
        "mean_m3": format_q(mean),
        "probability_at_or_above_minimum": format_q(event_mass),
        "constant_total_m3": format_q(budget.fraction(sum(initial))),
    }


def verify_stochastic_storage(request_raw: bytes, packet_raw: bytes, model_raw: bytes, *,
                              adopted_digest: str, limits: Limits | None = None) -> dict:
    """Recompute one exact observable under the complete declared rate law."""
    originals = (request_raw, packet_raw, model_raw)
    require(all(type(raw) is bytes for raw in originals), "BYTE_INPUT_REQUIRED")
    budget = Budget(limits)
    limits = budget.limits
    require(sum(map(len, originals)) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "STOCHASTIC_STORAGE_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {"format", "model_digest", "closed_interval_s", "target"},
                      "STOCHASTIC_STORAGE_REQUEST_FIELDS")
    packet = _fields(decode(packet_raw, limits), {"format", "request_digest", "report"},
                     "STOCHASTIC_STORAGE_REPORT_FIELDS")
    model = _fields(decode(model_raw, limits), {"format", "closed_interval_s", "initial_volume_m3", "rate_law"},
                    "STOCHASTIC_STORAGE_MODEL_FIELDS")
    require(request["format"] == REQUEST and packet["format"] == REPORT and model["format"] == MODEL,
            "STOCHASTIC_STORAGE_FORMAT")
    require(packet["request_digest"] == adopted_digest, "STOCHASTIC_STORAGE_PACKET_PIN")
    require(raw_digest(model_raw) == request["model_digest"], "STOCHASTIC_STORAGE_MODEL_PIN")
    interval = request["closed_interval_s"]
    require(type(interval) is list and len(interval) == 2 and interval == model["closed_interval_s"],
            "STOCHASTIC_STORAGE_INTERVAL")
    bits = min(256, limits.input_integer_bits)
    start, finish = (rational(value, bits) for value in interval)
    require(start < finish, "STOCHASTIC_STORAGE_INTERVAL")
    initial_values = _fields(model["initial_volume_m3"], set(_STATES), "STOCHASTIC_STORAGE_INITIAL")
    initial = tuple(rational(initial_values[state], bits) for state in _STATES)
    require(all(value >= 0 for value in initial), "STOCHASTIC_STORAGE_INITIAL")

    target = _fields(request["target"], {"state", "at_s", "minimum_m3"}, "STOCHASTIC_STORAGE_TARGET")
    at = rational(target["at_s"], bits)
    require(target["state"] in _STATES and start <= at <= finish, "STOCHASTIC_STORAGE_TARGET")
    threshold = rational(target["minimum_m3"], bits)
    law = FiniteLaw.from_document(model["rate_law"])
    report = _check_law(law, initial, budget.fraction(finish - start), budget.fraction(at - start),
                        _STATES.index(target["state"]), threshold, budget)
    require(canonical(packet["report"], limits) == canonical(report, limits), "STOCHASTIC_STORAGE_REPORT_MISMATCH")
    return {
        "format": RESULT,
        "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "model_digest": request["model_digest"],
        "rate_law_digest": law.identity,
        "closed_interval_s": interval,
        "target": target,
        "report": report,
        "native_kernel_checked": False,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
