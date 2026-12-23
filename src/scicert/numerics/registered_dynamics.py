"""Independent workload admission for selected original dynamics profiles."""

from collections.abc import Mapping

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.verifier import json_values
from . import coupled_exchange, multirate_coupling
from .dynamics_certificates import _digest, _fields, verify_dynamics
from .rational import format_q, rational
from .vector_trajectory import _check_vector_trajectory


REQUEST = "scicert-registered-dynamics-request/1"
RESULT = "scicert-registered-dynamics-result/1"
FORMATS = {
    "vector-quadratic": "scicert-dynamics-certificate/0.6",
    "forced-multirate": multirate_coupling.FORCED_MULTIRATE_FORMAT,
    "affine-exchange": coupled_exchange.PACKET,
}
_WORK_FIELDS = {"bytes", "stages", "updates", "observations", "series_terms"}


def _object(value):
    require(type(value) is dict, "REGISTERED_DYNAMICS_WORKLOAD")
    return value


def _list(value):
    require(type(value) is list, "REGISTERED_DYNAMICS_WORKLOAD")
    return value


def _integer(value):
    require(type(value) is int and value >= 0, "REGISTERED_DYNAMICS_WORKLOAD")
    return value


def _work_counts(profile, document):
    if profile == "affine-exchange":
        count = len(_list(document.get("stages")))
        return count, count, len(_list(document.get("checkpoints"))), 0
    if profile == "vector-quadratic":
        count = len(_list(document.get("steps")))
        degree = _integer(_object(document.get("gronwall")).get("series_degree"))
        observations = 1 + len(_list(document.get("events")))
        return count, count * 2, observations, count * (degree + 1)
    source = _object(document.get("source"))
    output = _object(document.get("producer_output"))
    witness = _object(output.get("dynamics_witness"))
    stages = _list(witness.get("stages"))
    degree = _integer(_object(witness.get("gronwall")).get("series_degree"))
    updates = sum(_integer(_object(stage).get("micro_steps")) + 1 for stage in stages)
    observations = len(_list(source.get("observation_times")))
    return len(stages), updates, observations, len(stages) * (degree + 1)


def _exchange_result_radius(outcome, limits):
    return max(
        sum(rational(item, limits.arithmetic_bits) for item in direction)
        for checkpoint in outcome["checkpoints"]
        for direction in zip(*checkpoint["channels"].values(), strict=True)
    )


def verify_registered_dynamics(request_raw: bytes, packet_raw: bytes, *, adopted_digest: str,
                               attachments: Mapping[str, bytes] | None = None,
                               limits: Limits | None = None) -> dict:
    """Check selected raw evidence and admit its actual workload before dispatch."""
    limits = limits or Limits()
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(attachments is None or isinstance(attachments, Mapping), "REGISTERED_DYNAMICS_ATTACHMENTS")
    available = {} if attachments is None else attachments
    byte_count = len(request_raw) + len(packet_raw)
    require(byte_count <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "REGISTERED_DYNAMICS_REQUEST_PIN")
    selection = _object(decode(request_raw, limits))
    profile = selection.get("profile")
    require(type(profile) is str and profile in FORMATS, "REGISTERED_DYNAMICS_PROFILE")
    fields = {"format", "profile", "packet_digest", "maximum_work", "maximum_result_radius"}
    if profile == "affine-exchange":
        fields.add("exchange_request_digest")
    elif profile == "vector-quadratic" and "trajectory_request_digest" in selection:
        fields.add("trajectory_request_digest")
    selection = _fields(selection, fields, "REGISTERED_DYNAMICS_REQUEST")
    require(selection["format"] == REQUEST, "REGISTERED_DYNAMICS_REQUEST")

    maximum = _fields(selection["maximum_work"], _WORK_FIELDS, "REGISTERED_DYNAMICS_LIMIT_FIELDS")
    require(all(type(value) is int and value >= 0 for value in maximum.values()),
            "REGISTERED_DYNAMICS_LIMIT_FIELDS")
    require(byte_count <= maximum["bytes"], "REGISTERED_DYNAMICS_INPUT_BYTES")
    maximum_radius = rational(selection["maximum_result_radius"], limits.input_integer_bits)
    require(maximum_radius >= 0, "REGISTERED_DYNAMICS_ACCURACY")
    require(raw_digest(packet_raw) == selection["packet_digest"], "REGISTERED_DYNAMICS_PACKET_PIN")

    required = {}

    def original(pin):
        nonlocal byte_count
        _digest(pin, "REGISTERED_DYNAMICS_ORIGINAL_DIGEST")
        if pin not in required:
            raw = available.get(pin)
            require(type(raw) is bytes, "REGISTERED_DYNAMICS_ORIGINAL", pin)
            byte_count += len(raw)
            require(byte_count <= limits.bytes, "BYTE_LIMIT")
            require(byte_count <= maximum["bytes"], "REGISTERED_DYNAMICS_INPUT_BYTES")
            require(raw_digest(raw) == pin, "REGISTERED_DYNAMICS_ORIGINAL_PIN", pin)
            required[pin] = raw
        return required[pin]

    if profile == "affine-exchange":
        exchange_pin = selection["exchange_request_digest"]
        exchange_raw = original(exchange_pin)
        exchange_selection = _object(decode(exchange_raw, limits))
        stages = _list(exchange_selection.get("stages"))
        require(len(stages) <= min(maximum["stages"], maximum["updates"]),
                "REGISTERED_DYNAMICS_WORK_LIMIT", "stages")
        for field in ("clock_digest", "initial_source_digest"):
            original(exchange_selection.get(field))
        for stage in stages:
            for key in ("model_digest", "exchange_digest"):
                original(_object(stage).get(key))

    trajectory_request = None
    if "trajectory_request_digest" in selection:
        trajectory_pin = selection["trajectory_request_digest"]
        trajectory_request = original(trajectory_pin)

    document = _object(decode(packet_raw, limits))
    require(document.get("format") == FORMATS[profile], "REGISTERED_DYNAMICS_PROFILE_MISMATCH")
    count, updates, observations, terms = _work_counts(profile, document)
    work = {"bytes": byte_count, "stages": count, "updates": updates,
            "observations": observations, "series_terms": terms}
    for field, value in work.items():
        require(value <= maximum[field], "REGISTERED_DYNAMICS_WORK_LIMIT", field)

    demand_scope = {}
    if profile == "vector-quadratic":
        if trajectory_request is None:
            outcome = verify_dynamics(document)
        else:
            demand, _, outcome = _check_vector_trajectory(
                trajectory_request, packet_raw, trajectory_pin, limits,
            )
            demand_scope = {"trajectory_demand": {
                "digest": trajectory_pin, "final_time": demand["final_time"],
                "endpoint": demand["endpoint"], "maximum_error": demand["maximum_error"],
            }}
        radius = outcome["trajectory_error"]
    elif profile == "forced-multirate":
        outcome = multirate_coupling.verify_forced_multirate_history(document)
        radius = outcome["max_output_radius"]
    else:
        outcome = coupled_exchange.verify_coupled_exchange(
            exchange_raw, packet_raw, adopted_digest=exchange_pin, attachments=required, limits=limits,
        )
        radius = _exchange_result_radius(outcome, limits)
    require(radius <= maximum_radius, "REGISTERED_DYNAMICS_ACCURACY")
    return {
        "format": RESULT, "status": "OPEN",
        "selected_profile": profile, "host_result_status": outcome["status"],
        "request_digest": adopted_digest, "packet_digest": selection["packet_digest"],
        "original_digests": sorted(required),
        "work": work, "maximum_work": maximum,
        "checked_radius": format_q(radius), "maximum_result_radius": selection["maximum_result_radius"],
        "outcome": json_values(outcome),
        **demand_scope,
        "native_kernel_checked": False,
        "installed_resource_measurements_established": False,
        "physical_qualification_established": False,
    }
