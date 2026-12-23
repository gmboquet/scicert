"""Prepare original, separately identified solver error channels for formal intake."""

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import reading, unit
from ..numerics.rational import format_q
from ..numerics.solver_certificates import contract as solver_contract
from .geolean_handoff_common import _NAME, fields, original_reader
from .solver_intake import SELECTION as SOLVER_SELECTION, _selected_certificate
from .workload_measurement import _protocol, validate_workload_report


REQUEST = "scicert-solver-error-budget-request/1"
TARGET = "scicert-solver-error-budget-target/1"
CHANNELS = "scicert-solver-error-channel-evidence/1"
REFERENCE = "scicert-solver-error-budget-reference/1"
PROOF_INPUT = "scicert-solver-error-budget-proof-input/1"
_SCOPE_KEYS = ("model_sha256", "target_sha256", "solver_selection_sha256")
_PREFIX = "SOLVER_ERROR_BUDGET"


def _selected_resources(selection, solver_pin, read, limits):
    if selection is None:
        return {"status": "MISSING", "failures": []}
    resource = fields(selection, ("protocol_sha256", "report_sha256"), _PREFIX + "_RESOURCE")
    protocol_pin = resource["protocol_sha256"]
    protocol_raw = read(protocol_pin, limits.bytes)
    plan = _protocol(protocol_raw, protocol_pin)
    require(plan["task"] == "W41-A03"
            and all(case["role"] == "verifier" and case["input"] == solver_pin for case in plan["cases"]),
            _PREFIX + "_RESOURCE_SCOPE")
    report = validate_workload_report(
        protocol_raw, adopted_digest=protocol_pin, report=read(resource["report_sha256"], limits.bytes),
    )
    reference = {case["id"]: case["reference"] for case in plan["cases"]}
    failures = []
    for row in report["attempts"]:
        status = row["status"]
        if status == "COMPLETED" and row["result_digest"] == reference[row["case"]]:
            continue
        failures.append({
            "case": row["case"], "session": row["session"], "iteration": row["iteration"],
            "phase": row["phase"], "status": status,
            "diagnostic": "RESULT_DIGEST_MISMATCH" if status == "COMPLETED" else row["diagnostic"],
        })
    return {
        "status": "MEASUREMENTS_RETAINED", **resource,
        "targets": report["summary"]["targets"], "failures": failures,
    }


def _checked_entries(entries, target_type, read, budget):
    channels = solver_contract()["error_channels"]
    fields(entries, channels, _PREFIX + "_CHANNEL_ROSTER")
    normalized = {}
    for name in channels:
        row = entries[name]
        require(type(row) is dict, _PREFIX + "_CHANNEL", name)
        status = row.get("status")
        if status == "unresolved":
            fields(row, ("status", "reason"), _PREFIX + "_OPEN_CHANNEL")
            require(type(row["reason"]) is str and bool(row["reason"].strip()),
                    _PREFIX + "_OPEN_CHANNEL", name)
            normalized[name] = row
            continue

        fields(row, ("status", "difference", "radius", "theorem", "proof_sha256"),
               _PREFIX + "_CHANNEL")
        require(status in ("bounded", "exact_zero"), _PREFIX + "_CHANNEL_STATUS", name)
        require(type(row["theorem"]) is str and _NAME.fullmatch(row["theorem"]) is not None,
                _PREFIX + "_THEOREM", name)
        read(row["proof_sha256"], budget.limits.bytes)
        difference_type, difference = reading(row["difference"], budget)
        radius_type, radius = reading(row["radius"], budget)
        require(difference_type == radius_type == ("difference", target_type[1], None),
                _PREFIX + "_CHANNEL_UNITS", name)
        if status == "exact_zero":
            require(difference == radius == 0, _PREFIX + "_ZERO_PROOF", name)
        else:
            require(radius > 0 and abs(difference) <= radius, _PREFIX + "_CHANNEL_RADIUS", name)
        normalized[name] = {
            "status": status, "difference": format_q(difference), "radius": format_q(radius),
            "proof_sha256": row["proof_sha256"], "theorem": row["theorem"],
        }
    return normalized


def prepare_solver_error_budget(request_raw, original, *, adopted_digest, budget=None):
    """Resolve the original seven-channel roster, reference and measured inputs."""
    return _prepare_solver_error_budget(request_raw, original, adopted_digest, budget or Budget())


def _prepare_solver_error_budget(request_raw, original, adopted_digest, budget, certificate=None):
    limits = budget.limits
    require(callable(original) and type(request_raw) is bytes, _PREFIX + "_ORIGINAL_REQUEST")
    require(len(request_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, _PREFIX + "_REQUEST_PIN")
    request = fields(decode(request_raw, limits), (
        "format", *_SCOPE_KEYS, "channels_sha256", "reference_sha256", "resource_measurement",
    ), _PREFIX + "_REQUEST")
    require(request["format"] == REQUEST, _PREFIX + "_REQUEST")
    scope = {key: request[key] for key in _SCOPE_KEYS}
    read = original_reader(original, (), prefix=_PREFIX)
    model_pin, target_pin, solver_pin = (scope[key] for key in _SCOPE_KEYS)
    read(model_pin, limits.bytes)
    solver_raw = read(solver_pin, limits.bytes)
    solver_selection = fields(decode(solver_raw, limits), ("format", "packet_sha256", "request_sha256"),
                              _PREFIX + "_SOLVER_SELECTION")
    packet_pin, solve_request_pin = (solver_selection[key] for key in ("packet_sha256", "request_sha256"))
    packet = read(packet_pin, limits.bytes)
    solver_request = read(solve_request_pin, limits.bytes)
    if certificate is None:
        # This host projection reopens sparse numerical originals without
        # rendering them as native Lean source. Proof authority is separate.
        _, certificate = _selected_certificate(solver_raw, packet, solver_request, solver_pin, budget,
                                               native_source_limit=False)
    else:
        require(solver_selection["format"] == SOLVER_SELECTION and certificate.packet == packet
                and certificate.request == solver_request, _PREFIX + "_SOLVER_SCOPE")
    numerical = certificate.outcome()

    target = fields(decode(read(target_pin, limits.bytes), limits), (
        "format", "model_sha256", "solver_selection_sha256", "selector", "unit",
    ), _PREFIX + "_TARGET")
    require(target["format"] == TARGET and target["model_sha256"] == model_pin
            and target["solver_selection_sha256"] == solver_pin, _PREFIX + "_TARGET_SCOPE")
    target_type, _, _ = unit(target["unit"], budget)
    selector = target["selector"]
    claim = certificate.claim()
    if type(selector) is dict and selector.get("kind") == "coordinate/v1":
        fields(selector, ("kind", "index"), _PREFIX + "_SELECTOR")
        require(type(selector["index"]) is int and 0 <= selector["index"] < len(claim["candidate"]),
                _PREFIX + "_SELECTOR")
    else:
        require(selector == {"kind": "affine/v1"} and claim["qoi"] is not None, _PREFIX + "_SELECTOR")

    channel_source = fields(decode(read(request["channels_sha256"], limits.bytes), limits),
                            ("format", "scope", "channels"), _PREFIX + "_CHANNEL_SOURCE")
    require(channel_source["format"] == CHANNELS and channel_source["scope"] == scope,
            _PREFIX + "_CHANNEL_SCOPE")
    proof_reader = original_reader(original, {
        adopted_digest, model_pin, target_pin, solver_pin, packet_pin, solve_request_pin,
        request["channels_sha256"], request["reference_sha256"],
    }, prefix=_PREFIX)
    entries = _checked_entries(channel_source["channels"], target_type, proof_reader, budget)

    reference_pin = request["reference_sha256"]
    reference = None
    if reference_pin is not None:
        source = fields(decode(read(reference_pin, limits.bytes), limits),
                        ("format", "scope", "reading"), _PREFIX + "_REFERENCE")
        require(source["format"] == REFERENCE and source["scope"] == scope, _PREFIX + "_REFERENCE_SCOPE")
        reference_type, value = reading(source["reading"], budget)
        require(reference_type == target_type, _PREFIX + "_REFERENCE_UNITS")
        reference = format_q(value)
    return {
        "format": PROOF_INPUT,
        "request_sha256": adopted_digest,
        "scope": scope,
        "channels_sha256": request["channels_sha256"],
        "solver": {"packet_sha256": packet_pin, "request_sha256": solve_request_pin, "claim": claim,
                   "algebraic_radius": numerical["algebraic_radius"], "residual_squared": numerical["residual_squared"]},
        "target": target,
        "channels": entries,
        "reference_sha256": reference_pin,
        "reference_value": reference,
        "unresolved_channels": [name for name, entry in entries.items() if entry["status"] == "unresolved"],
        "resources": _selected_resources(request["resource_measurement"], solver_pin, read, limits),
        "formal_intake": "GEOLEAN-IN-W41-A03",
        "required_theorem": "GeoLean.General.CheckedSolverErrorBudget.sound",
        "proof_premises_checked": False,
        "resource_qualification_established": False,
    }
