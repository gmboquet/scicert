"""Reopen W38 bounded chart transport and the independent unit-reading control."""

from dataclasses import dataclass, replace

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity, registry_identity
from ..core.lean_bridge import LeanInstallation
from ..core.scientific_kernel import replay_physical_chart_declaration
from ..core.scientific_types import decode_declaration, physical_chart_transport
from ..core.source_correspondence import decode_request, require_native_declaration_binding, validate_declaration_request
from ..policy.trust_snapshot import TrustSnapshot
from .geolean_handoff_common import LIMITS, fields, original_reader
from .original_measure_calculation import open_calculation, replay_calculation
from .workload_measurement import _digest


CHECK = "W38-A05"
PREFIX = "release/w38-physical-chart/"
SELECTION_PATH = PREFIX + "selection.json"
SELECTION = "scicert-w38-physical-chart-selection/1"
RESULT = "scicert-w38-physical-chart-replay/1"
INTAKE = "GEOLEAN-IN-W38-A05"
_CODE = "W38_PHYSICAL_CHART"
_CHART_ORIGINALS = ("chart", "request", "domain", "source_frame", "physical_frame")
_OBLIGATIONS = ("source-measure-denotation", "empirical-chart-calibration")


@dataclass(frozen=True, slots=True)
class PhysicalChartApproval:
    """Bind the independently selected proof installation to the original-case selection."""

    selection_sha256: str
    installation: LeanInstallation
    seconds: int
    formal_return_sha256: str | None = None
    calibration_selection_sha256: str | None = None


def _chart_case(selection, dimension, read, limits):
    code = _CODE + "_CHART"
    original = fields(selection, _CHART_ORIGINALS, code)
    pins = tuple(original[role] for role in _CHART_ORIGINALS)
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins), code)
    raw, request_raw, domain, frame, physical = (read(pin, limits.bytes) for pin in pins)
    declaration = decode_declaration(raw, limits=limits)
    request = decode_request(request_raw, source_digest=declaration.source_digest, limits=limits)
    validate_declaration_request(declaration, request)
    bindings = (
        decode_declaration(domain, limits=limits), decode_declaration(frame, limits=limits),
        decode_declaration(physical, limits=limits),
    )
    transport = physical_chart_transport(declaration, *bindings)
    require(transport["tag"] == f"bounded-affine-physical-chart-{dimension}d"
            and transport["jacobian_times_physical_weak_density"] == transport["source_weak_density"]
            and transport["unit_scale_conversion"] is False and transport["empirical_calibration_established"] is False, code)
    return (raw, request_raw, declaration, request), {
        "originals": dict(original), "chart_denotation": declaration.denotation_digest,
        "domain_denotation": bindings[0].denotation_digest,
        "source_frame_denotation": bindings[1].denotation_digest, "physical_frame_denotation": bindings[2].denotation_digest,
        "transport": transport, "remaining_obligations": list(_OBLIGATIONS),
    }


def _unit_case(selection, read, budget):
    code = _CODE + "_UNIT_READING"
    originals, claim, result = open_calculation(selection, read, budget, code=code)
    require(claim["operation"] == "convert" and claim["left"]["unit"]["type"]["kind"] == "point"
            and claim["left"]["unit"] != claim["result"]["unit"], code)
    return originals, {**result, "fixed_reference_only": True}


def revalidate_physical_chart(artifacts, *, approval, candidate, trust, now, max_age):
    """Select two original chart contexts and a distinct fixed-reference program."""
    native = approval if type(approval) is PhysicalChartApproval else None
    adopted_digest = native.selection_sha256 if native is not None else approval
    require(_digest(adopted_digest), "SCOPED_HOST_APPROVAL_REQUIRED")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    raw = artifacts.get(SELECTION_PATH)
    require(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == adopted_digest,
            _CODE + "_SELECTION_PIN")
    selected = fields(decode(raw, LIMITS), ("format", "candidate", "charts", "unit_reading", "proof_environment"),
                      _CODE + "_SELECTION")
    require(raw == canonical(selected, LIMITS) and selected["format"] == SELECTION and selected["candidate"] == candidate
            and (candidate["build_digest"], candidate["registry_digest"]) == (build_identity(), registry_identity()),
            _CODE + "_CANDIDATE")
    env = selected["proof_environment"]
    blocked = trust.withdrawn | trust.advisories
    require(_digest(env) and blocked.isdisjoint({env, adopted_digest, trust.identity(), *candidate.values()}),
            _CODE + "_RESTRICTED")
    budget = Budget(LIMITS)
    if native is not None:
        require(type(native.installation) is LeanInstallation and type(native.seconds) is int and 0 < native.seconds <= 3600
                and native.installation.proof_environment.identity == env
                and native.installation.compiler_digest not in blocked, _CODE + "_ENVIRONMENT")
        budget = Budget(replace(LIMITS, seconds=native.seconds))
    consumed = {SELECTION_PATH}

    def original(pin):
        path = PREFIX + "objects/" + pin.removeprefix("sha256:")
        value = artifacts[path]
        consumed.add(path)
        return value

    read = original_reader(original, blocked, prefix=_CODE)
    charts = fields(selected["charts"], ("2d", "3d"), _CODE + "_CHARTS")
    records, cases = {}, {}
    for role, dimension in (("2d", 2), ("3d", 3)):
        records[role], cases[role] = _chart_case(charts[role], dimension, read, budget.limits)
    program, reading = _unit_case(selected["unit_reading"], read, budget)
    require({path for path in artifacts if path.startswith(PREFIX)} == consumed, _CODE + "_CLOSURE")

    if native is not None:
        install = native.installation
        with install.session(budget):
            for role, record in records.items():
                result = replay_physical_chart_declaration(*record, install, budget=budget)
                require_native_declaration_binding(result, *record[2:], environment=env, compiler=install.compiler_digest)
                evidence = result["kernel_evidence"]
                require(all(evidence[key] is True for key in ("accepted", "kernel_checked", "per_input_kernel_proof"))
                        and blocked.isdisjoint((evidence["proof_source_sha256"], evidence["proof_object_sha256"])),
                        _CODE + "_NATIVE_CHART")
                # The release digest covers proof evidence, excluding raw compiler diagnostics and elapsed time.
                bound_evidence = {key: value for key, value in evidence.items()
                                  if key not in {"elapsed_seconds", "input_diagnostics", "method_compilations"}}
                bound_evidence["method_compilations"] = [
                    {key: value for key, value in row.items() if key != "diagnostics"}
                    for row in evidence["method_compilations"]
                ]
                cases[role]["native"] = {**result, "kernel_evidence": bound_evidence}
            reading["native"] = replay_calculation(program, reading, install, budget, blocked,
                                                    code=_CODE + "_NATIVE_UNIT_READING")
    return {
        "format": RESULT, "candidate": dict(candidate), "selection_sha256": adopted_digest,
        "charts": cases, "unit_reading": reading, "proof_environment_sha256": env,
        "formal_intake": INTAKE, "kernel_checked": native is not None,
        "empirical_calibration_established": False, "full_measure_integral_semantics_established": False,
    }, tuple(sorted(consumed))
