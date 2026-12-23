"""Bind a measured verifier workload to one independently reviewed empirical member."""

from fractions import Fraction

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import require_independent_reviewer
from ..evidence.geolean_handoff_common import LIMITS, authenticate, fields
from ..evidence.scientific_chain_local_replay import EMPIRICAL_REPLAY_CAPTURE, _EMPIRICAL_OUTPUTS
from ..evidence.workload_measurement import _digest, _protocol, validate_workload_report
from ..numerics.rational import format_q, rational
from .empirical_generation_tree import FULL_SCOPE_INPUTS, FULL_SCOPE_OUTPUTS, review_process_tree


FORMAT = "scicert-empirical-member-verification-resources/1"
TREE_FORMAT = "scicert-empirical-member-verification-resources/2"
STATEMENT = "scicert-empirical-member-resource-observer-statement/1"
FULL_SCOPE_FORMAT = "scicert-empirical-full-scope-verification-resources/1"
FULL_SCOPE_STATEMENT = "scicert-empirical-full-scope-resource-observer-statement/1"
FULL_SCOPE_TYPE_RESULT = "scicert-empirical-full-scope-type-result/1"
_CODE = "EMPIRICAL_GENERATION_MEMBER_RESOURCES"
_NS_PER_SECOND = 1_000_000_000
_TREE_PINS = ("tree_policy_sha256", "tree_start_sha256", "tree_session_sha256", "tree_terminal_sha256")
_FULL_SCOPE_PINS = (*FULL_SCOPE_INPUTS, *FULL_SCOPE_OUTPUTS, "type_result_sha256")
_TYPE_IDENTITIES = (*FULL_SCOPE_INPUTS, "proof_environment_sha256", "type_binding_source_sha256")


def full_scope_type_result(checked):
    """Produce the stable reference for a prospective measured case."""
    require(type(checked) is dict and checked.get("status") == "VERIFIER_OWNED_EMPIRICAL_THEOREM_TYPES_CHECKED"
            and checked.get("local_kernel_replay_established") is True
            and checked.get("training_credit_authorized") is False
            and all(_digest(checked.get(role)) for role in _TYPE_IDENTITIES), _CODE + "_FULL_SCOPE_TYPE_RESULT")
    return canonical({"format": FULL_SCOPE_TYPE_RESULT, **{role: checked[role] for role in _TYPE_IDENTITIES}}, LIMITS)


def _review_full_scope_artifacts(binding, *, read, implementation, proof_environment):
    code = _CODE + "_FULL_SCOPE_ARTIFACTS"
    capture_raw = read(binding["proof_capture_sha256"], LIMITS.bytes)
    capture = decode(capture_raw, LIMITS)
    type_raw = read(binding["type_receipt_sha256"], LIMITS.bytes)
    checked = decode(type_raw, LIMITS)
    roots = {role: binding[role] for role in ("request_sha256", "return_sha256")}
    roots.update(dict(zip(("checker_sha256", "registry_sha256", "executable_sha256"), implementation, strict=True)),
                 proof_environment_sha256=proof_environment)
    require(type(capture) is dict and canonical(capture, LIMITS) == capture_raw
            and capture.get("format") == EMPIRICAL_REPLAY_CAPTURE
            and capture.get("status") == "FRESH_EMPIRICAL_PROOF_OUTPUTS_CAPTURED"
            and capture.get("local_kernel_replay_established") is capture.get("training_credit_authorized") is False
            and type(checked) is dict and canonical(checked, LIMITS) == type_raw
            and all(capture.get(role) == checked.get(role) == pin for role, pin in roots.items())
            and _digest(capture.get("selected_inputs_sha256"))
            and capture["selected_inputs_sha256"] == checked.get("selected_inputs_sha256")
            and checked.get("capture_sha256") == binding["proof_capture_sha256"]
            and checked.get("proposition_approval_sha256") == binding["proposition_approval_sha256"], code)
    outputs = capture.get("outputs")
    limits = {role: limit for role, limit in _EMPIRICAL_OUTPUTS.values()}
    fields(outputs, limits, code)
    require(all(type(entry) is dict and entry.keys() == {"sha256", "bytes"} and _digest(entry["sha256"])
                and type(entry["bytes"]) is int and 0 < entry["bytes"] <= limits[role] for role, entry in outputs.items())
            and checked.get("outputs") == {role: entry["sha256"] for role, entry in outputs.items()}, code)
    require(read(binding["type_result_sha256"], LIMITS.bytes) == full_scope_type_result(checked), code)


def review_full_scope_resources(observation_pin, attestation_pin, *, binding, shared_tree_inputs=None, **context):
    """Review a full-scope job's signed original record without transferring reward authority."""
    fields(binding, _FULL_SCOPE_PINS, _CODE + "_FULL_SCOPE_BINDING")
    require(all(map(_digest, binding.values())) and len(set(binding.values())) == len(binding)
            and "resource_tree_policy" in context["selected"], _CODE + "_FULL_SCOPE_BINDING")
    return review_member_resources(observation_pin, attestation_pin, full_scope=binding,
                                   shared_tree_inputs=shared_tree_inputs, **context)


def review_member_resources(observation_pin, attestation_pin, *, read, trust, now, max_age, occupied,
                            parties, selected, release, review, reward, verifier, earliest, proof_environment=None,
                            full_scope=None, shared_tree_inputs=None):
    """Reopen one signed cold verifier report and its independently selected resource scope."""
    tree_policy = selected.get("resource_tree_policy")
    observed = fields(decode(read(observation_pin, LIMITS.bytes), LIMITS), (
        "format", "observer", "generation", "reward_contract_sha256", "reward_event_id", "design_sha256",
        "release_sha256", "formal_handoff_sha256", "proof_report_sha256", "checker_build", "registry_sha256",
        "runner_sha256", "protocol_sha256", "workload_report_sha256", "started_at", "finished_at",
        *(_TREE_PINS if tree_policy is not None else ()),
        *(("full_scope",) if full_scope is not None else ()),
    ), _CODE)
    if full_scope is None:
        require(observed["format"] == (TREE_FORMAT if tree_policy is not None else FORMAT), _CODE + "_MEMBER")
    else:
        require(tree_policy is not None and observed["format"] == FULL_SCOPE_FORMAT and observed["full_scope"] == full_scope
                and set(full_scope.values()).isdisjoint(trust.withdrawn | trust.advisories), _CODE + "_FULL_SCOPE_BINDING")
        occupied.update(full_scope.values())
    observed_member = tuple(observed[name] for name in (
        "generation", "reward_contract_sha256", "reward_event_id", "design_sha256", "release_sha256",
        "formal_handoff_sha256", "proof_report_sha256",
    ))
    require(observed_member == (
        selected["generation"], selected["reward_contract"], reward["reward_event_id"], selected["design"],
        selected["release"], review["formal_handoff_sha256"], review["proof_report_sha256"],
    ), _CODE + "_MEMBER")
    implementation = (observed["checker_build"], observed["registry_sha256"], observed["runner_sha256"])
    require(all(map(_digest, implementation)) and implementation == (
        verifier.checker_sha256, verifier.registry_sha256, verifier.executable_sha256,
    ) and set(implementation).isdisjoint(trust.withdrawn | trust.advisories), _CODE + "_VERIFIER")
    protocol_pin, report_pin = observed["protocol_sha256"], observed["workload_report_sha256"]
    require(all(map(_digest, (protocol_pin, report_pin))) and protocol_pin != report_pin
            and occupied.isdisjoint((protocol_pin, report_pin)), _CODE + "_ORIGINALS")
    occupied.update((protocol_pin, report_pin))
    issuers, observer = trust.issuers, observed["observer"]
    require(type(observer) is str and observer in issuers
            and issuers[observer]["valid_from"] <= now <= issuers[observer]["valid_until"], _CODE + "_OBSERVER")
    require_independent_reviewer(issuers, observer, *parties)
    statement = {"format": STATEMENT if full_scope is None else FULL_SCOPE_STATEMENT, "observation_sha256": observation_pin}
    issued, signed = authenticate(attestation_pin, statement, signer=observer, purpose="origin", subject=observation_pin,
                                  trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_CODE)
    started, finished = (observed[name] for name in ("started_at", "finished_at"))
    require(type(started) is int and type(finished) is int and earliest <= started <= finished <= issued,
            _CODE + "_CHRONOLOGY")

    protocol = read(protocol_pin, LIMITS.bytes)
    plan = _protocol(protocol, protocol_pin)
    require(plan["task"] == reward["task_id"] and len(plan["cases"]) == 1, _CODE + "_PROTOCOL")
    case, = plan["cases"]
    selected_input, selected_result = ((release["packet_sha256"], review["proof_report_sha256"]) if full_scope is None
                                       else (full_scope["request_sha256"], full_scope["type_result_sha256"]))
    require(case["role"] == "verifier" and case["input"] == selected_input
            and case["implementation"] == selected["resource_job_implementation"]
            and case["sessions"] == 1 and case["warm_repetitions"] == 0, _CODE + "_PROTOCOL")
    report = validate_workload_report(protocol, adopted_digest=protocol_pin, report=read(report_pin, LIMITS.bytes))
    attempt, = report["attempts"]
    startup, = report["startups"]
    require(startup["status"] == "READY" and attempt["status"] == "COMPLETED"
            and attempt["result_digest"] == selected_result, _CODE + "_RESULT")
    wall = startup["elapsed_ns"] + attempt["parent_ns"]
    require(0 < attempt["wall_time_ns"] <= attempt["parent_ns"]
            and wall <= (finished - started + 1) * _NS_PER_SECOND, _CODE + "_CHRONOLOGY")
    worker_peak = attempt["worker_rss_high_water_bytes"]
    require(worker_peak is None or worker_peak > 0, _CODE + "_MEMORY")
    seconds = Fraction(wall, _NS_PER_SECOND)
    budget = reward["resource_budget"]
    recorded = {
        "observation_sha256": observation_pin, "observer": observer, "issued_at": issued, **signed,
        "protocol_sha256": protocol_pin, "workload_report_sha256": report_pin, "job_implementation": case["implementation"],
        "observed_cold_seconds": format_q(seconds),
        "worker_rss_high_water_bytes": worker_peak,
    }
    if full_scope is not None:
        _review_full_scope_artifacts(full_scope, read=read, implementation=implementation, proof_environment=proof_environment)
        recorded["recorded_full_scope"] = dict(full_scope)
    else:
        recorded["recorded_proof_report_sha256"] = attempt["result_digest"]
    if tree_policy is not None:
        require(observed["tree_policy_sha256"] == tree_policy and case["reference"] == attempt["result_digest"]
                and report["host"]["system"] == "Linux", _CODE + "_TREE_SELECTION")
        aggregate = review_process_tree(observed, case=case, attempt=attempt, cold_wall=wall, budget=budget,
                                        proof_environment=proof_environment, read=read, occupied=occupied, full_scope=full_scope,
                                        shared_inputs=shared_tree_inputs if full_scope is not None else None)
        return {**recorded, **aggregate}

    limits_exceeded = []
    if seconds > rational(budget["maximum_seconds"]):
        limits_exceeded.append("EXECUTION_TIME_BUDGET_EXCEEDED")
    if worker_peak is not None and worker_peak > budget["maximum_memory_bytes"]:
        limits_exceeded.append("EXECUTION_MEMORY_BUDGET_EXCEEDED")
    return {
        **recorded,
        "status": "RESOURCE_LIMIT_EXCEEDED" if limits_exceeded else "PROCESS_TREE_MEMORY_UNESTABLISHED",
        "elapsed_scope": "WORKER_START_AND_COLD_VERIFIER_ATTEMPT",
        "memory_scope": "SINGLE_WORKER_HIGH_WATER_EXCLUDES_DESCENDANTS", "limits_exceeded": limits_exceeded,
        "resource_budget_established": False,
    }
