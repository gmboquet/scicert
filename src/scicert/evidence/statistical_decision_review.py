"""Review signed original scientific decisions under a separately selected host context."""

import argparse
from io import BytesIO
from pathlib import Path
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.store import ContentStore
from ..policy.trust_snapshot import read_trust_snapshot
from .attestations import require_independent_reviewer
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, authenticate, fields, original_reader
from .host_originals import HostOriginals
from .workload_measurement import _digest


_ROLES = ("validity", "reward", "transition")
_POLICIES = {"validity": "formal_policy", "reward": "reward_policy", "transition": "transition_policy"}
_DISPOSITIONS = {
    "validity": ("VALID", "INVALID", "OPEN"),
    "reward": ("ELIGIBLE", "INELIGIBLE", "OPEN"),
    "transition": ("AUTHORIZED", "DECLINED", "OPEN"),
}
GAIN_SELECTION = "scicert-measured-gain-authority-selection/1"
GAIN_DECISION = "scicert-measured-gain-authority-decision/1"
GAIN_RESULT = "scicert-measured-gain-authority-result/1"
_GAIN = "MEASURED_GAIN_AUTHORITY"
SCHEDULE_SELECTION = "scicert-registered-scientific-schedule-selection/1"
SCHEDULE_METHOD = "scicert-authored-scientific-schedule/1"
SCHEDULE_REGISTRATION = "scicert-scientific-schedule-registration/1"
SCHEDULE_EXECUTION = "scicert-scientific-schedule-execution/1"
SCHEDULE_RESULT = "scicert-registered-scientific-schedule-result/1"
COUPLED_REGISTRATION = "scicert-coupled-statistical-schedule-registration/1"
COUPLED_EXECUTION = "scicert-coupled-statistical-schedule-execution/1"
COUPLED_PROOF_REGISTRATION = "scicert-coupled-statistical-schedule-registration/2"
COUPLED_PROOF_EXECUTION = "scicert-coupled-statistical-schedule-execution/2"
STATIC_PUBLICATION_REGISTRATION = "scicert-static-schedule-publication-registration/1"
STATIC_PUBLICATION_EXECUTION = "scicert-static-schedule-publication-execution/1"
COUPLED_KIND = "moving_box_ensemble"
_SCHEDULE = "REGISTERED_SCIENTIFIC_SCHEDULE"
_COUNTERS = ("wall_time_ns", "cpu_time_ns", "peak_memory_bytes", "input_bytes")


def _candidate():
    return {"checker_build": build_identity(), "registry_digest": registry_identity()}


def _host_context(selection_raw, expected_format, names, *, adopted_digest, trust_raw, trust_sha256, original,
                  now, max_age, prefix):
    require(type(selection_raw) is bytes and raw_digest(selection_raw) == adopted_digest, prefix + "_SELECTION")
    selected = fields(decode(selection_raw, LIMITS), ("format", "candidate", *names), prefix + "_SELECTION")
    require(selected["format"] == expected_format and selected["candidate"] == _candidate(), prefix + "_CANDIDATE")
    require(type(trust_raw) is bytes and len(trust_raw) <= LIMITS.bytes and raw_digest(trust_raw) == trust_sha256,
            prefix + "_TRUST")
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=prefix + "_TRUST")
    require(trust.fresh(now, max_age), prefix + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    reserved = {adopted_digest, trust_sha256, trust.identity(), *selected["candidate"].values()}
    require(reserved.isdisjoint(blocked), prefix + "_RESTRICTED")
    return selected, trust, original_reader(original, blocked, prefix=prefix), reserved


def _reserve(pins, occupied, prefix):
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins) and occupied.isdisjoint(pins), prefix + "_ALIASES")
    occupied.update(pins)


def _signers(trust, enrolled, reviewers, prefix):
    issuers = trust.issuers
    require(all(type(name) is str and name in issuers for name in (*enrolled, *reviewers)), prefix + "_ISSUERS")
    for name in (*enrolled, *reviewers):
        key = issuers[name]["public_key"]
        require({name, "issuer:" + name, key, "issuer-key:" + key, raw_digest(bytes.fromhex(key))}
                .isdisjoint(trust.withdrawn | trust.advisories), prefix + "_RESTRICTED")
    for index, signer in enumerate(reviewers):
        require_independent_reviewer(issuers, signer, *enrolled, *reviewers[:index])


def gain_decision_statement(role, original_sha256):
    """Return the detached signing body for one independently selected decision original."""
    return {"format": "scicert-measured-gain-authority-statement/1", "role": role,
            "decision_sha256": original_sha256}


def review_measured_gain_authority(selection_raw, *, adopted_digest, trust_raw, trust_sha256, original, now, max_age):
    """Authenticate separate decisions for the same exact matched-budget comparison."""
    from .measured_gain_arms import review_original_measured_gain

    selected, trust, read, occupied = _host_context(
        selection_raw, GAIN_SELECTION, ("binding", "decisions", "operators"), adopted_digest=adopted_digest,
        trust_raw=trust_raw, trust_sha256=trust_sha256, original=original, now=now, max_age=max_age, prefix=_GAIN,
    )
    roots = fields(selected["binding"], ("request", "result", "discovery_registration", "confirmation_registration",
                                         "conditional_report"), _GAIN + "_BINDING")
    operators = fields(selected["operators"], ("baseline", "candidate", "evaluator"), _GAIN + "_OPERATORS")
    decisions = fields(selected["decisions"], _ROLES, _GAIN + "_DECISIONS")
    for pin in decisions.values():
        fields(pin, ("document", "attestation", "signer"), _GAIN + "_DECISIONS")
    _reserve([*roots.values(), *(item[key] for item in decisions.values() for key in ("document", "attestation"))],
             occupied, _GAIN)
    _signers(trust, list(operators.values()), [decisions[role]["signer"] for role in _ROLES], _GAIN)

    # Authenticate the decision subjects before reading the comparison's referenced observations.
    context = {"candidate": selected["candidate"], "binding": roots, "operators": operators}
    records, preceding = {}, {}
    for role in _ROLES:
        chosen = decisions[role]
        pin = chosen["document"]
        body = fields(decode(read(pin, LIMITS.bytes), LIMITS),
                      ("format", "role", "context", "prior", "disposition", "policy", "evidence", "checkpoint"),
                      _GAIN + "_DECISION")
        require(body["format"] == GAIN_DECISION and body["role"] == role and body["context"] == context
                and body["prior"] == preceding and body["disposition"] in _DISPOSITIONS[role]
                and _digest(body["policy"]) and (body["checkpoint"] is None) == (role != "transition"),
                _GAIN + "_DECISION")
        evidence = body["evidence"]
        require(type(evidence) is list and 0 < len(evidence) <= 32 and all(map(_digest, evidence))
                and len(set(evidence)) == len(evidence), _GAIN + "_EVIDENCE")
        issued, material = authenticate(
            chosen["attestation"], gain_decision_statement(role, pin), subject=pin, signer=chosen["signer"],
            purpose="protocol-commitment" if role == "transition" else "review", trust=trust, now=now,
            max_age=max_age, read=read, occupied=occupied, prefix=_GAIN,
        )
        records[role] = {"decision_sha256": pin, "issuer": chosen["signer"], "issued_at": issued,
                         "disposition": body["disposition"], "policy": body["policy"], "evidence": evidence,
                         "checkpoint": body["checkpoint"],
                         **material}
        preceding[role] = pin

    request_raw, result_raw = (read(roots[key], LIMITS.bytes) for key in ("request", "result"))
    request, envelope = (decode(raw, LIMITS) for raw in (request_raw, result_raw))
    require(type(request) is dict and type(request.get("discovery")) is dict
            and type(envelope) is dict and type(envelope.get("confirmation")) is dict, _GAIN + "_CONFIRMATION")
    for role, record in records.items():
        policy = fields(request.get(_POLICIES[role]), ("sha256", "bytes"), _GAIN + "_POLICY")
        require(record["policy"] == policy["sha256"] and type(policy["bytes"]) is int
                and len(read(record["policy"], LIMITS.bytes)) == policy["bytes"], _GAIN + "_POLICY")
    receipt = review_original_measured_gain(request_raw, result_raw, request_pin=roots["request"],
                                            registration_pin=roots["discovery_registration"], originals=read)
    require(receipt["confirmation"]["registration_sha256"] == roots["confirmation_registration"]
            and raw_digest(canonical(receipt, LIMITS)) == roots["conditional_report"], _GAIN + "_BINDING")
    validity, reward, transition = (records[role] for role in _ROLES)
    latest = max(row["recorded"] for row in envelope["confirmation"]["trial"]["pair"].values())
    require(latest <= validity["issued_at"] <= reward["issued_at"] <= transition["issued_at"], _GAIN + "_CHRONOLOGY")
    registration = request["discovery"]["registration"]
    baseline, proposed = (registration[role]["sha256"] for role in ("baseline", "candidate"))
    approved = transition["disposition"] == "AUTHORIZED"
    require(transition["checkpoint"] == {"active": baseline, "proposed": proposed, "rollback": baseline},
            _GAIN + "_CHECKPOINT")
    require((reward["disposition"] != "ELIGIBLE" or validity["disposition"] == "VALID")
            and (not approved or (validity["disposition"] == "VALID" and reward["disposition"] == "ELIGIBLE"
                                  and receipt["conditional_gain_verdict"] == "met")), _GAIN + "_PREREQUISITE")
    for record in records.values():
        for pin in record["evidence"]:
            read(pin)
    require(selected["candidate"] == _candidate(), _GAIN + "_CANDIDATE")
    return {"format": GAIN_RESULT, "status": "OPEN", "selection_sha256": adopted_digest, **context,
            "current_trust_sha256": trust_sha256, "conditional_comparison": receipt, "decisions": records,
            "independent_sampling_established": False, "training_credit_authorized": False,
            "checkpoint_transition_applied": False}


def schedule_method_document(selection, initial_field):
    """Encode the authored plan before the request points to that exact method original."""
    return {"format": SCHEDULE_METHOD, "kind": selection["kind"], "initial_field": initial_field,
            "authored_plan": {key: value for key, value in selection.items() if key not in ("format", "method", "kind")}}


def schedule_statement(role, original_sha256):
    return {"format": "scicert-scientific-schedule-authority-statement/1", "role": role,
            "original_sha256": original_sha256}


def _counters(value):
    fields(value, _COUNTERS, _SCHEDULE + "_RESOURCES")
    require(all(type(value[key]) is int and 0 <= value[key] < 2**63 for key in _COUNTERS), _SCHEDULE + "_RESOURCES")
    return value


def _review_schedule_documents(registration, execution, read):
    from .scientific_schedule import verify_scientific_schedule

    schedule_raw, method_raw = (read(registration[key], LIMITS.bytes) for key in ("selection", "method"))
    report_raw = read(execution["report"], LIMITS.bytes)
    schedule, report = decode(schedule_raw, LIMITS), decode(report_raw, LIMITS)
    require(all(type(row) is dict and row.get("kind") == registration["kind"] for row in (schedule, report)),
            _SCHEDULE + "_METHOD")
    temporal = registration["kind"] == "temporal"
    require(method_raw == canonical(schedule_method_document(schedule, report.get("initial_field") if temporal else None),
                                    LIMITS), _SCHEDULE + "_METHOD")

    class SelectedOriginals(dict):
        def __missing__(self, pin):
            return read(pin)

    checked = verify_scientific_schedule(
        schedule_raw, report_raw, adopted_digest=registration["selection"], adopted_kind=registration["kind"],
        method_digest=registration["method"], attachments=SelectedOriginals(),
    )
    work = checked["checked"]["attempts"]["work"] if temporal else None
    require(execution["scheduler_work"] == work, _SCHEDULE + "_WORK")
    return {"authored_method_sha256": registration["method"], "conditional_schedule": checked}


def _review_coupled_publication(path, registration, execution, trust, history_installation):
    from ..language.v1.moving_box_ensemble_publication import (
        review_moving_box_ensemble_proof_inputs, review_moving_box_ensemble_publication,
    )

    options = {
        "adopted_manifest_sha256": execution["publication"], "adopted_source_sha256": registration["source"],
        "adopted_request_sha256": registration["request"], "binding": registration["binding"],
        "expected_execution": {"packet_sha256": execution["packet"], "workflow_sha256": execution["workflow"],
                               "sampling_request_sha256": registration["sampling_request"],
                               "production_work": execution["scheduler_work"]},
        "restricted": trust.withdrawn | trust.advisories,
    }
    if registration["format"] == COUPLED_PROOF_REGISTRATION:
        proof_inputs = review_moving_box_ensemble_proof_inputs(
            path, adopted_proof_manifest_sha256=execution["proof_manifest"],
            adopted_proof_request_sha256=execution["proof_request"],
            case_source_digests=registration["case_sources"], history_binding=registration["history_binding"],
            include_history_correspondence=history_installation is not None, history_installation=history_installation,
            **options,
        )
        checked = proof_inputs.pop("ensemble_review")
        return {"authored_source_sha256": registration["source"], "conditional_schedule": checked,
                "proof_inputs": proof_inputs}
    checked = review_moving_box_ensemble_publication(path, **options)
    return {"authored_source_sha256": registration["source"], "conditional_schedule": checked}


def _review_static_publication(path, registration, execution, trust):
    from ..language.v1.static_schedule_publication import review_static_schedule_publication

    require(execution["scheduler_work"] is None, _SCHEDULE + "_WORK")
    checked = review_static_schedule_publication(
        path, publication_sha256=execution["publication"], source_sha256=registration["source"],
        selection_sha256=registration["selection"], method_sha256=registration["method"],
        binding=registration["binding"], expected_execution={"report_sha256": execution["report"],
                                                             "workflow_sha256": execution["workflow"]},
        restricted=trust.withdrawn | trust.advisories,
    )
    return {"authored_source_sha256": registration["source"], "conditional_schedule": checked}


def review_registered_scientific_schedule(selection_raw, *, adopted_digest, trust_raw, trust_sha256, original,
                                         now, max_age, publication_path=None, history_installation=None):
    """Verify the signed schedule and any selected original production publication."""
    selected, trust, read, occupied = _host_context(
        selection_raw, SCHEDULE_SELECTION, ("registration", "execution", "attestations", "actors"),
        adopted_digest=adopted_digest, trust_raw=trust_raw, trust_sha256=trust_sha256, original=original,
        now=now, max_age=max_age, prefix=_SCHEDULE,
    )
    attestations = fields(selected["attestations"], ("adoption", "execution", "observation"), _SCHEDULE + "_SELECTION")
    actors = fields(selected["actors"], ("adopter", "producer", "observer"), _SCHEDULE + "_SELECTION")
    _reserve([selected["registration"], selected["execution"], *attestations.values()], occupied, _SCHEDULE)
    _signers(trust, [actors["producer"]], [actors["adopter"], actors["observer"]], _SCHEDULE)
    registration_pin = selected["registration"]
    registration = decode(read(registration_pin, LIMITS.bytes), LIMITS)
    require(type(registration) is dict, _SCHEDULE + "_REGISTRATION")
    coupled_proof = registration.get("format") == COUPLED_PROOF_REGISTRATION
    require(history_installation is None or coupled_proof, _SCHEDULE + "_NATIVE_HISTORY_SCOPE")
    coupled = coupled_proof or registration.get("format") == COUPLED_REGISTRATION
    static_publication = registration.get("format") == STATIC_PUBLICATION_REGISTRATION
    published = coupled or static_publication
    if coupled:
        registered_roots = ("source", "request", "sampling_request")
        observed_roots = ("publication", "packet", "workflow")
        expected_execution, expected_kinds = COUPLED_EXECUTION, (COUPLED_KIND,)
        if coupled_proof:
            observed_roots += ("proof_manifest", "proof_request")
            expected_execution = COUPLED_PROOF_EXECUTION
    elif static_publication:
        registered_roots = ("source", "selection", "method")
        observed_roots = ("publication", "report", "workflow")
        expected_execution, expected_kinds = STATIC_PUBLICATION_EXECUTION, ("static",)
    else:
        require(registration.get("format") == SCHEDULE_REGISTRATION, _SCHEDULE + "_REGISTRATION")
        registered_roots = ("selection", "method")
        observed_roots = ("report",)
        expected_execution, expected_kinds = SCHEDULE_EXECUTION, ("static", "temporal")
    registration_fields = ("format", "candidate", "producer", "kind", "command", "limits", *registered_roots)
    if coupled_proof:
        registration_fields += ("history_binding", "case_sources")
    fields(registration, registration_fields + (("binding",) if published else ()), _SCHEDULE + "_REGISTRATION")
    require(registration["candidate"] == selected["candidate"] and registration["producer"] == actors["producer"]
            and registration["kind"] in expected_kinds, _SCHEDULE + "_REGISTRATION")
    if published:
        require(type(registration["binding"]) is str and 0 < len(registration["binding"]) <= 256,
                _SCHEDULE + "_REGISTRATION")
    if coupled_proof:
        from ..language.v1.stochastic import MAX_SUPPORT

        sources = registration["case_sources"]
        require(type(sources) is dict and 0 < len(sources) <= MAX_SUPPORT
                and all(type(name) is str and 0 < len(name) <= 256 for name in sources)
                and type(registration["history_binding"]) is str and 0 < len(registration["history_binding"]) <= 256,
                _SCHEDULE + "_CASE_SOURCES")
        _reserve(sources.values(), occupied, _SCHEDULE)
    require(published == (publication_path is not None), _SCHEDULE + "_PUBLICATION_SELECTION")
    caps = _counters(registration["limits"])
    execution_pin = selected["execution"]
    execution = fields(decode(read(execution_pin, LIMITS.bytes), LIMITS),
                       ("format", "registration", "started_at", "finished_at", "recorded_at", "resources",
                        "scheduler_work", *observed_roots), _SCHEDULE + "_EXECUTION")
    require(execution["format"] == expected_execution
            and execution["registration"] == registration_pin,
            _SCHEDULE + "_EXECUTION")
    _reserve([registration["command"], *(registration[key] for key in registered_roots),
              *(execution[key] for key in observed_roots)], occupied, _SCHEDULE)
    usage = _counters(execution["resources"])
    require(all(usage[key] <= caps[key] for key in _COUNTERS), _SCHEDULE + "_RESOURCES")

    signatures = {}
    for role, signer, purpose, root in (
        ("adoption", actors["adopter"], "protocol-commitment", registration_pin),
        ("execution", actors["producer"], "origin", execution_pin),
        ("observation", actors["observer"], "review", execution_pin),
    ):
        issued, signature = authenticate(
            attestations[role], schedule_statement(role, root), subject=root, signer=signer, purpose=purpose,
            trust=trust, now=now, max_age=max_age, read=read, occupied=occupied, prefix=_SCHEDULE,
        )
        signatures[role] = {"signer": signer, "issued_at": issued, **signature}
    start, end, recorded = (execution[key] for key in ("started_at", "finished_at", "recorded_at"))
    require(all(type(clock) is int for clock in (start, end, recorded))
            and signatures["adoption"]["issued_at"] < start <= end <= recorded
            <= signatures["execution"]["issued_at"] <= signatures["observation"]["issued_at"], _SCHEDULE + "_CHRONOLOGY")
    require(selected["candidate"] == _candidate(), _SCHEDULE + "_CANDIDATE")
    read(registration["command"], LIMITS.bytes)
    if coupled:
        checked = _review_coupled_publication(publication_path, registration, execution, trust, history_installation)
    elif static_publication:
        checked = _review_static_publication(publication_path, registration, execution, trust)
    else:
        checked = _review_schedule_documents(registration, execution, read)
    return {"format": SCHEDULE_RESULT, "status": "OPEN", "selection_sha256": adopted_digest,
            "current_trust_sha256": trust_sha256, "candidate": selected["candidate"],
            "registration_sha256": registration_pin, "execution_sha256": execution_pin,
            "command_sha256": registration["command"],
            "signatures": signatures, "resources": usage, "timing": {"start": start, "end": end, "recorded": recorded},
            **checked}


def main(argv=None):
    from ..core.lean_cli import add_lean_options, selected_lean

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=("matched-gain", "matched-gain-production", "scientific-schedule"))
    for role in ("selection", "trust"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--store", type=Path)
    parser.add_argument("--rsi-host", type=Path)
    parser.add_argument("--rsi-host-sha256")
    parser.add_argument("--publication", type=Path)
    parser.add_argument("--max-age", type=int, required=True)
    add_lean_options(parser, prefix="history-")
    args = parser.parse_args(argv)
    if args.kind != "scientific-schedule" and args.publication is not None:
        parser.error("A publication is accepted only by the scientific schedule review")
    production = args.kind == "matched-gain-production"
    if production and (args.rsi_host is None or args.rsi_host_sha256 is None or args.store is not None):
        parser.error("Production gain review requires --rsi-host and --rsi-host-sha256")
    if not production and (args.store is None or args.rsi_host is not None or args.rsi_host_sha256 is not None):
        parser.error("This review requires --store")
    history_requested = args.history_lean_timeout != 60 or any(
        value is not None for key, value in vars(args).items()
        if key.startswith("history_") and key != "history_lean_timeout"
    )

    def selected_read(path, pin):
        reader = HostOriginals(path.parent, diagnostic_prefix="STATISTICAL_DECISION_REVIEW")
        return reader.read({"path": path.name, "sha256": pin}, limit=LIMITS.bytes)

    try:
        history_installation = None
        if history_requested:
            require(args.kind == "scientific-schedule" and args.publication is not None
                    and args.history_lean is not None and args.history_proof_store is not None
                    and _digest(args.history_proof_environment_digest), _SCHEDULE + "_NATIVE_HISTORY_SCOPE")
            history_installation = selected_lean(args, prefix="history-")
        selection = selected_read(args.selection, args.selection_sha256)
        trust_raw = selected_read(args.trust, args.trust_sha256)
        if production:
            from .production_measured_gain import review_production_measured_gain

            review = review_production_measured_gain
            options = {"host_approval_raw": selected_read(args.rsi_host, args.rsi_host_sha256),
                       "host_original_directory": args.rsi_host.parent, "host_approval_sha256": args.rsi_host_sha256}
        elif args.kind == "matched-gain":
            review, options = review_measured_gain_authority, {}
        else:
            review, options = review_registered_scientific_schedule, {
                "publication_path": args.publication, "history_installation": history_installation,
            }
        if not production:
            store = ContentStore(args.store)
            options["original"] = lambda pin: store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES)
        result = review(selection, adopted_digest=args.selection_sha256, trust_raw=trust_raw,
                        trust_sha256=args.trust_sha256, now=int(time()), max_age=args.max_age, **options)
        encoded = canonical(result, LIMITS)
    except (OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(encoded.decode())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
