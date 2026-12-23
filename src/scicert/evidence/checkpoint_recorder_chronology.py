"""Bind independently anchored recorder runs to charged checkpoint reservations."""

from contextlib import closing
import sqlite3

from ..campaign.recorder import AuthenticatedRecorderCampaign
from ..core.codec import decode
from ..core.errors import VerificationError, require
from .attestations import require_independent_reviewer
from .geolean_handoff_common import fields


_CODE = "W49_CHECKPOINT_RECORDER_CHRONOLOGY"
_TERMINAL = {"completed": "COMPLETED", "failed": "FAILED"}
_SCOPE = ("campaign", "protocol", "law", "procedure", "family")
_SNAPSHOT_CONTROLS = {
    "forged_signature": ("RECORDER_HISTORY_CORRUPTION", "INVALID_SIGNATURE"),
    "conflicting_alias": ("RECORDER_ALIAS_ROSTER_MISMATCH", None),
    "retimed_outcome": ("RECORDER_EXTERNAL_CHRONOLOGY", None),
}


def _open_recorder(reader, ref, path, roster):
    reader.database(ref, path)
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as metadata:
        tables = {row[0] for row in metadata.execute("SELECT name FROM sqlite_master WHERE type='table'")}
        require({"federation", "audit", "recorder_enrollments", "recorder_head_history", "aliases", "runs"} <= tables,
                _CODE + "_SNAPSHOT")
    return AuthenticatedRecorderCampaign(path, *(roster[role] for role in _SCOPE))


def _require_refusal(campaign, arguments, expected, cause=None):
    try:
        campaign.verify_anchored_terminal_inventory(**arguments)
    except VerificationError as error:
        require(error.code == expected and (cause is None or getattr(error.__cause__, "code", None) == cause),
                _CODE + "_CONTROL_DIAGNOSTIC", expected)
        return {"diagnostic": error.code, **({"cause": cause} if cause is not None else {})}
    raise VerificationError(_CODE + "_CONTROL_ACCEPTED", expected)


def _review_conflicts(reader, path, roster, campaign, arguments, positive_snapshot, controls):
    controls = fields(controls, _SNAPSHOT_CONTROLS, _CODE + "_CONTROLS")
    originals = [fields(ref, ("path", "sha256"), _CODE + "_CONTROLS") for ref in controls.values()]
    require(all(type(ref["sha256"]) is str for ref in originals)
            and len({positive_snapshot, *(ref["sha256"] for ref in originals)}) == 4, _CODE + "_CONTROLS")
    observed = {}
    for role, (expected, cause) in _SNAPSHOT_CONTROLS.items():
        ref = controls[role]
        alternate = _open_recorder(reader, ref, path.with_name(path.stem + "-" + role + ".sqlite"), roster)
        observed[role] = {**_require_refusal(alternate, arguments, expected, cause), "snapshot_sha256": ref["sha256"]}
    heads = arguments["expected_heads"]
    seal = arguments["expected_audit_head"]
    first_recorder = min(heads)
    observed["conflicting_recorder"] = _require_refusal(
        campaign, {**arguments, "expected_heads": {**heads, arguments["chronology_issuer"]: seal}},
        "EXPECTED_RECORDER_HEADS_RECORDER_SET",
    )
    observed["wrong_acknowledged_head"] = _require_refusal(
        campaign, {**arguments, "expected_heads": {**heads, first_recorder: seal}}, "RECORDER_HEAD_ROLLBACK",
    )
    observed["omitted_declared_outcome"] = _require_refusal(
        campaign, {**arguments, "outcome_originals": {}}, "RECORDER_OUTCOME_SET",
    )
    return observed


def _recorder_inventory(reader, spec, path, *, family, trust, now, max_age, controls=None):
    spec = fields(spec, (
        "snapshot", "roster", "audit_head", "recorder_heads", "chronology_issuer",
        "registration", "terminal", "attachments", "outcomes", "fallbacks",
    ), _CODE + "_INVENTORY")
    roster_raw = reader.read(spec["roster"])
    roster = decode(roster_raw)
    require(type(roster) is dict and roster.get("family") == family
            and all(type(roster.get(role)) is str for role in _SCOPE), _CODE + "_FAMILY")
    campaign = _open_recorder(reader, spec["snapshot"], path, roster)
    require(all(type(spec[role]) is dict for role in ("outcomes", "fallbacks")), _CODE + "_INVENTORY")
    registration = decode(reader.read(spec["registration"]))
    terminal = decode(reader.read(spec["terminal"]))
    arguments = dict(
        roster_original=roster_raw, outcome_originals={key: reader.read(ref) for key, ref in spec["outcomes"].items()},
        trust=trust,
        now=now, max_age=max_age, expected_roster=spec["roster"]["sha256"], expected_audit_head=spec["audit_head"],
        expected_heads=spec["recorder_heads"], chronology_issuer=spec["chronology_issuer"],
        registration=registration, terminal=terminal,
        attachments=reader.material(spec["attachments"]),
        fallback_originals={key: reader.read(ref) for key, ref in spec["fallbacks"].items()},
    )
    checked = campaign.verify_anchored_terminal_inventory(**arguments)
    checked.update(registration_attested_at=registration["issued_at"], terminal_attested_at=terminal["issued_at"])
    if controls is not None:
        checked["controls"] = _review_conflicts(reader, path, roster, campaign, arguments,
                                                spec["snapshot"]["sha256"], controls)
    return checked


def _worker_times(gate, attempt):
    exposure_times = []
    with gate.lineage.read_transaction() as connection:
        for exposure in attempt["exposures"]:
            row = connection.execute("SELECT attestation FROM lineage_exposures WHERE exposure=?", (exposure,)).fetchone()
            require(row is not None, _CODE + "_TIME")
            exposure_times.append(decode(row[0])["issued_at"])
    decision_at = None
    if attempt["decision_report"] is not None:
        decision = gate.audit(attempt["protocol"])["decision"]
        require(decision is not None and decision["report"] == attempt["decision_report"], _CODE + "_OUTCOME")
        decision_at = decision["decided_at"]
    return exposure_times, decision_at


def _checkpoint_series(receipt, proof, journal):
    roles = receipt["original_roles"]
    prepared = decode(proof[roles["host_preparation"]])
    request = decode(proof[roles["request"]])
    issued = decode(proof[roles["issued_report"]])
    declined = decode(proof[roles["declined_report"]])
    family = request["journal"]["family"]["sha256"]
    allocator = decode(journal[family])["allocator"]
    reservations = {}
    for campaign in request["journal"]["campaigns"]:
        name = decode(journal[campaign["original"]["sha256"]])["campaign"]
        for reservation in campaign["reservations"]:
            reservations[reservation["original"]["sha256"]] = (name, reservation["comparison"]["original"]["sha256"])
    attempts = {}
    for row, issued_row, declined_row in zip(prepared["w49_attempts"], issued["receipts"], declined["receipts"],
                                            strict=True):
        attempts[row["reservation"]["sha256"]] = (
            row, issued_row["outcome_original"]["sha256"], declined_row["outcome_original"]["sha256"],
        )
    return prepared, family, allocator, reservations, attempts


def review_checkpoint_recorder_chronology(reader, specs, path, *, receipt, proof, journal, gates, trust, now, max_age,
                                          conflict_controls=None):
    """Check the optional host-selected recorder histories against the exact reviewed checkpoint proof inputs."""
    require(type(specs) is list and specs, _CODE + "_INVENTORIES")
    require(conflict_controls is None or type(conflict_controls) is dict and conflict_controls, _CODE + "_CONTROLS")
    controls = {} if conflict_controls is None else dict(conflict_controls)
    prepared, family, allocator, reservations, attempts = _checkpoint_series(receipt, proof, journal)
    issuers = trust.issuers
    observed = {}
    inventories = []
    observed_controls = {}
    for index, spec in enumerate(specs):
        head = spec.get("audit_head") if type(spec) is dict else None
        require(type(head) is str, _CODE + "_INVENTORY")
        checked = _recorder_inventory(reader, spec, path / f"recorder-{index}.sqlite", family=family,
                                      trust=trust, now=now, max_age=max_age, controls=controls.pop(head, None))
        if "controls" in checked:
            observed_controls[head] = checked["controls"]
        inventories.append({key: checked[key] for key in (
            "roster_sha256", "registration_head", "audit_head", "recorder_heads", "chronology_issuer",
            "registration_attestation", "terminal_attestation", "registration_attested_at", "terminal_attested_at",
        )} | {"snapshot_sha256": spec["snapshot"]["sha256"]})
        for terminal, witness in zip(checked["terminal_rows"], checked["witnessed_outcomes"], strict=True):
            pin = terminal["run_digest"]
            require(pin in attempts and pin not in observed, _CODE + "_RESERVATION")
            row, issued_origin, declined_origin = attempts[pin]
            require(_TERMINAL.get(row["disposition"]) == terminal["status"], _CODE + "_DISPOSITION")
            require(terminal["outcome"]["origin_digest"] == issued_origin == declined_origin, _CODE + "_OUTCOME")
            worker, protocol_pin = reservations[pin]
            protocol = decode(journal[protocol_pin])
            actors = (protocol[role] for role in ("adopter", "producer", "evaluator", "reviewer"))
            require_independent_reviewer(issuers, checked["chronology_issuer"], allocator, *actors)
            exposures, decision_at = _worker_times(gates[worker], row)
            registration = checked["registration_attested_at"]
            outcome = witness["first_outcome_at"]
            require(decode(journal[pin])["issued_at"] <= registration
                    and all(registration <= when <= outcome for when in exposures)
                    and (decision_at is None or decision_at <= outcome), _CODE + "_TIME")
            observed[pin] = {"reservation_sha256": pin, "outcome_original_sha256": issued_origin,
                             "recorded_outcome_sha256": terminal["outcome_digest"],
                             "first_outcome_at": witness["first_outcome_at"], "disposition": row["disposition"],
                             "recorder_audit_head": checked["audit_head"]}
    require(not controls, _CODE + "_CONTROLS")
    return {
        "scope": "DECLARED_SCOPE_ONLY", "family_sha256": family, "risk_journal_head": prepared["risk_journal_head"],
        "inventories": inventories, "witnessed_reservations": [observed[pin] for pin in attempts if pin in observed],
        "unwitnessed_reservations": [pin for pin in attempts if pin not in observed],
        "conflict_controls": observed_controls,
        "global_hidden_study_completeness": False,
    }
