"""Scientific attempt and contact checks shared by append and checkpoint recovery."""

from collections.abc import Mapping

from ...campaign.resources import Resources, UNITS, ZERO, address, natural
from ...core.errors import require

PLAN = "scicert-scientific-lineage-plan/1"
ATTEMPT = "scicert-scientific-attempt/1"
CONTACT = "scicert-scientific-input-contact/1"
TERMINAL = "scicert-scientific-attempt-terminal/1"
BUDGET = "scicert-scientific-lineage-budget/1"


def _format(payload, kind):
    return isinstance(payload, Mapping) and payload.get("format") == kind


def scientific_request(payload):
    return _format(payload, ATTEMPT)


def scientific_contact(payload):
    return _format(payload, CONTACT)


def scientific_terminal(payload):
    return _format(payload, TERMINAL)


def _resources(value):
    require(isinstance(value, Mapping) and set(value) == set(UNITS) and all(map(natural, value.values())),
            "SCIENTIFIC_LINEAGE_RESOURCE")
    return Resources(**value)


def scientific_policy(protocol):
    if not isinstance(protocol, Mapping) or "scientific_lineage" not in protocol:
        return None
    policy = protocol["scientific_lineage"]
    require(_format(policy, PLAN) and set(policy) == {"format", "resources"}, "SCIENTIFIC_LINEAGE_PLAN")
    return _resources(policy["resources"])


def _pins(rows):
    return type(rows) is tuple and len(rows) <= 256 and all(map(address, rows)) and len(set(rows)) == len(rows)


def _sources(value):
    require(isinstance(value, Mapping) and set(value) == {"source", "imports", "compilation"}
            and address(value["source"]) and _pins(value["imports"])
            and (value["compilation"] is None or address(value["compilation"])), "SCIENTIFIC_LINEAGE_SOURCE")


def _information(records, *, ledger, registered_at):
    from .campaigns import Observation
    require(isinstance(records, Mapping) and len(records) <= 256, "SCIENTIFIC_LINEAGE_INFORMATION")
    for name, pin in records.items():
        record = ledger._ids.get(name)
        require(type(record) is Observation and record.identity == pin
                and record.role in {"EXPLORATORY", "FIT", "CALIBRATION"} and record.observed_at <= registered_at
                and not scientific_contact(record.payload), "SCIENTIFIC_LINEAGE_INFORMATION")
        producer = ledger._terminal.get(record.attempt_id)
        require(producer is not None and producer.observed_at <= registered_at and producer.outcome != "UNRESOLVED",
                "SCIENTIFIC_LINEAGE_INFORMATION")
        support = ledger._record_closure(name)
        require(all(not (type(ledger._ids[key]) is Observation and ledger._ids[key].role in {"VALIDATION", "CONFIRMATION"})
                    for key in support), "SCIENTIFIC_LINEAGE_HELD_EVIDENCE")
        require(all(item.kind == "ANNOTATION" or item.target_id not in support for item in ledger._feedback.values()),
                "SCIENTIFIC_LINEAGE_STALE_EVIDENCE")


def attempt_plan(attempt, *, ledger):
    from .campaigns import Attempt as Record
    body = attempt.request
    require(ledger._scientific_cap is not None and set(body) == {
        "format", "mode", "slot", "parent", "before", "after", "source_impact", "scientific_graph",
        "evidence", "seeds", "risk_scope", "reservation", "roster", "retained_sha256",
    }, "SCIENTIFIC_LINEAGE_ATTEMPT")
    require(body["mode"] in {"inspect", "predict", "score"} and address(body["slot"])
            and address(body["source_impact"]) and address(body["risk_scope"])
            and (body["scientific_graph"] is None or address(body["scientific_graph"]))
            and type(body["seeds"]) is tuple and len(body["seeds"]) <= 64 and all(map(natural, body["seeds"]))
            and _pins(body["retained_sha256"]), "SCIENTIFIC_LINEAGE_ATTEMPT")
    _sources(body["before"])
    _sources(body["after"])
    before, after = body["before"], body["after"]
    originals = {before["source"], after["source"], *before["imports"], *after["imports"], body["source_impact"]}
    if body["scientific_graph"] is not None:
        originals.add(body["scientific_graph"])
    require(originals == set(body["retained_sha256"]) and before["compilation"] is not None
            and (after["compilation"] is None) == (body["scientific_graph"] is None),
            "SCIENTIFIC_LINEAGE_ORIGINALS")
    parent = body["parent"]
    if parent is None:
        require(before["source"] == ledger.campaign.execution.source and before["compilation"] == ledger.campaign.execution.module,
                "SCIENTIFIC_LINEAGE_PARENT")
    else:
        record = ledger._ids.get(parent)
        terminal = ledger._terminal.get(parent)
        require(type(record) is Record and scientific_request(record.request)
                and terminal is not None and terminal.observed_at <= attempt.registered_at
                and record.request["mode"] != "score" and record.request["after"] == before, "SCIENTIFIC_LINEAGE_PARENT")
    _information(body["evidence"], ledger=ledger, registered_at=attempt.registered_at)
    roster = body["roster"]
    require(isinstance(roster, Mapping) and set(roster) <= {"archive", "score", "geometry", "mesh", "causal", "shape"}
            and body["mode"] == ("score" if set(roster) == {"score"} else "predict" if roster else "inspect")
            and ("score" not in roster or body["mode"] == "score"), "SCIENTIFIC_LINEAGE_ROSTER")
    require(all(isinstance(row, Mapping) and set(row) == {"plan", "head", "authority", "selections"}
                and address(row["plan"]) and address(row["authority"])
                and (row["head"] is None or address(row["head"]))
                and isinstance(row["selections"], Mapping) and all(address(key) and address(pin)
                                                                   for key, pin in row["selections"].items())
                for row in roster.values()), "SCIENTIFIC_LINEAGE_ROSTER")
    reserve = _resources(body["reservation"])
    require(reserve != ZERO and reserve.evidence_reads <= 256
            and not ledger._scientific_spend.plus(reserve).excess(ledger._scientific_cap),
            "SCIENTIFIC_LINEAGE_RESOURCE_LIMIT")
    return reserve


def observation_plan(observation, attempt, *, ledger):
    body = observation.payload
    if scientific_contact(body):
        require(scientific_request(attempt.request) and observation.kind == "INPUT_CONTACT"
                and set(body) == {"format", "stage", "dataset", "selection", "source_role", "ancestors", "scope"}
                and all(map(address, (body["dataset"], body["selection"], observation.subject_identity)))
                and body["scope"] == "pre-read-contact-only" and _pins(observation.inputs)
                and observation.subject_identity in observation.inputs and type(body["ancestors"]) is tuple
                and len(body["ancestors"]) <= 4096 and all(map(address, body["ancestors"]))
                and tuple(sorted(set(body["ancestors"]))) == body["ancestors"], "SCIENTIFIC_LINEAGE_CONTACT")
        roster = attempt.request["roster"].get(body["stage"], {})
        require(roster.get("selections", {}).get(body["dataset"]) == body["selection"], "SCIENTIFIC_LINEAGE_CONTACT")
        roles = {"predict": {"issue": "EXPLORATORY", "selection": "EXPLORATORY", "calibration": "CALIBRATION",
                             "training": "FIT"}, "score": {"validation": "VALIDATION", "confirmation": "CONFIRMATION"}}
        require(roles.get(attempt.request["mode"], {}).get(body["source_role"]) == observation.role
                and len(ledger._scientific_contacts.get(attempt.attempt_id, ())) < attempt.request["reservation"]["evidence_reads"],
                "SCIENTIFIC_LINEAGE_CONTACT")
        return None
    require(observation.kind != "INPUT_CONTACT", "SCIENTIFIC_LINEAGE_CONTACT")
    if not scientific_request(attempt.request):
        require(not scientific_terminal(body), "SCIENTIFIC_LINEAGE_TERMINAL")
        return None
    require(scientific_terminal(body) and observation.kind == "TERMINAL" and observation.role == "EXPLORATORY"
            and set(body) == {"format", "attempt", "contacts", "result", "diagnostic", "usage", "usage_scope", "retained_sha256"}
            and body["usage_scope"] in {"local_process", "interrupted_reservation_retained"}
            and (body["usage_scope"] == "local_process" or observation.outcome == "CANCELLED"),
            "SCIENTIFIC_LINEAGE_TERMINAL")
    require(body["attempt"] == attempt.identity and (body["result"] is None or address(body["result"]))
            and observation.output_identity == body["result"] and observation.subject_identity == (body["result"] or attempt.identity)
            and (body["diagnostic"] is None or type(body["diagnostic"]) is str)
            and body["retained_sha256"] == (() if body["result"] is None else (body["result"],)), "SCIENTIFIC_LINEAGE_TERMINAL")
    contacts = ledger._scientific_contacts.get(attempt.attempt_id, ())
    require(body["contacts"] == tuple(item.observation_id for item in contacts)
            and observation.inputs == tuple(dict.fromkeys(item.subject_identity for item in contacts))
            and all(observation.observed_at >= item.observed_at for item in contacts), "SCIENTIFIC_LINEAGE_TERMINAL")
    used = _resources(body["usage"])
    reserved = _resources(attempt.request["reservation"])
    require(used.evidence_reads == len(contacts) and used.tool_calls == 0, "SCIENTIFIC_LINEAGE_RESOURCE")
    # Rejecting a candidate never refunds its reservation. Preserve actual overruns as additional spend.
    over = Resources(*(max(0, getattr(used, k) - getattr(reserved, k)) for k in UNITS))
    require(over == ZERO or observation.outcome == "RESOURCE_LIMIT", "SCIENTIFIC_LINEAGE_RESOURCE")
    return over


def budget_annotation(feedback, *, ledger):
    if not _format(feedback.payload, BUDGET):
        return False
    body = feedback.payload
    require(ledger._scientific_cap is not None and feedback.target_id == ledger.campaign.identity
            and feedback.kind == "ANNOTATION" and set(body) == {"format", "slot", "proposal", "reservation"}
            and address(body["slot"]) and address(body["proposal"]), "SCIENTIFIC_LINEAGE_BUDGET")
    reservation = _resources(body["reservation"])
    require(bool(ledger._scientific_spend.plus(reservation).excess(ledger._scientific_cap))
            or reservation == ZERO or reservation.evidence_reads > 256, "SCIENTIFIC_LINEAGE_BUDGET")
    return True
