"""Finite, predeclared cross-generation risk accounting on the local custody ledger.

An independent risk allocator signs the complete proposal roster, the original
composition packet and the separate request. The protocol charges its full
finite-family envelope before the first protected access. The composition
checker verifies conditional bounds; the campaign cannot establish their
empirical premises or the completeness of externally observed histories.
"""
from fractions import Fraction

from .database import append_event, audit_chain
from .lineage import TrainingLineage, _attestation_identities, _digest, _identity, _stored_attestation
from .risk_ledger import FamilyLedger
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import verify_attestation
from ..evidence.statistical_procedures import verify_adaptive_composition
from ..numerics.rational import format_q, probability

FORMAT = "scicert-adaptive-training-risk/0.1"
STOP = "all-declared-attempts-terminal/v1"
SELECT = "highest-completed-score-first-declared-tie/v1"
_PROTOCOL = {"format", "risk_family", "composition", "request", "agent", "evaluator", "split",
             "inference_unit", "stopping", "selection", "attempts"}
_ATTEMPT = {"generation", "checkpoint", "prompt", "task", "family", "source", "holdout",
            "block", "procedure"}


def _protocol(declaration, packet, request):
    require(type(declaration) is dict and set(declaration) == _PROTOCOL and
            declaration["format"] == FORMAT, "ADAPTIVE_PROTOCOL_FIELDS")
    require(type(packet) is bytes and type(request) is bytes and
            declaration["composition"] == raw_digest(packet) and
            declaration["request"] == raw_digest(request), "ADAPTIVE_PROTOCOL_SOURCE")
    for key in ("risk_family", "agent", "evaluator"):
        require(type(declaration[key]) is str and declaration[key], "ADAPTIVE_PROTOCOL_IDENTITY")
    _digest(declaration["split"], "ADAPTIVE_SPLIT")
    require(declaration["inference_unit"] == "one-registered-source-family-block/v1",
            "ADAPTIVE_INFERENCE_UNIT")
    require(declaration["stopping"] == STOP and declaration["selection"] == SELECT,
            "ADAPTIVE_STOP_SELECTION")
    composition = verify_adaptive_composition(packet, requested_claim=request)
    claim = composition["claim"]
    attempts = declaration["attempts"]
    entries = claim["calibration_family"]
    require(type(attempts) is list and len(attempts) == len(entries) and len(entries) >= 2,
            "ADAPTIVE_PROPOSAL_ROSTER")
    require(claim["selector"]["identity"] == SELECT, "ADAPTIVE_SELECTOR_BINDING")
    for attempt, entry in zip(attempts, entries):
        require(type(attempt) is dict and set(attempt) == _ATTEMPT, "ADAPTIVE_PROPOSAL_FIELDS")
        for key in _ATTEMPT:
            _digest(attempt[key], "ADAPTIVE_PROPOSAL_IDENTITY")
        proposal = {key: attempt[key] for key in _ATTEMPT - {"procedure"}}
        require(attempt["procedure"] == _identity(proposal) == entry["identity"] and
                entry["stopping_time"] == STOP, "ADAPTIVE_PROPOSAL_BINDING")
    for key in ("block", "family", "source", "holdout", "procedure"):
        require(len({attempt[key] for attempt in attempts}) == len(attempts),
                "ADAPTIVE_REPEATED_INFERENCE_UNIT")
    # Sum all individual risks. A truncated union bound cannot authorize an
    # actual allocation above the family budget, even if the cap is one.
    risk = (sum((probability(entry["time_uniform_risk"]) for entry in entries), Fraction(0)) +
            probability(composition["prediction_risk"]) + probability(composition["execution_failure_risk"]))
    require(0 < risk <= 1 and format_q(1 - risk) == composition["joint_coverage_lower_bound"],
            "ADAPTIVE_PROTOCOL_RISK")
    premise_ids = {claim["law"]["identity"], claim["law"]["probability_witness"],
                   composition["native_source_sha256"],
                   *claim["selector"]["fiber_measurable_witnesses"].values()}
    for entry in entries:
        premise_ids.update((entry["time_uniform_witness"], entry["stopping_measurable_witness"]))
    for name in ("prediction", "execution"):
        premise_ids.update(claim[name][key] for key in
                           ("identity", "measurable_event_witness", "bad_risk_witness"))
    return format_q(risk), premise_ids


def _signatures(declaration, attestation, attachments, trust, evaluation_time, max_age):
    identity = _identity(declaration)
    unavailable = trust.withdrawn | trust.advisories
    body = verify_attestation(attestation, attachments, trust.issuers, subject=identity,
                              purpose="risk-allocation", evaluation_time=evaluation_time,
                              max_age=max_age, withdrawn=unavailable)
    require(body == {"format": "scicert-adaptive-training-risk-approval/0.1",
                     "declaration": identity, "decision": "RESERVE_FULL_ROSTER"},
            "ADAPTIVE_RISK_APPROVAL")
    issuers = trust.issuers
    roles = (declaration["agent"], declaration["evaluator"], attestation["signer_id"])
    require(all(name in issuers for name in roles) and
            len({issuers[name]["public_key"] for name in roles}) == len(roles),
            "ADAPTIVE_RISK_INDEPENDENCE")
    dependencies = (_attestation_identities(attestation) |
                    {declaration[k] for k in ("risk_family", "composition", "request", "split",
                                              "agent", "evaluator")})
    for attempt in declaration["attempts"]:
        dependencies.update(attempt.values())
    dependencies.add(identity)
    require(not dependencies & unavailable, "WITHDRAWN_ADAPTIVE_PROTOCOL")
    return dependencies


class AdaptiveTrainingRisk:
    """One finite signed proposal roster shares an existing durable family budget."""

    def __init__(self, path, total, family):
        self.budget = FamilyLedger(path, total, family)
        self.lineage = TrainingLineage(path)
        with self.budget.transaction() as con:
            con.execute("""CREATE TABLE IF NOT EXISTS adaptive_protocols(
                id TEXT PRIMARY KEY, declaration BLOB NOT NULL, packet BLOB NOT NULL,
                request BLOB NOT NULL, attestation BLOB NOT NULL, payload BLOB NOT NULL,
                signature BLOB NOT NULL, amount TEXT NOT NULL)""")
            con.execute("""CREATE TABLE IF NOT EXISTS adaptive_slots(
                holdout TEXT PRIMARY KEY REFERENCES lineage_holdouts(holdout),
                protocol TEXT NOT NULL REFERENCES adaptive_protocols(id), position INTEGER NOT NULL,
                exposure TEXT UNIQUE, feedback TEXT UNIQUE,
                UNIQUE(protocol,position))""")

    def adopt(self, declaration, packet, request, attestation, attachments, trust, *, now, max_age):
        self.lineage._fresh(trust, now, max_age)
        declaration = decode(canonical(declaration))
        amount, premise_ids = _protocol(declaration, packet, request)
        unavailable = trust.withdrawn | trust.advisories
        require(not premise_ids & unavailable, "WITHDRAWN_ADAPTIVE_PROTOCOL")
        _signatures(declaration, attestation, attachments, trust, now, max_age)
        identity = _identity(declaration)
        evidence = (canonical(declaration), packet, request, canonical(attestation),
                    attachments[attestation["payload"]["sha256"]],
                    attachments[attestation["signature"]["sha256"]], amount)
        receipt = {"protocol": identity, "risk_reserved": amount, "proposal_count": len(declaration["attempts"]),
                   "empirical_risk_established": False, "kernel_checked": False}
        with self.budget.transaction() as con:
            audit_chain(con)
            family, total = con.execute("SELECT family,total FROM metadata WHERE singleton=1").fetchone()
            require(declaration["risk_family"] == family, "ADAPTIVE_RISK_FAMILY")
            old = con.execute("SELECT declaration,packet,request,attestation,payload,signature,amount "
                              "FROM adaptive_protocols WHERE id=?", (identity,)).fetchone()
            if old is not None:
                require(old == evidence, "IDEMPOTENCY_CONFLICT")
                _current(con, identity, trust)
                return receipt
            FamilyLedger._verified_allocations(con, family, total)
            for attempt in declaration["attempts"]:
                _, custody, authority = self.lineage._holdout(con, attempt["holdout"], trust)
                require(not authority & unavailable, "WITHDRAWN_ADAPTIVE_PROTOCOL")
                require(custody["family"] == attempt["family"] and
                        attempt["source"] in custody["family_sources"] and
                        all(custody[k] == attempt[k] for k in ("checkpoint", "generation")) and
                        all(custody[k] == declaration[k] for k in ("agent", "evaluator")) and
                        custody["suite_digest"] == declaration["split"], "ADAPTIVE_CUSTODY_BINDING")
                require(con.execute("SELECT 1 FROM lineage_holdout_access WHERE holdout=?",
                                    (attempt["holdout"],)).fetchone() is None, "HOLDOUT_RETIRED")
                require(con.execute("SELECT 1 FROM adaptive_slots WHERE holdout=?",
                                    (attempt["holdout"],)).fetchone() is None, "ADAPTIVE_REUSED_HOLDOUT")
            reservation = FamilyLedger._allocate(con, "adaptive:" + identity, amount, identity)
            require(reservation == "ALLOCATED", "ADAPTIVE_RISK_RESERVATION_CONFLICT")
            con.execute("INSERT INTO adaptive_protocols VALUES (?,?,?,?,?,?,?,?)", (identity, *evidence))
            con.executemany("INSERT INTO adaptive_slots(protocol,position,holdout) VALUES (?,?,?)",
                            ((identity, i, a["holdout"]) for i, a in enumerate(declaration["attempts"])))
            append_event(con, "adaptive-risk-roster-reserved", receipt)
            return receipt

    def result(self, protocol, trust, *, now, max_age, expected_audit_head=None):
        """Apply the fixed simultaneous selection rule only to a complete, authenticated roster."""
        self.lineage._fresh(trust, now, max_age)
        if expected_audit_head is not None:
            _digest(expected_audit_head, "ADAPTIVE_AUDIT_HEAD")
        with self.budget.read_transaction() as con:
            audit = audit_chain(con)
            require(expected_audit_head is None or audit["head"] == expected_audit_head, "ADAPTIVE_AUDIT_HEAD")
            result = _result_in_transaction(self.lineage, con, protocol, trust)
        if expected_audit_head is not None:
            result.update(
                audit_head=audit["head"], stopping_rule=STOP, scope="DECLARED_SCOPE_ONLY",
                global_hidden_study_completeness=False,
            )
        return result


def _result_in_transaction(lineage, con, protocol, trust):
    declaration, amount, dependencies = _current(con, protocol, trust)
    rows = con.execute("SELECT position,exposure,feedback FROM adaptive_slots WHERE protocol=? "
                       "ORDER BY position", (protocol,)).fetchall()
    require([r[0] for r in rows] == list(range(len(declaration["attempts"]))) and all(r[2] for r in rows),
            "ADAPTIVE_UNFINISHED_ROSTER")
    outcomes = []
    unavailable = trust.withdrawn | trust.advisories
    for i, exposure, feedback in rows:
        decision = lineage._eligibility(con, exposure, trust)
        lineage._require_eligible(decision)
        attempt = declaration["attempts"][i]
        require(decision["confirmation"] is not None and
                decision["confirmation"]["holdout"] == attempt["holdout"] and
                decision["source"] == attempt["source"] and decision["generation"] == attempt["generation"],
                "ADAPTIVE_EXPOSURE_BINDING")
        dependencies.update(decision["authority_dependencies"])
        require(not dependencies & unavailable, "WITHDRAWN_ADAPTIVE_PROTOCOL")
        row = con.execute("SELECT declaration,attestation,review_payload,review_signature "
                          "FROM lineage_feedback WHERE feedback=? AND exposure=?",
                          (feedback, exposure)).fetchone()
        require(row is not None, "ADAPTIVE_FEEDBACK_HISTORY")
        record = decode(row[0])
        require(_identity(record) == feedback and record["exposure"] == exposure,
                "ADAPTIVE_FEEDBACK_HISTORY")
        attestation, attachments = _stored_attestation(*row[1:])
        lineage._verify_feedback(record, attestation, attachments, trust,
                                 evaluation_time=attestation["issued_at"], max_age=None,
                                 withdrawn=unavailable)
        require(attestation["signer_id"] == declaration["evaluator"] and
                not _attestation_identities(attestation) & unavailable, "ADAPTIVE_FEEDBACK_AUTHORITY")
        dependencies.update(_attestation_identities(attestation) | {feedback})
        value = _outcome(record["feedback"], protocol, i)
        outcomes.append({"proposal": declaration["attempts"][i]["procedure"], "exposure": exposure,
                         "feedback": feedback, "outcome": value["outcome"], "score": value["score"]})
    completed = [r for r in outcomes if r["outcome"] == "COMPLETED"]
    winner = max(completed, key=lambda r: probability(r["score"])) if completed else None
    return {"protocol": protocol, "risk_reserved": amount, "outcomes": outcomes,
            "selected": winner["proposal"] if winner else None, "selection_rule": SELECT,
            "kernel_checked": False, "empirical_risk_established": False,
            "qualification_status": "NOT_QUALIFIED", "authority_dependencies": sorted(dependencies)}


def _current(con, protocol, trust):
    row = con.execute("SELECT declaration,packet,request,attestation,payload,signature,amount "
                      "FROM adaptive_protocols WHERE id=?", (protocol,)).fetchone()
    require(row is not None, "ADAPTIVE_PROTOCOL_REQUIRED")
    declaration = decode(row[0])
    require(_identity(declaration) == protocol, "ADAPTIVE_PROTOCOL_HISTORY")
    amount, premise_ids = _protocol(declaration, row[1], row[2])
    require(not premise_ids & (trust.withdrawn | trust.advisories), "WITHDRAWN_ADAPTIVE_PROTOCOL")
    attestation, attachments = _stored_attestation(*row[3:6])
    dependencies = _signatures(declaration, attestation, attachments, trust, attestation["issued_at"], None)
    family, total = con.execute("SELECT family,total FROM metadata WHERE singleton=1").fetchone()
    require(family == declaration["risk_family"], "ADAPTIVE_RISK_FAMILY")
    allocations, _ = FamilyLedger._verified_allocations(con, family, total)
    allocation = allocations.get("adaptive:" + protocol)
    require(allocation == (amount, protocol, "ALLOCATED") and row[6] == amount, "ADAPTIVE_RISK_INACTIVE")
    return declaration, amount, dependencies | premise_ids


def _outcome(feedback, protocol, position):
    value = feedback.get("adaptive_result")
    require(type(value) is dict and set(value) == {"protocol", "position", "outcome", "score"} and
            value["protocol"] == protocol and type(value["position"]) is int and
            value["position"] == position and value["outcome"] in ("COMPLETED", "FAILED"),
            "ADAPTIVE_OUTCOME")
    if value["outcome"] == "COMPLETED":
        probability(value["score"])
    else:
        require(value["score"] is None, "ADAPTIVE_OUTCOME")
    return value


def _registered_slot(con, holdout):
    tables = con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='adaptive_slots'").fetchone()
    if tables is None:
        return None
    return con.execute("SELECT protocol,position,exposure,feedback FROM adaptive_slots WHERE holdout=?",
                       (holdout,)).fetchone()


def promotion_risk_evidence(lineage, con, holdout, trust, *, final):
    slot = _registered_slot(con, holdout)
    if slot is None:
        return {}
    protocol, position, _, _ = slot
    declaration, amount, dependencies = _current(con, protocol, trust)
    proposal = declaration["attempts"][position]["procedure"]
    if final:
        result = _result_in_transaction(lineage, con, protocol, trust)
        require(result["selected"] == proposal, "ADAPTIVE_PROMOTION_SELECTION")
        dependencies.update(result["authority_dependencies"])
    return {"protocol": protocol, "risk_reserved": amount, "proposal": proposal,
            "selected_under_frozen_rule": final, "authority_dependencies": sorted(dependencies),
            "empirical_risk_established": False}


def check_adaptive_slot(con, exposure, trust, feedback=None):
    """Enforce reservation and order in the same transaction as the protected disclosure."""
    slot = _registered_slot(con, exposure["holdout"])
    if slot is None:
        return
    protocol, position, old_exposure, old_feedback = slot
    declaration, _, _ = _current(con, protocol, trust)
    proposal = declaration["attempts"][position]
    require(proposal["holdout"] == exposure["holdout"] and proposal["source"] == exposure["source"] and
            proposal["generation"] == exposure["generation"], "ADAPTIVE_EXPOSURE_BINDING")
    require(con.execute("SELECT 1 FROM adaptive_slots WHERE protocol=? AND position<? AND feedback IS NULL",
                        (protocol, position)).fetchone() is None, "ADAPTIVE_ATTEMPT_ORDER")
    identity = _identity(exposure)
    require(old_exposure is None or old_exposure == identity, "ADAPTIVE_EXPOSURE_REUSE")
    if feedback is None:
        con.execute("UPDATE adaptive_slots SET exposure=? WHERE holdout=?", (identity, proposal["holdout"]))
    else:
        require(old_exposure == identity, "ADAPTIVE_EXPOSURE_REQUIRED")
        _outcome(feedback["feedback"], protocol, position)
        feedback_id = _identity(feedback)
        require(old_feedback is None or old_feedback == feedback_id, "ADAPTIVE_FEEDBACK_REUSE")
        con.execute("UPDATE adaptive_slots SET feedback=? WHERE holdout=?", (feedback_id, proposal["holdout"]))
