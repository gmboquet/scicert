"""Cross-check a formal checkpoint journal against adopted W49 capture."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.checkpoint_campaign_intake import prepare_original_checkpoint_campaign
from ..evidence.geolean_handoff_common import fields, original_reader
from ..policy.trust_snapshot import TrustSnapshot
from . import decision_transfer, promotion_panel
from .database import audit_chain
from .lineage import _identity, _stored_attestation
from .promotion import CheckpointPromotionGate, _protocol, _restore, _signed, identity
from .shared_promotion_risk import SharedPromotionRisk, _original

CAPTURE = "scicert-w49-checkpoint-capture/1"
CHARGE_PRESERVATION = "scicert-w49-checkpoint-charge-preservation/1"
CHARGE_THEOREM = "GeoLean.RecordedRun.checkpoint_replays_preserve_declared_charge"
CHARGE_SELECTION = "scicert-w49-checkpoint-charge-selection/1"
SELECTED_CHARGE_PREPARATION = "scicert-w49-selected-checkpoint-charge-preparation/1"
RESUMPTION = "scicert-w49-language-checkpoint-resumption-preparation/1"
RESUMPTION_THEOREM = "GeoLean.RecordedRun.CheckpointResumption.preserves_accounting"


def _source(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _selected_blocks(protocol, ticket, row, roster):
    draw = ticket["panel_draw"]
    sampled = promotion_panel.project(protocol, ticket["protocol"], draw)
    groups = {}
    for case in sampled["confirmation"]["cases"]:
        group = protocol["paired_skill_test"]["case_blocks"][case["case"]]
        groups.setdefault(group, set()).add(case["source"])
    expected = {roster[index["sha256"]] for index in row["blocks"]}
    require(len(expected) == len(groups) and {frozenset(sources) for sources in groups.values()} == expected,
            "W49_CHECKPOINT_BLOCKS")
    return sampled["confirmation"]["cases"]


def _read_exposures(lineage, pin, cases, protocol, trust, now, reserved_at, budget):
    exposures, families = {}, []
    expected = {"checkpoint": decision_transfer.custody_checkpoint(protocol),
                "generation": protocol["confirmation"]["generation"], "suite_digest": protocol["suite_digest"],
                "agent": protocol["producer"], "evaluator": protocol["evaluator"],
                "purpose": "promotion-evaluation"}
    with lineage.read_transaction() as con:
        require(audit_chain(con)["head"] == pin, "W49_CHECKPOINT_LINEAGE_HEAD")
        for case in cases:
            _, custody, _ = lineage._holdout(con, case["holdout"], trust, cutoff=reserved_at)
            require(all(custody[key] == value for key, value in expected.items())
                    and case["source"] in custody["family_sources"], "W49_CHECKPOINT_CUSTODY")
            families.append({"case": case["case"], "holdout": case["holdout"], "family": custody["family"],
                             "members": custody["family_sources"]})
            accesses = con.execute(
                "SELECT a.exposure,e.declaration,e.attestation,e.origin_payload,e.origin_signature "
                "FROM lineage_holdout_access a LEFT JOIN lineage_exposures e ON e.exposure=a.exposure "
                "WHERE a.holdout=? LIMIT 2", (case["holdout"],),
            ).fetchall()
            budget.tick()
            require(len(accesses) <= 1, "W49_CHECKPOINT_REPEATED_EXPOSURE")
            if not accesses:
                continue
            exposure_id, raw, *proof = accesses[0]
            declaration = decode(raw, budget.limits)
            require(_identity(declaration) == exposure_id and declaration.get("holdout") == case["holdout"]
                    and declaration["source"] == case["source"]
                    and declaration["generation"] == protocol["confirmation"]["generation"]
                    and declaration["agent"] == protocol["producer"], "W49_CHECKPOINT_EXPOSURE")
            attestation, attachments = _stored_attestation(*proof)
            issued_at = attestation["issued_at"]
            require(issued_at <= now, "W49_CHECKPOINT_EXPOSURE")
            lineage._verify_exposure(declaration, attestation, attachments, trust, evaluation_time=issued_at,
                                     max_age=None, withdrawn=trust.withdrawn | trust.advisories)
            exposures[exposure_id] = issued_at

        sequences = []
        if exposures:
            found = set()
            for sequence, raw in con.execute("SELECT seq,payload FROM audit WHERE kind=? ORDER BY seq",
                                             ("training-exposure-recorded",)):
                budget.tick()
                event = decode(raw, budget.limits)
                if event["exposure"] in exposures:
                    require(event["exposure"] not in found, "W49_CHECKPOINT_EXPOSURE")
                    found.add(event["exposure"])
                    sequences.append(sequence)
            require(found == exposures.keys(), "W49_CHECKPOINT_EXPOSURE")
    require(len({row["family"] for row in families}) == len(families), "W49_CHECKPOINT_CUSTODY")
    return exposures, sequences, families


def _local_audit(gate, ticket, raw, protocol, row, receipt, exposures, trust, now):
    try:
        audit = gate.audit(ticket["protocol"])
    except VerificationError as error:
        if error.code != "PROMOTION_NOT_ADOPTED" or exposures or row["disposition"] not in (
            "reserved", "failed", "withheld", "withdrawn",
        ):
            raise
        return None
    require(audit["protocol_bytes"] == raw and audit["freeze"].get("shared_risk_ticket") == ticket,
            "W49_CHECKPOINT_FREEZE")
    envelope, attachments = _restore(audit["signed_adoption"])
    _signed(ticket["protocol"], protocol["adopter"], "protocol-commitment", "ADOPT", envelope,
            attachments, trust, ticket["issued_at"], None)
    require(envelope["issued_at"] <= ticket["issued_at"] <= audit["freeze"]["adopted_at"] <= now,
            "W49_CHECKPOINT_FREEZE_ORDER")
    require(all(audit["freeze"]["adopted_at"] <= t for t in exposures.values()), "W49_CHECKPOINT_EXPOSURE_ORDER")
    report_raw, decision = audit["report_bytes"], audit["decision"]
    if row["disposition"] in ("completed", "rolled_back"):
        require(type(report_raw) is bytes and type(decision) is dict, "W49_CHECKPOINT_OUTCOME")
        if row["disposition"] == "completed":
            require(receipt["outcome_original"] == _source(report_raw), "W49_CHECKPOINT_OUTCOME")
        else:
            require(decision["status"] == "PROMOTED", "W49_CHECKPOINT_OUTCOME")
        outcome = decode(report_raw)
        subject = identity(outcome)
        require(decision["protocol"] == ticket["protocol"] and decision["report"] == subject
                and decision["status"] in ("PROMOTED", "REJECTED")
                and decision["decided_at"] <= now, "W49_CHECKPOINT_OUTCOME")
        require(type(outcome.get("confirmation_exposures")) is list and exposures
                and len(outcome["confirmation_exposures"]) == len(exposures)
                and set(outcome["confirmation_exposures"]) == exposures.keys(), "W49_CHECKPOINT_OUTCOME_EXPOSURES")
        require(max(exposures.values()) <= audit["signed_report"]["envelope"]["issued_at"]
                <= audit["signed_review"]["envelope"]["issued_at"] <= decision["decided_at"],
                "W49_CHECKPOINT_OUTCOME_ORDER")
        for witness, role, purpose, action in (
            ("signed_report", "evaluator", "origin", "REPORT"),
            ("signed_review", "reviewer", "review", decision["review_action"]),
        ):
            attestation, materials = _restore(audit[witness])
            _signed(subject, protocol[role], purpose, action, attestation, materials, trust,
                    decision["decided_at"], None)
    elif row["disposition"] in ("reserved", "withheld", "failed"):
        require(decision is None, "W49_CHECKPOINT_OUTCOME")
    return decision


def prepare_recorded_checkpoint_campaign(request_raw, report_raw, capture_raw, *, adopted_capture_sha256,
                                         originals, risk_registry, promotion_gates, trust, now, max_age,
                                         budget=None):
    """Bind the complete shared-risk prefix and captured W49 case exposure to the original reports."""
    budget = budget or Budget()
    limits = budget.limits
    require(all(type(raw) is bytes for raw in (request_raw, report_raw, capture_raw)), "W49_CHECKPOINT_ORIGINALS")
    require(sum(map(len, (request_raw, report_raw, capture_raw))) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(capture_raw) == adopted_capture_sha256,
            "W49_CHECKPOINT_SELECTION")
    capture = fields(decode(capture_raw, limits), ("format", "request_sha256", "report_sha256",
                     "registry", "risk_head", "attempts"), "W49_CHECKPOINT_CAPTURE")
    require(capture["format"] == CAPTURE and isinstance(risk_registry, SharedPromotionRisk)
            and isinstance(promotion_gates, Mapping), "W49_CHECKPOINT_CAPTURE")
    prepared = prepare_original_checkpoint_campaign(
        request_raw, report_raw, adopted_request_sha256=capture["request_sha256"], originals=originals,
        budget=budget,
    )
    require(prepared["report_sha256"] == capture["report_sha256"]
            and capture["registry"] == risk_registry.identity, "W49_CHECKPOINT_SELECTION")
    journal = prepared["journal"]
    history = risk_registry.audit(journal["family"]["sha256"], trust=trust, now=now, max_age=max_age)
    require(history["journal_head"] == capture["risk_head"] and history["registry"] == capture["registry"],
            "W49_CHECKPOINT_RISK_HEAD")
    require(history["familywise_alpha"] == prepared["conditional_family_limit"]
            and history["charged_alpha"] == prepared["charged_risk"], "W49_CHECKPOINT_RISK")
    require(_source(_original(history["family_original"])) == journal["family"], "W49_CHECKPOINT_RISK_FAMILY")
    family = decode(_original(history["family_original"]), limits)
    names = {member["campaign"]: member for member in family["campaigns"]}
    historical = TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers)
    require(names.keys() == promotion_gates.keys(), "W49_CHECKPOINT_CAMPAIGN_ROSTER")

    captures = capture["attempts"]
    require(type(captures) is list and len(captures) == len(prepared["receipts"]), "W49_CHECKPOINT_CAPTURE_ROSTER")
    native_campaigns = {campaign["campaign"]: campaign for campaign in history["campaigns"]}
    require(len(journal["campaigns"]) == len(native_campaigns), "W49_CHECKPOINT_CAMPAIGN_ROSTER")
    roster = {block["original"]["sha256"]: frozenset(item["sha256"] for item in block["observations"])
              for block in journal["roster"]["protected_blocks"]}
    issued = prepared["issued_reservation"]
    actual_rows, seen = [], set()
    for campaign in journal["campaigns"]:
        campaign_original = decode(originals[campaign["original"]["sha256"]], limits)
        name = campaign_original.get("campaign") if type(campaign_original) is dict else None
        require(type(name) is str and name in names and name not in seen
                and campaign_original == names[name] and campaign["weight"] == names[name]["weight"],
                "W49_CHECKPOINT_CAMPAIGN_ROSTER")
        seen.add(name)
        gate = promotion_gates[name]
        require(isinstance(gate, CheckpointPromotionGate) and gate.lineage is not None,
                "W49_CHECKPOINT_LINEAGE")
        draws = native_campaigns[name]["draws"]
        require(len(draws) == len(campaign["reservations"]), "W49_CHECKPOINT_ORDINAL_ROSTER")
        for row, draw in zip(campaign["reservations"], draws, strict=True):
            position = len(actual_rows)
            adopted = fields(captures[position], ("reservation", "lineage_head", "first_exposure_sequence"),
                             "W49_CHECKPOINT_CAPTURE_ATTEMPT")
            require(adopted["reservation"] == row["original"], "W49_CHECKPOINT_CAPTURE_ATTEMPT")
            ticket, protocol_raw = draw["ticket"], _original(draw["original"])
            require(row["original"] == _source(canonical(ticket, limits)) and ticket["index"] == row["ordinal"] + 1
                    and ticket["local_alpha"] == row["reserved_risk"], "W49_CHECKPOINT_RESERVATION")
            protocol = _protocol(protocol_raw)
            comparison = row["comparison"]
            require(_source(protocol_raw) == comparison["original"]
                    and comparison["baseline_checkpoint"]["sha256"] == protocol["baseline"]
                    and comparison["candidate_checkpoint"]["sha256"] == protocol["candidate"]
                    and comparison["generation"]["sha256"] == protocol["confirmation"]["generation"]
                    and comparison["task_family"]["sha256"] == protocol["suite_digest"]
                    and comparison["evaluation_rule"]["sha256"] == protocol["harness_digest"],
                    "W49_CHECKPOINT_COMPARISON")
            cases = _selected_blocks(protocol, ticket, row, roster)
            exposures, sequences, families = _read_exposures(
                gate.lineage, adopted["lineage_head"], cases, protocol, historical, now, ticket["issued_at"], budget,
            )
            family_roster = canonical({"format": "scicert-w49-checkpoint-source-families/1", "families": families}, limits)
            require(_source(family_roster) == comparison["source_family"], "W49_CHECKPOINT_SOURCE_FAMILIES")
            if row["disposition"] == "completed":
                require(len(exposures) == len(cases), "W49_CHECKPOINT_OUTCOME_EXPOSURES")
            # Both originals use the sequence in the selected worker lineage.
            sequence = adopted["first_exposure_sequence"]
            require(sequence is None or type(sequence) is int, "W49_CHECKPOINT_EXPOSURE_SEQUENCE")
            require(sequence == min(sequences, default=None) == row["first_exposure"]
                    and all(ticket["issued_at"] <= t for t in exposures.values()),
                    "W49_CHECKPOINT_EXPOSURE_SEQUENCE")
            decision = _local_audit(gate, ticket, protocol_raw, protocol, row, prepared["receipts"][position],
                                    exposures, historical, now)
            if issued == row["original"]:
                require(history["family_authority_current"] and not draw["withdrawn_or_advised"]
                        and decision is not None and decision["status"] == "PROMOTED",
                        "W49_CHECKPOINT_CURRENT_ISSUANCE")
                current = gate.current(name, trust=trust, now=now, max_age=max_age)
                require(current["usable"] and current["checkpoint"] == protocol["candidate"]
                        and current["revision"] == decision["revision"],
                        "W49_CHECKPOINT_CURRENT_ISSUANCE")
            actual_rows.append({
                "reservation": row["original"], "protocol": ticket["protocol"], "lineage_head": adopted["lineage_head"],
                "exposures": sorted(exposures), "disposition": row["disposition"],
                "decision_report": None if decision is None else decision["report"],
            })
    return {
        **prepared, "format": "scicert-w49-checkpoint-campaign-preparation/1",
        "capture_sha256": adopted_capture_sha256, "risk_journal_head": history["journal_head"],
        "w49_attempts": actual_rows, "recorded_campaign_correspondence_checked": True,
        "remaining_premises": [
            *prepared["remaining_premises"],
            "Independently justify the prior-history warrant, cross-store chronology, and population transfer for each registered physical block.",
            "Authenticate independent failure, withdrawal or rollback evidence for non-completed dispositions.",
            "Establish completeness beyond the adopted risk journal and authenticated worker exposure heads.",
        ],
    }


def prepare_recorded_checkpoint_charge_preservation(
    request_raw, report_pairs, *, adopted_request_sha256, originals, risk_registry,
    promotion_gates, trust, now, max_age, budget=None,
):
    """Prepare two original reports against one independently selected risk and exposure history."""
    budget = budget or Budget()
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_pairs) in (list, tuple) and
            len(report_pairs) == 2, "W49_CHECKPOINT_REPORT_PAIR")
    require(raw_digest(request_raw) == adopted_request_sha256, "W49_CHECKPOINT_SELECTION")
    pairs = [
        fields(pair, ("report", "capture", "adopted_capture_sha256"), "W49_CHECKPOINT_REPORT_PAIR")
        for pair in report_pairs
    ]
    materials = [pair[role] for pair in pairs for role in ("report", "capture")]
    require(all(type(raw) is bytes for raw in materials), "W49_CHECKPOINT_ORIGINALS")
    require(len(request_raw) + sum(map(len, materials)) <= limits.bytes, "BYTE_LIMIT")

    prepared = [
        prepare_recorded_checkpoint_campaign(
            request_raw, pair["report"], pair["capture"],
            adopted_capture_sha256=pair["adopted_capture_sha256"], originals=originals,
            risk_registry=risk_registry, promotion_gates=promotion_gates,
            trust=trust, now=now, max_age=max_age, budget=budget,
        )
        for pair in pairs
    ]
    first, second = prepared
    require(first["risk_journal_head"] == second["risk_journal_head"] and
            first["w49_attempts"] == second["w49_attempts"], "W49_CHECKPOINT_CAPTURE_SCOPE")
    ordered = [
        {"reservation": row["reservation"], "disposition": row["disposition"]}
        for row in first["receipts"]
    ]
    require(ordered == [
        {"reservation": row["reservation"], "disposition": row["disposition"]}
        for row in second["receipts"]
    ] and first["charged_risk"] == second["charged_risk"] and
            first["conditional_family_limit"] == second["conditional_family_limit"],
            "W49_CHECKPOINT_CHARGE_PRESERVATION")
    return {
        "format": CHARGE_PRESERVATION, "status": "OPEN", "scope": "DECLARED_SCOPE_ONLY",
        "request_sha256": adopted_request_sha256,
        "reports": [
            {key: report[key] for key in ("report_sha256", "capture_sha256", "issued_reservation")}
            for report in prepared
        ],
        "risk_journal_head": first["risk_journal_head"], "w49_attempts": first["w49_attempts"],
        "ordered_reservations": ordered, "charged_risk": first["charged_risk"],
        "conditional_family_limit": first["conditional_family_limit"],
        "formal_intake": "GEOLEAN-IN-W49-A04", "producer": "GL-W49-A04-HANDOFF",
        "required_theorem": CHARGE_THEOREM,
        "remaining_premises": first["remaining_premises"],
        "kernel_checked": False, "global_hidden_study_completeness": False,
        "promotion_authorized": False,
    }


def prepare_selected_checkpoint_charge_preservation(
    selection_raw, *, adopted_selection_sha256, originals, risk_registry, promotion_gates,
    trust, now, max_age, budget=None,
):
    """Prepare the host-selected issued and declined originals for W49-A04."""
    budget = budget or Budget()
    limits = budget.limits
    prefix = "W49_CHECKPOINT_CHARGE_SELECTION"
    require(isinstance(trust, TrustSnapshot) and trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    require(type(selection_raw) is bytes and len(selection_raw) <= limits.bytes
            and raw_digest(selection_raw) == adopted_selection_sha256
            and isinstance(originals, Mapping), prefix)
    blocked = trust.withdrawn | trust.advisories
    require(adopted_selection_sha256 not in blocked, prefix + "_RESTRICTED")
    selection = fields(decode(selection_raw, limits), ("format", "request", "issued", "declined"), prefix)
    require(selection["format"] == CHARGE_SELECTION, prefix)
    issued, declined = (fields(selection[role], ("report", "capture"), prefix)
                        for role in ("issued", "declined"))
    request_pin = selection["request"]
    read = original_reader(originals.__getitem__, blocked | {adopted_selection_sha256}, prefix=prefix)
    request = read(request_pin, limits.bytes)
    pairs = [
        {"report": read(pair["report"], limits.bytes), "capture": read(pair["capture"], limits.bytes),
         "adopted_capture_sha256": pair["capture"]}
        for pair in (issued, declined)
    ]
    require(len({request_pin, *issued.values(), *declined.values()}) == 5, prefix + "_ALIAS")
    require(len(selection_raw) + len(request) + sum(
        len(pair["report"]) + len(pair["capture"]) for pair in pairs
    ) <= limits.bytes, "BYTE_LIMIT")
    result = prepare_recorded_checkpoint_charge_preservation(
        request, pairs, adopted_request_sha256=request_pin, originals=originals,
        risk_registry=risk_registry, promotion_gates=promotion_gates, trust=trust,
        now=now, max_age=max_age, budget=budget,
    )
    issued_result, declined_result = result["reports"]
    require(issued_result["issued_reservation"] is not None and declined_result["issued_reservation"] is None,
            prefix + "_ISSUANCE")
    heads = {result["risk_journal_head"], *(row["lineage_head"] for row in result["w49_attempts"])}
    require(blocked.isdisjoint(heads), prefix + "_RESTRICTED")
    return {
        **result, "format": SELECTED_CHARGE_PREPARATION, "selection_sha256": adopted_selection_sha256,
        "trust_snapshot_sha256": trust.identity(),
    }


def prepare_recorded_checkpoint_resumption(
    request_raw, report_pairs, *, adopted_request_sha256, adopted_reports, originals,
    risk_registry, promotion_gates, trust, now, max_age, budget=None,
):
    """Prepare two complete original reports for immutable GeoLean resumption."""
    budget = budget or Budget()
    selected = fields(adopted_reports, ("original_report", "resumed_report"),
                      "LANGUAGE_CHECKPOINT_RESUMPTION_SELECTION")
    charged = prepare_recorded_checkpoint_charge_preservation(
        request_raw, report_pairs, adopted_request_sha256=adopted_request_sha256,
        originals=originals, risk_registry=risk_registry, promotion_gates=promotion_gates,
        trust=trust, now=now, max_age=max_age, budget=budget,
    )
    before, after = charged["reports"]
    require(before["report_sha256"] == selected["original_report"] and
            after["report_sha256"] == selected["resumed_report"],
            "LANGUAGE_CHECKPOINT_RESUMPTION_SELECTION")

    # The charge-only route deliberately allows separately selected outcomes
    # or issuance. Retaining the same execution needs the complete report.
    original, resumed = (decode(pair["report"], budget.limits) for pair in report_pairs)
    require(canonical(original, budget.limits) == canonical(resumed, budget.limits),
            "LANGUAGE_CHECKPOINT_RESUMPTION_REPORT_CHANGED")
    return {
        **charged,
        "format": RESUMPTION,
        "formal_intake": "GEOLEAN-IN-W49-LANG01",
        "producer": "GL-W49-LANG01-HANDOFF",
        "required_theorem": RESUMPTION_THEOREM,
        "selected_originals": {"request": adopted_request_sha256, **selected},
        "same_complete_report": True,
        "remaining_premises": [
            *charged["remaining_premises"],
            "Bind the selected captures to the installed typed source, imported modules, effect trace and actual resume.",
        ],
    }
