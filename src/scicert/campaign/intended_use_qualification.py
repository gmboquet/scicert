"""Replay an intended-use decision at a host-selected time."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..evidence.attestations import require_independent_reviewer
from ..evidence.geolean_handoff_common import LIMITS, authenticate, fields, original_reader, verify_source_index
from ..evidence.shared_systematic_consistency import prepare_original_shared_systematic
from ..numerics.rational import rational
from ..policy.trust_snapshot import TrustSnapshot
from .validation_protocol import verify_protected_validation

REQUEST = "scicert-intended-use-qualification-request/1"
REVIEW = "scicert-intended-use-domain-review/1"
WORLD = "scicert-intended-use-shared-systematic-world/1"
_PREFIX = "INTENDED_USE_QUALIFICATION"


def domain_review_statement(*, selection, packet, plan, decision):
    """Build the detached statement signed by the designated domain reviewer."""
    return {"format": REVIEW, "qualification_request_sha256": raw_digest(selection),
            "validation_packet_sha256": raw_digest(packet), "validation_plan_sha256": plan,
            "decision": decision}


def _check_worlds(roster, worlds, result, *, scope, selected, unit, read, originals, budget):
    code = _PREFIX + "_WORLD_BINDING"
    observations = {}
    for row in result["observation_records"]:
        if row["partition"] == "validation":
            observations.setdefault(row["regime"], {})[row["id"]] = row

    def open_original(ref):
        pin = verify_source_index(ref, read, budget, prefix=_PREFIX)
        return decode(read(pin, ref["bytes"]), budget.limits)

    wanted_unit = raw_digest(canonical(unit))
    regimes, witnesses = set(), []
    for registration, world in zip(roster, worlds, strict=True):
        scope_ref = registration["scope"]["world"]
        if scope_ref["sha256"] not in originals:
            continue
        anchor = fields(open_original(scope_ref),
                        ("format", "checkpoint", "validation_request", "regime", "hypothesis", "readings"), code)
        regime = anchor["regime"]
        require(anchor["format"] == WORLD and anchor["checkpoint"] == selected["checkpoint"]
                and anchor["validation_request"] == selected["validation_request"]
                and type(regime) is str and regime in scope and regime in observations
                and type(anchor["hypothesis"]) is str and anchor["hypothesis"]
                and registration["scope"]["unit"]["sha256"] == wanted_unit, code)
        ids = anchor["readings"]
        require(type(ids) is list and all(type(identifier) is str for identifier in ids)
                and len(ids) == len(registration["readings"]) == len(observations[regime])
                and set(ids) == observations[regime].keys(), code)
        regimes.add(regime)
        for identifier, reading in zip(ids, registration["readings"], strict=True):
            original = observations[regime][identifier]
            if reading["prediction"]["sha256"] in originals:
                prediction = open_original(reading["prediction"])
                require(rational(prediction["value"]) == rational(original["predicted_value"]), code)
            if reading["observation"]["sha256"] in originals:
                measurement = open_original(reading["observation"])["measured"]
                bracket = original.get("observed_interval", [original["observed_value"]] * 2)
                require(bracket is not None and
                        [rational(measurement[endpoint]) for endpoint in ("lower", "upper")]
                        == [rational(bound) for bound in bracket], code)
        if world["outcome"] == "conditional-compatible":
            # The source checker recomputed this endpoint against every selected band.
            witnesses.append({"world": scope_ref, "regime": regime, "bias": world["bounds"]["band"]["lower"]})
    return {"covered_regimes": sorted(regimes), "conditional_bias_witnesses": witnesses}


def verify_intended_use_qualification(packet, *, selection, adopted_selection_sha256, request, review,
                                      attachments, ledger, exposures, generation, checkpoint, trust,
                                      now, max_age, budget=None):
    """Reproduce the local decision and keep open application and transport obligations."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), _PREFIX + "_TRUST")
    require(isinstance(attachments, Mapping) and
            all(type(raw) is bytes and 0 < len(raw) <= limits.bytes
                for raw in (packet, request, selection)), _PREFIX + "_INPUT")
    selection_pin, packet_pin, request_pin = map(raw_digest, (selection, packet, request))
    require(selection_pin == adopted_selection_sha256, _PREFIX + "_SELECTION")
    selected = fields(decode(selection, limits),
                      ("format", "checkpoint", "validation_request", "world_request", "authority"),
                      _PREFIX + "_SELECTION")
    require(selected["format"] == REQUEST and selected["checkpoint"] == checkpoint
            and selected["validation_request"] == request_pin, _PREFIX + "_SELECTION")
    authority = fields(selected["authority"], ("reviewer", "candidate_producer", "measurement_custodian"),
                       _PREFIX + "_AUTHORITY")
    issuers = trust.issuers
    require(all(type(role) is str and role in issuers for role in authority.values()), _PREFIX + "_AUTHORITY")
    signer = authority["reviewer"]
    producers = {authority["candidate_producer"], authority["measurement_custodian"]}
    blocked = trust.withdrawn | trust.advisories
    occupied = {selection_pin, packet_pin, request_pin, trust.identity(), checkpoint}
    require(blocked.isdisjoint(occupied), _PREFIX + "_RESTRICTED")
    read = original_reader(attachments.__getitem__, blocked | {selection_pin, packet_pin, request_pin}, prefix=_PREFIX)
    read(checkpoint)

    result = verify_protected_validation(packet, request=request, ledger=ledger, exposures=exposures,
                                         generation=generation, checkpoint=checkpoint, attachments=attachments,
                                         trust=trust, now=now, max_age=max_age)
    custody_dependencies = set(result["authority_dependencies"])
    for role in producers | custody_dependencies.intersection(issuers):
        key = issuers[role]["public_key"]
        require(blocked.isdisjoint({role, "issuer:" + role, key, "issuer-key:" + key,
                                    raw_digest(bytes.fromhex(key))}), _PREFIX + "_RESTRICTED")
    require(blocked.isdisjoint(custody_dependencies), _PREFIX + "_RESTRICTED")
    require_independent_reviewer(issuers, signer, *sorted(producers | custody_dependencies.intersection(issuers)))
    receipts = result["confirmation_records"]
    result_time = max(max(receipt["feedback_at"], receipt["feedback_issued_at"]) for receipt in receipts)
    require(result_time <= now, _PREFIX + "_RESULT_TIME")

    value, target = decode(packet, limits), decode(request, limits)
    legacy_world = value["world_analysis"]
    world_pin = verify_source_index(selected["world_request"], read, budget, prefix=_PREFIX)
    report_pin = legacy_world["compatibility_digest"]
    require(world_pin == legacy_world["nonvacuity_digest"] and
            world_pin != report_pin and occupied.isdisjoint((world_pin, report_pin)), _PREFIX + "_WORLD_SELECTION")
    world_request = read(world_pin, limits.bytes)
    world_report = read(report_pin, limits.bytes)
    checked_world = prepare_original_shared_systematic(
        world_request, world_report, adopted_request_sha256=world_pin, originals=attachments,
        restricted=blocked | occupied, budget=budget,
    )["outcome"]
    declared_state = {"conditional-compatible": "compatible", "open": "unknown", "contradictory": "contradictory"}
    require(declared_state[checked_world["decision"]] == legacy_world["status"], _PREFIX + "_WORLD_STATUS")
    scope = value["scope"]["regimes"]
    require(scope and all(type(regime) is str and regime for regime in scope)
            and len(scope) == len(set(scope)), _PREFIX + "_REGIME")
    world_scope = _check_worlds(decode(world_request, limits)["worlds"], checked_world["worlds"], result,
                                scope=set(scope), selected=selected, unit=target["threshold_unit"],
                                read=read, originals=attachments, budget=budget)

    review_status, review_origins = "pending", None
    if review is not None:
        occupied.update({world_pin, report_pin, *custody_dependencies})
        review_pin = verify_source_index(review, read, budget, prefix=_PREFIX)
        require(review_pin not in occupied, _PREFIX + "_REVIEW_ALIAS")
        issuer = issuers[signer]
        require(issuer["valid_from"] <= now <= issuer["valid_until"], _PREFIX + "_AUTHORITY")
        review_status = value["review"]["decision"]
        statement = domain_review_statement(selection=selection, packet=packet, plan=result["validation_plan"],
                                            decision=review_status)
        issued_at, origins = authenticate(
            review_pin, statement, signer=signer, purpose="review", subject=selection_pin, trust=trust,
            now=now, max_age=max_age, read=read, occupied=occupied | {review_pin}, prefix=_PREFIX,
        )
        require(result_time <= issued_at, _PREFIX + "_REVIEW_ORDER")
        review_origins = {"signer_id": signer, "issued_at": issued_at, "statement": statement, **origins}

    reasons = []
    if review_status == "pending":
        reasons.append("accountable-domain-review")
    if checked_world["decision"] == "open" or set(world_scope["covered_regimes"]) != set(scope):
        reasons.append("compatible-nonempty-worlds")
    if result["extrapolation_warrant_required"]:
        reasons.append("checked-regime-transport")
    if not result["source_bound_observations"] or not result["source_bound_calibration"]:
        reasons.append("source-bound-observations-and-calibration")

    interval = result.get("held_out_excess_interval")
    lower = result.get("held_out_excess_bound") if interval is None else interval[0]
    exceeds = lower is not None and rational(lower) > rational(target["threshold"])
    if exceeds or checked_world["decision"] == "contradictory" or review_status == "reject":
        decision = "REJECTED"
    elif reasons or result["status"] != "LOCAL_DECISION_VERIFIED":
        decision = "OPEN"
        if result["status"] == "OPEN":
            reasons.append("held-out-validation")
    else:
        decision = "LOCAL_INTENDED_USE_DECISION_VERIFIED"

    return {
        "format": "scicert-intended-use-qualification-decision/1", "status": decision,
        "evaluation_time": now, "trust_snapshot_sha256": trust.identity(), "request_sha256": selection_pin,
        "intended_use": target["intended_use"], "requested_regimes": scope, "outstanding": reasons,
        "review_status": review_status, "authenticated_review": review_origins,
        "compatibility": {**world_scope, "request_sha256": world_pin, "report_sha256": report_pin,
                          "decision": checked_world["decision"]},
        "validation": result, "physical_qualification": "NOT_ESTABLISHED",
    }
