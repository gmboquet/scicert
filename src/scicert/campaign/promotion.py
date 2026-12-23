"""Durable host promotion of checkpoint identities after independent fixed-suite review.

Version 1 uses evaluator-supplied utilities and uncertainty losses. Version 2
recomputes paired absolute errors and bounded utilities from frozen predictions
and protected measurement bytes and adds two physical-error gates. Both versions
retain the independent review and uncertainty-loss gate. Checkpoint execution
and instrument accuracy remain separate obligations.

Version 3 also recomputes each uncertainty loss from a precommitted central
prediction interval at a fixed coverage level. Thresholds operate on positively
scaled, unbounded proper scores and weighted score changes in physical units.

Version 4 independently executes both linear checkpoints on adopted predictor
tables and verifies the central intervals against fixed offsets in the target unit.
"""
from contextlib import contextmanager
from fractions import Fraction
from math import comb
from pathlib import Path
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from ..evidence import prequential_skill
from ..numerics.rational import format_q, rational
from ..policy.training_import import SQLiteTrainingStore
from ..policy.trust_snapshot import TrustSnapshot
from .lineage import TrainingLineage
from . import decision_fit, decision_harness, decision_transfer, draw_witness, forward_proof, frame_proof, identification_promotion, scientific_transfer
from . import calibrated_promotion, calibration_epochs, metrology_authority, observed_promotion, owner_criterion, promotion_family, promotion_panel, promotion_risk, routed_forecast


FORMAT = "scicert-checkpoint-promotion-protocol/1"
EVALUATION = "scicert-checkpoint-promotion-evaluation/1"
OBSERVED_FORMAT = "scicert-checkpoint-promotion-protocol/2"
OBSERVED_EVALUATION = "scicert-checkpoint-promotion-evaluation/2"
INTERVAL_FORMAT = "scicert-checkpoint-promotion-protocol/3"
INTERVAL_EVALUATION = "scicert-checkpoint-promotion-evaluation/3"
EXECUTED_FORMAT = "scicert-checkpoint-promotion-protocol/4"
EXECUTED_EVALUATION = "scicert-checkpoint-promotion-evaluation/4"
OBSERVED_FORMATS = (OBSERVED_FORMAT, INTERVAL_FORMAT, EXECUTED_FORMAT)
ORIGINAL_FORMATS = (*OBSERVED_FORMATS, identification_promotion.FORMAT)
INTERVAL_FORMATS = (INTERVAL_FORMAT, EXECUTED_FORMAT)
REPORT_FORMATS = {FORMAT: EVALUATION, OBSERVED_FORMAT: OBSERVED_EVALUATION,
                  INTERVAL_FORMAT: INTERVAL_EVALUATION, EXECUTED_FORMAT: EXECUTED_EVALUATION,
                  identification_promotion.FORMAT: identification_promotion.EVALUATION}
SIGNED = "scicert-checkpoint-promotion-authorization/1"
ROLLBACK = "scicert-checkpoint-promotion-rollback/1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z", re.ASCII)
_NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}\Z", re.ASCII)
BLOCK_NULL = "conditional-block-win-probability-at-most-one-half/v1"
_AUTHORITY = {"scope": "local checkpoint identity selection on the adopted evaluation suite",
              "deployment_performed": False, "scientific_qualification_established": False,
              "training_readiness_established": False, "independent_sampling_established": False}


def identity(document):
    """Subject to sign for each protocol, evaluation or rollback declaration."""
    return raw_digest(canonical(document))


def _authority_dependencies(witness):
    envelope = witness["envelope"]
    return {identity(envelope), envelope["signer_id"], envelope["subject"],
            envelope["payload"]["sha256"], envelope["signature"]["sha256"]}


def authorization(subject, action):
    """Exact attestation body for ADOPT, REPORT, APPROVE, REJECT or ROLLBACK."""
    return {"format": SIGNED, "subject": subject, "action": action}


def _fields(obj, fields, code):
    require(type(obj) is dict and set(obj) == set(fields), code)


def _digest(x):
    require(type(x) is str and _DIGEST.fullmatch(x), "PROMOTION_DIGEST")


def _name(x):
    require(type(x) is str and _NAME.fullmatch(x), "PROMOTION_NAME")


def _protocol(raw, *, prospective=False):
    require(type(raw) is bytes and len(raw) <= 262144, "PROMOTION_PROTOCOL_BYTES")
    p = decode(raw)
    require(type(p) is dict, "PROMOTION_PROTOCOL_FIELDS")
    extra = {"confirmation", "paired_skill_test"}.intersection(p)
    if "pilot_campaign" in p:
        extra.add("pilot_campaign")
        scope = p["pilot_campaign"]
        _fields(scope, ("case", "selection_sha256", "release_sha256"), "PROMOTION_PILOT_CAMPAIGN_SCOPE")
        _name(scope["case"])
        _digest(scope["selection_sha256"])
        _digest(scope["release_sha256"])
    if p.get("format") == identification_promotion.FORMAT:
        extra.add("decision_scoring")
        extra.update({"decision_transfer", "decision_harnesses", "decision_frame_source", "frame_proof", "forward_proof"}.intersection(p))
    if p.get("format") in OBSERVED_FORMATS:
        extra.add("observed_scoring")
    if "transfer_design" in p and p.get("format") in INTERVAL_FORMATS:
        extra.add("transfer_design")
    _fields(p, {"format", "campaign", "baseline", "candidate", "producer", "adopter", "evaluator", "reviewer",
                "suite_digest", "harness_digest", "inference_budget", "tool_budget", "cases",
                "minimum_mean_utility_gain", "maximum_mean_uncertainty_loss_increase", "maximum_case_utility_drop"} | extra,
            "PROMOTION_PROTOCOL_FIELDS")
    require(type(p["format"]) is str and p["format"] in REPORT_FORMATS and p["baseline"] != p["candidate"], "PROMOTION_PROTOCOL")
    if prospective:
        require("decision_transfer" in p and p["candidate"] is None, "DECISION_STUDY_TEMPLATE")
    else:
        _digest(p["candidate"])
    for key in ("suite_digest", "harness_digest", "baseline"):
        _digest(p[key])
    for key in ("campaign", "producer", "adopter", "evaluator", "reviewer"):
        _name(p[key])
    cases = p["cases"]
    require(type(cases) is list and 1 <= len(cases) <= 1024, "PROMOTION_CASES")
    for case in cases:
        _name(case)
    require(len(cases) == len(set(cases)), "PROMOTION_CASES")
    require(type(p["inference_budget"]) is int and 0 < p["inference_budget"] <= 2**31
            and type(p["tool_budget"]) is int and 0 <= p["tool_budget"] <= 2**31, "PROMOTION_BUDGET")
    for key in ("minimum_mean_utility_gain", "maximum_mean_uncertainty_loss_increase", "maximum_case_utility_drop"):
        threshold = rational(p[key], 128)
        if p["format"] not in INTERVAL_FORMATS or key != "maximum_mean_uncertainty_loss_increase":
            require(0 <= threshold <= 1, "PROMOTION_THRESHOLD")
    if "confirmation" in p:
        c = p["confirmation"]
        _fields(c, ("purpose", "generation", "cases"), "PROMOTION_CONFIRMATION_FORMAT")
        require(c["purpose"] == "promotion-evaluation" and type(c["cases"]) is list
                and len(c["cases"]) == len(cases), "PROMOTION_CONFIRMATION_FORMAT")
        _digest(c["generation"])
        for case, row in zip(cases, c["cases"], strict=True):
            _fields(row, ("case", "source", "holdout"), "PROMOTION_CONFIRMATION_CASE")
            require(row["case"] == case, "PROMOTION_CONFIRMATION_CASE")
            _digest(row["source"])
            _digest(row["holdout"])
        for column in ("source", "holdout"):
            require(len({r[column] for r in c["cases"]}) == len(cases), "PROMOTION_REUSED_CONFIRMATION_CASE")
    if "paired_skill_test" in p:
        plan = p["paired_skill_test"]
        require(type(plan) is dict, "PROMOTION_BLOCK_TEST")
        fields = {"null", "case_blocks", "minimum_block_gain", "alpha"}
        if promotion_panel.enabled(p):
            fields.add("finite_panel")
        if "sequential_rule" in plan:
            fields.add("sequential_rule")
        if "campaign_risk" in plan:
            fields.add("campaign_risk")
        _fields(plan, fields, "PROMOTION_BLOCK_TEST")
        require(type(plan["case_blocks"]) is dict and
                set(plan["case_blocks"]) == set(cases) and 0 < rational(plan["alpha"], 128) < 1 and
                0 <= rational(plan["minimum_block_gain"], 128) < 1, "PROMOTION_BLOCK_TEST")
        for name in plan["case_blocks"].values():
            _name(name)
        if promotion_panel.enabled(p):
            require(p["format"] in ORIGINAL_FORMATS, "PROMOTION_PANEL_ORIGINALS_REQUIRED")
            promotion_panel.validate(plan, cases)
        else:
            require(plan["null"] == BLOCK_NULL, "PROMOTION_BLOCK_TEST")
        if "sequential_rule" in plan:
            prequential_skill.validate(plan["sequential_rule"], cases, plan["case_blocks"])
        if "campaign_risk" in plan:
            promotion_risk.validate(plan)
    if p["format"] in OBSERVED_FORMATS:
        observed_promotion.validate_plan(p, intervals=p["format"] in INTERVAL_FORMATS, executed=p["format"] == EXECUTED_FORMAT)
    if "decision_scoring" in p:
        identification_promotion.validate(p)
        if "decision_transfer" in p:
            decision_transfer.validate(p)
        if "frame_proof" in p:
            frame_proof.validate(p)
        if "forward_proof" in p:
            forward_proof.validate(p)
        if "decision_frame_source" in p:
            from ..evidence.measurement_context import label
            source = p["decision_frame_source"]
            require("decision_transfer" in p and type(source) is dict and set(source) == {"sha256", "binding", "modules"}
                    and label(source["binding"]) and type(source["modules"]) is list, "SOURCE_DECISION_FRAME")
            for key in (source["sha256"], *source["modules"]):
                _digest(key)
            require(source["modules"] == sorted(set(source["modules"])) and source["sha256"] not in source["modules"],
                    "SOURCE_DECISION_FRAME")
        if "decision_harnesses" in p:
            decision_harness.validate(p)
    if "transfer_design" in p:
        scientific_transfer.check_scoring(p)
    return p


def _roles(p, trust):
    ids = [p[k] for k in ("producer", "adopter", "evaluator", "reviewer")]
    issuers = trust.issuers
    require(all(i not in trust.withdrawn for i in ids), "WITHDRAWN_ATTESTATION")
    require(len(set(ids)) == 4 and all(i in issuers for i in ids)
            and len({issuers[i]["public_key"] for i in ids}) == 4, "PROMOTION_ROLE_SEPARATION")
    if draw_witness.config(p):
        require(draw_witness.role_authorities(p, trust).isdisjoint(trust.withdrawn | trust.advisories),
                "DRAW_WITNESS_AUTHORITY_WITHDRAWN")


def _signed(subject, signer, purpose, action, attestation, attachments, trust, now, max_age):
    require(type(attestation) is dict and attestation.get("signer_id") == signer, "PROMOTION_SIGNER")
    require(identity(attestation) not in trust.withdrawn, "WITHDRAWN_ATTESTATION")
    body = verify_attestation(attestation, attachments, trust.issuers, subject=subject, purpose=purpose,
                              evaluation_time=now, max_age=max_age, withdrawn=trust.withdrawn)
    require(body == authorization(subject, action), "PROMOTION_SIGNED_ACTION")
    return {"envelope": attestation,
            "payload": attachments[attestation["payload"]["sha256"]].hex(),
            "signature": attachments[attestation["signature"]["sha256"]].hex()}


def _restore(witness):
    a = witness["envelope"]
    return a, {a["payload"]["sha256"]: bytes.fromhex(witness["payload"]),
               a["signature"]["sha256"]: bytes.fromhex(witness["signature"])}


def _campaign_authority(con, allocation, approved, *, protocol_id, trust, now):
    if allocation is None:
        return set()
    enrollment = allocation["enrollment"]
    if enrollment != protocol_id:
        raw, = con.execute("SELECT adoption FROM promotion_freezes WHERE id=?", (enrollment,)).fetchone()
        approved = decode(raw)
        envelope, attachments = _restore(approved)
        _signed(enrollment, allocation["adopter"], "protocol-commitment", "ADOPT", envelope, attachments, trust, now, None)
    return _authority_dependencies(approved)


def _family_authority(con, p, allocation, approved, trust, now, lineage):
    family = (allocation or {}).get("registered_family")
    if family is None:
        return set()
    require(family["reserved_at"] < approved["envelope"]["issued_at"] <= now, "PROMOTION_FAMILY_ORDER")
    return promotion_family.authority(con, family["family_digest"], trust, now, lineage=lineage, protocol=p)


def _block_skill(p, gains, *, calibrated=None):
    """One sign per predeclared block, including ties as failures to exceed the margin."""
    plan = p["paired_skill_test"]
    margin = rational(plan["minimum_block_gain"])
    totals = {}
    for case, gain in zip(p["cases"], gains, strict=True):
        block = plan["case_blocks"][case]
        total, size = totals.get(block, (Fraction(0), 0))
        total += gain
        require(max(abs(total.numerator).bit_length(), total.denominator.bit_length()) <= 2048,
                "PROMOTION_ARITHMETIC_LIMIT")
        totals[block] = (total, size + 1)
    means = {name: total / size for name, (total, size) in totals.items()}
    if calibrated is not None:
        means = {name:rational(calibrated["metrics"]["block:"+name]["lower"],2048) for name in means}
    if promotion_panel.enabled(p):
        return promotion_panel.evidence(plan, means, margin)
    wins = sum(gain > margin for gain in means.values())
    n = len(means)
    if "sequential_rule" in plan:
        evidence = prequential_skill.evaluate(plan["sequential_rule"], means, margin, rational(plan["alpha"]))
        return {"null":BLOCK_NULL, "ordered_blocks":list(means),
                "block_mean_gains":{k:format_q(v) for k,v in means.items()},
                "minimum_block_gain":plan["minimum_block_gain"], "wins":wins, "blocks":n, "alpha":plan["alpha"],
                "sequential_evidence":evidence, "p_value_upper":evidence["anytime_p_value_upper"],
                "at_or_below_alpha":evidence["at_or_below_alpha"],
                "joint_sampling_premise_established":False, "cross_generation_risk_control_established":False}
    # If each successive block has conditional chance of a win <= 1/2,
    # the upper tail is bounded by Binomial(n, 1/2), even for unequal blocks.
    tail = Fraction(sum(comb(n, k) for k in range(wins, n + 1)), 2 ** n)
    return {"null": BLOCK_NULL, "ordered_blocks": list(means), "block_mean_gains": {
                k: format_q(v) for k, v in means.items()},
            "minimum_block_gain": plan["minimum_block_gain"], "wins": wins, "blocks": n,
            "p_value_upper": format_q(tail), "alpha": plan["alpha"],
            "at_or_below_alpha": tail <= rational(plan["alpha"]),
            "joint_sampling_premise_established": False, "cross_generation_risk_control_established": False}


def original_dependencies(p):
    if "decision_scoring" in p:
        return identification_promotion.dependencies(p)
    return observed_promotion.dependencies(p) if "observed_scoring" in p else set()


def _scores(raw, full, protocol_id, *, panel_draw=None, calibration_cutoff=None, preparing_frame=False):
    p = promotion_panel.project(full, protocol_id, panel_draw)
    observed = p["format"] in OBSERVED_FORMATS
    decisions = "decision_scoring" in p
    interval = p["format"] in INTERVAL_FORMATS
    require(type(raw) is bytes and len(raw) <= (8_000_000 if observed or decisions else 2097152), "PROMOTION_REPORT_BYTES")
    e = decode(raw)
    extra = {"confirmation_exposures"} if "confirmation" in p else set()
    if panel_draw is not None:
        extra.add("panel_draw")
        require(type(e) is dict and canonical(e.get("panel_draw")) == canonical(panel_draw), "PROMOTION_PANEL_DRAW")
    if observed or decisions:
        extra.add("observed_originals")
    if "frame_proof" in full and not preparing_frame:
        extra.add("frame_certificate")
    if "forward_proof" in full and not preparing_frame:
        extra.add("forward_certificates")
    if draw_witness.config(full):
        extra.add("draw_witness")
    _fields(e, {"format", "protocol", "baseline", "candidate", "suite_digest", "metric_harness_digest",
                "baseline_budget", "candidate_budget", "rows"} | extra, "PROMOTION_REPORT_FIELDS")
    if "confirmation" in p:
        exposures = e["confirmation_exposures"]
        require(type(exposures) is list and len(exposures) == len(p["cases"]), "PROMOTION_CONFIRMATION_EXPOSURES")
        for exposure in exposures:
            _digest(exposure)
        require(len(set(exposures)) == len(exposures), "PROMOTION_CONFIRMATION_EXPOSURES")
    require(e["format"] == REPORT_FORMATS[p["format"]] and e["protocol"] == protocol_id and e["baseline"] == p["baseline"]
            and e["candidate"] == p["candidate"] and e["suite_digest"] == p["suite_digest"]
            and e["metric_harness_digest"] == p["harness_digest"], "PROMOTION_REPORT_BINDING")
    expected = {"inference": p["inference_budget"], "tools": p["tool_budget"]}
    require(all(canonical(e[key]) == canonical(expected) for key in ("baseline_budget", "candidate_budget")),
            "PROMOTION_UNMATCHED_BUDGETS")
    rows = e["rows"]
    require(type(rows) is list and len(rows) == len(p["cases"]), "PROMOTION_CASE_COVERAGE")
    gains, losses = [], []
    comparison = None
    if observed:
        maximum = 1026 if p["format"] == EXECUTED_FORMAT else 768
        calibration = p["observed_scoring"].get("measurement_calibration")
        if calibration is not None:
            maximum += 2*len(calibration["groups"])
        comparison = observed_promotion.score_originals(p, _unpack_observed(e["observed_originals"], max_files=maximum))
    if decisions:
        opened = _unpack_observed(e["observed_originals"], max_files=len(identification_promotion.dependencies(p)))
        comparison = identification_promotion.score_originals(p, opened, full_protocol=full)
    for i, (case, row) in enumerate(zip(p["cases"], rows, strict=True)):
        finding = identification_promotion.measurement_finding(comparison["cases"][i]) if decisions else {}
        _fields(row, {"case", "baseline_utility", "candidate_utility", "baseline_uncertainty_loss",
                      "candidate_uncertainty_loss", *finding}, "PROMOTION_ROW_FIELDS")
        if finding:
            require(canonical(row["measurement_finding"]) == canonical(finding["measurement_finding"]),
                    "PROMOTION_MEASUREMENT_WITNESS_MISMATCH")
        require(row["case"] == case, "PROMOTION_CASE_COVERAGE")
        b, c = (rational(row[k], 2048 if decisions or p["format"] == EXECUTED_FORMAT else 128)
                for k in ("baseline_utility", "candidate_utility"))
        ub, uc = (rational(row[k], 2048 if interval or decisions else 128)
                  for k in ("baseline_uncertainty_loss", "candidate_uncertainty_loss"))
        require(0 <= b <= 1 and 0 <= c <= 1 and min(ub,uc) >= 0 and (interval or max(ub,uc) <= 1), "PROMOTION_SCORE_RANGE")
        if observed or decisions:
            expected_row = comparison["cases"][i]
            require(all(row[k] == expected_row[k] for k in ("baseline_utility", "candidate_utility")),
                    "PROMOTION_OBSERVED_UTILITY_MISMATCH")
            if decisions:
                require(all(row[k] == expected_row[k] for k in ("baseline_uncertainty_loss", "candidate_uncertainty_loss")),
                        "PROMOTION_IDENTIFICATION_BRIER_MISMATCH")
            if interval:
                require(all(row[role+"_uncertainty_loss"] == expected_row[role+"_interval"]["normalized_score"]
                            for role in ("baseline","candidate")), "PROMOTION_INTERVAL_LOSS_MISMATCH")
        gains.append(c-b)
        losses.append(uc-ub)
    # Guard exact sums across heterogeneous input denominators before building a receipt.
    def mean(values):
        total = Fraction(0)
        for v in values:
            total += v
            require(max(abs(total.numerator).bit_length(), total.denominator.bit_length()) <= 2048,
                    "PROMOTION_ARITHMETIC_LIMIT")
        return total / len(values)
    gain, loss, drop = mean(gains), mean(losses), max(Fraction(0), -min(gains))
    calibrated = comparison.get("calibrated_comparison") if comparison else None
    if calibrated is not None:
        bounds = calibrated["metrics"]
        gain = rational(bounds["mean_utility_gain"]["lower"],2048)
        loss = rational(bounds["mean_uncertainty_loss_increase"]["upper"],2048)
        drop = rational(calibrated["worst_case_utility_drop_upper"],2048)
    scores = {"mean_utility_gain": format_q(gain), "mean_uncertainty_loss_increase": format_q(loss),
              "worst_case_utility_drop": format_q(drop), "case_count": len(rows)}
    checks = {"mean_utility_gain": gain >= rational(p["minimum_mean_utility_gain"], 128),
              "mean_uncertainty_loss_increase": loss <= rational(p["maximum_mean_uncertainty_loss_increase"], 128),
              "worst_case_utility_drop": drop <= rational(p["maximum_case_utility_drop"], 128)}
    if "paired_skill_test" in p:
        scores["paired_skill_test"] = _block_skill(p, gains, calibrated=calibrated)
        checks["paired_block_skill"] = scores["paired_skill_test"]["at_or_below_alpha"]
    if decisions:
        scores["identification_comparison"] = comparison
        if "decision_transfer" in p:
            transfer = decision_transfer.assess_protocol(full, comparison["cases"])
            scores["decision_transfer"] = transfer
            if len(p["cases"]) < len(full["cases"]):
                scores["case_score_scope"] = "pooled scores, worst observed drop and abstention comparisons use only opened cases"
                scores["registered_case_count"] = len(full["cases"])
            checks["every_decision_transfer_cell"] = transfer["all_cells_meet_requirements"]
        checks["informative_decision_success"] = comparison["meets_informative_fraction"]
        checks["improves_over_always_abstaining"] = comparison["beats_always_abstain"]
        if "decision_harnesses" in p:
            factorial = comparison.pop("factorial_harnesses")
            if "paired_skill_test" in p:
                # The claim requires gain under both harnesses. Under the joint null at
                # least one arm has a true null, so rejecting both consumes one local level.
                alternate_gains = (rational(row["candidate_alternate"], 2048) - rational(row["baseline_alternate"], 2048)
                                   for row in factorial["rows"])
                alternate_test = _block_skill(p, alternate_gains)
                reference_test = scores["paired_skill_test"]
                passed = reference_test["at_or_below_alpha"] and alternate_test["at_or_below_alpha"]
                factorial["paired_skill_test"] = {"rule": "intersection-union-block-skill/v1",
                    "alternate": alternate_test, "reference_p_value_upper": reference_test["p_value_upper"],
                    "p_value_upper": format_q(max(rational(reference_test["p_value_upper"]),
                                                  rational(alternate_test["p_value_upper"]))),
                    "alpha": p["paired_skill_test"]["alpha"], "at_or_below_alpha": passed}
                factorial["checks"]["paired_skill_under_both_harnesses"] = passed
            factorial["checks"]["reference_requirements"] = all(checks.values())
            factorial["all_requirements_met"] = all(factorial["checks"].values())
            scores["decision_factorial_harnesses"] = factorial
            checks["decision_harness_comparison"] = factorial["all_requirements_met"]
    if observed:
        plan = p["observed_scoring"]
        scores["observed_comparison"] = comparison
        if "transfer_design" in p:
            transfer = scientific_transfer.assess(p, comparison)
            scores["scientific_transfer"] = transfer
            checks["every_transfer_cell"] = transfer["all_cells_meet_requirements"]
        mae_gain, increase = comparison["weighted_mae_gain"], comparison["worst_case_error_increase"]
        if calibrated is not None:
            scores["threshold_basis"] = "uniform-over-shared-instrument-corrections"
            if "all_instruments_within_drift_limit" in calibrated:
                if calibration_cutoff is not None:
                    for device in calibrated["corrections"].values():
                        calibration_epochs.check_recorded_by(device, calibration_cutoff)
                scores["threshold_basis"] = "uniform-over-bracketed-instrument-epoch-corrections"
                checks["instrument_drift_within_limit"] = calibrated["all_instruments_within_drift_limit"]
            mae_gain = bounds["weighted_mae_gain"]["lower"]
            increase = calibrated["worst_case_error_increase_upper"]
        checks["weighted_measured_mae_gain"] = rational(mae_gain,2048) >= rational(plan["minimum_weighted_mae_gain"])
        checks["maximum_measured_case_regression"] = rational(increase,2048) <= rational(plan["maximum_case_error_increase"])
        if routed_forecast.enabled(plan):
            maximum, met = routed_forecast.accuracy(plan, comparison["cases"], calibrated)
            comparison["candidate_maximum_absolute_error_si"] = format_q(maximum)
            comparison["maximum_allowed_absolute_error_si"] = plan["checkpoint_execution"]["maximum_absolute_error_si"]
            checks["routed_owner_maximum_absolute_error"] = met
        if interval:
            score = (bounds["weighted_score_increase"]["upper"] if calibrated is not None else
                     comparison["interval_skill"]["weighted_score_increase"])
            checks["weighted_measured_interval_score"] = (
                rational(score,2048) <=
                rational(plan["interval_scoring"]["maximum_weighted_score_increase"]))
    if "forward_proof" in full and not preparing_frame:
        scores["forward_certificates"] = forward_proof.verify_statement(p, protocol_id, e, opened)
    if "frame_proof" in full and not preparing_frame:
        scores["frame_certificate"] = frame_proof.verify_statement(full, e, panel_draw, scores)
    return e, scores, checks


def _unpack_observed(material, *, max_files=768):
    require(type(material) is dict and 0 < len(material) <= max_files, "PROMOTION_OBSERVED_ORIGINALS")
    files = {}
    for key, chunks in material.items():
        _digest(key)
        require(type(chunks) is list and 0 < len(chunks) <= 128 and
                all(type(s) is str and len(s) % 2 == 0 and re.fullmatch("[0-9a-f]{2,8192}", s) for s in chunks),
                "PROMOTION_OBSERVED_ORIGINALS")
        files[key] = bytes.fromhex("".join(chunks))
    return files


def observed_evaluation(protocol: bytes, *, originals, exposures, uncertainty_losses=None, panel_draw=None,
                        calibration_cutoff=None, unavailable=(), frame_installation=None, witness_receipt=None, _kernel_preflight=None):
    """Construct a signable observed report by scoring original bytes on the frozen protocol.

    Supply each case's evaluator-reported baseline and candidate uncertainty
    losses as an ordered pair in version 2. Later versions derive uncertainty losses
    from the original forecast intervals or the confidence in a scientific decision.
    """
    full = _protocol(protocol)
    key = identity(full)
    p = promotion_panel.project(full, key, panel_draw)
    require(p["format"] in ORIGINAL_FORMATS, "PROMOTION_OBSERVED_PLAN")
    decisions = "decision_scoring" in p
    comparison = (identification_promotion.score_originals(p, originals, full_protocol=full) if decisions else
                  observed_promotion.score_originals(p, originals))
    if decisions:
        require(set(comparison["source_dependencies"]).isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
    interval = p["format"] in INTERVAL_FORMATS
    if interval or decisions:
        require(uncertainty_losses is None, "PROMOTION_INTERVAL_EXTERNAL_LOSSES")
    else:
        require(type(uncertainty_losses) is dict and set(uncertainty_losses) == set(p["cases"]),
                "PROMOTION_OBSERVED_UNCERTAINTY")
    rows = []
    for item in comparison["cases"]:
        case = item["case"]
        if decisions:
            pair = [item[role + "_uncertainty_loss"] for role in ("baseline", "candidate")]
        elif interval:
            pair = [item[role + "_interval"]["normalized_score"] for role in ("baseline", "candidate")]
        else:
            pair = uncertainty_losses[case]
        require(type(pair) in (list, tuple) and len(pair) == 2, "PROMOTION_OBSERVED_UNCERTAINTY")
        rows.append({"case":case, "baseline_utility":item["baseline_utility"], "candidate_utility":item["candidate_utility"],
                     "baseline_uncertainty_loss":pair[0], "candidate_uncertainty_loss":pair[1],
                     **(identification_promotion.measurement_finding(item) if decisions else {})})
    budget = {"inference":p["inference_budget"], "tools":p["tool_budget"]}
    report = {"format":REPORT_FORMATS[p["format"]], "protocol":key, "suite_digest":p["suite_digest"],
              "baseline":p["baseline"], "candidate":p["candidate"], "metric_harness_digest":p["harness_digest"],
              "baseline_budget":budget, "candidate_budget":budget, "rows":rows, "confirmation_exposures":exposures,
              "observed_originals":{k:[raw[i:i+4096].hex() for i in range(0,len(raw),4096)] for k,raw in originals.items()}}
    if draw_witness.config(full):
        require(type(witness_receipt) is dict and witness_receipt.get("protocol") == key, "DRAW_WITNESS_REQUIRED")
        report["draw_witness"] = witness_receipt
    if panel_draw is not None:
        report["panel_draw"] = panel_draw
    _, scores, _ = _scores(canonical(report), full, key, panel_draw=panel_draw,
                          calibration_cutoff=calibration_cutoff, preparing_frame=True)
    if _kernel_preflight is not None and ("forward_proof" in full or "frame_proof" in full):
        _kernel_preflight(p, report)
    if "forward_proof" in full:
        case_proofs = forward_proof.certify(p, key, report, originals, frame_installation)
        require(forward_proof.authorities(case_proofs).isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
        report["forward_certificates"] = case_proofs
    if "frame_proof" in full:
        proof = frame_proof.certify(full, report, panel_draw, scores, frame_installation)
        report["frame_certificate"] = proof["certificate"]
        require(frame_proof.authorities(proof["certificate"]).isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
    return report


class CheckpointPromotionGate:
    """Host-owned local decision log. Each mutation uses the lineage store's write transaction."""

    def __init__(self, store, *, confirmation_lineage=None, scientific_protocols=None, shared_risk=None, interval_admission=None,
                 metrology_authorities=None, pilot_campaign_selection=None):
        self.interval_admission = interval_admission
        self.pilot_campaign_selection = pilot_campaign_selection
        self.metrology_authorities = metrology_authority.designate(metrology_authorities)
        require(isinstance(store, SQLiteTrainingStore), "PROMOTION_TRAINING_STORE")
        self.store = store
        self.shared_risk = shared_risk
        if shared_risk is not None:
            from .shared_promotion_risk import SharedPromotionRisk
            require(type(shared_risk) is SharedPromotionRisk and not Path(shared_risk.path).samefile(store.path),
                    "SHARED_RISK_SEPARATE_DATABASE")
        self.lineage = confirmation_lineage
        self.scientific_protocols = scientific_protocols
        if scientific_protocols is not None:
            from .scientific_training_protocol import ScientificTrainingProtocols
            require(type(scientific_protocols) is ScientificTrainingProtocols and
                    Path(scientific_protocols.lineage.path).samefile(store.path), "PROMOTION_SCIENTIFIC_DATABASE")
        if confirmation_lineage is not None:
            require(type(confirmation_lineage) is TrainingLineage and Path(confirmation_lineage.path).samefile(store.path),
                    "PROMOTION_CONFIRMATION_DATABASE")
        with self._transaction() as con:
            for ddl in (
                *promotion_family.SCHEMA,
                promotion_panel.SCHEMA, draw_witness.SCHEMA,
                "CREATE TABLE IF NOT EXISTS promotion_calibration_materials (id TEXT PRIMARY KEY, original BLOB NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_heads (campaign TEXT PRIMARY KEY, head TEXT NOT NULL, revision INTEGER NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_freezes (id TEXT PRIMARY KEY, campaign TEXT NOT NULL, base_revision INTEGER NOT NULL, "
                "protocol BLOB NOT NULL, adoption BLOB NOT NULL, receipt BLOB NOT NULL, candidate TEXT NOT NULL, UNIQUE(campaign,candidate))",
                "CREATE TABLE IF NOT EXISTS promotion_risk_campaigns (campaign TEXT PRIMARY KEY, "
                "enrollment TEXT NOT NULL REFERENCES promotion_freezes(id), comparisons INTEGER NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_risk_comparisons (campaign TEXT NOT NULL REFERENCES promotion_risk_campaigns(campaign), "
                "ordinal INTEGER NOT NULL, protocol TEXT NOT NULL UNIQUE REFERENCES promotion_freezes(id), PRIMARY KEY(campaign,ordinal))",
                "CREATE TABLE IF NOT EXISTS promotion_results (id TEXT PRIMARY KEY REFERENCES promotion_freezes(id), attempt TEXT NOT NULL, "
                "report BLOB NOT NULL, evaluator BLOB NOT NULL, review BLOB NOT NULL, receipt BLOB NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_history (campaign TEXT NOT NULL, revision INTEGER NOT NULL, head TEXT NOT NULL, "
                "producer TEXT NOT NULL, PRIMARY KEY(campaign,revision))",
                "CREATE TABLE IF NOT EXISTS promotion_rollbacks (id TEXT PRIMARY KEY, request BLOB NOT NULL, review BLOB NOT NULL, receipt BLOB NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_confirmation_reservations (holdout TEXT PRIMARY KEY, protocol TEXT NOT NULL "
                "REFERENCES promotion_freezes(id))",
                "CREATE TABLE IF NOT EXISTS promotion_pilot_campaign_scopes (campaign TEXT PRIMARY KEY, case_id TEXT NOT NULL)",
                "CREATE TABLE IF NOT EXISTS promotion_owner_accuracy_migration (singleton INTEGER PRIMARY KEY CHECK(singleton=1), "
                "last_historical_result_rowid INTEGER NOT NULL)",
            ):
                con.execute(ddl)
            # A completed pre-upgrade decision keeps its historical selection semantics. Any new
            # terminal decision is subject to the interlock, including one on a pre-upgrade freeze.
            con.execute("INSERT OR IGNORE INTO promotion_owner_accuracy_migration "
                        "SELECT 1, COALESCE(MAX(rowid),0) FROM promotion_results")

    @contextmanager
    def _transaction(self):
        con = self.store.connection
        require(not con.in_transaction, "PROMOTION_ACTIVE_TRANSACTION")
        con.execute("BEGIN IMMEDIATE")
        try:
            yield con
            con.commit()
        except BaseException:
            con.rollback()
            raise

    @staticmethod
    def _fresh(trust, now, max_age):
        require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "PROMOTION_STALE_TRUST")

    def _shared_ticket(self, p, raw, adoption, trust, now, *, freeze=None):
        seq = p.get("paired_skill_test", {}).get("campaign_risk", {})
        if "shared_family" not in seq:
            require(freeze is None or "shared_risk_ticket" not in freeze, "SHARED_RISK_FREEZE_BINDING")
            return None, set()
        require(self.shared_risk is not None, "SHARED_RISK_COORDINATOR_REQUIRED")
        ticket, deps = self.shared_risk.ticket(raw, adoption, trust=trust, now=now, create=freeze is None)
        if freeze is not None:
            require(canonical(ticket) == canonical(freeze.get("shared_risk_ticket")) and
                    canonical(ticket["panel_draw"]) == canonical(freeze.get("panel_draw")), "SHARED_RISK_FREEZE_BINDING")
        return ticket, deps

    def _current_use(self, checkpoint, trust):
        state = self.store.current_training_use("checkpoint", checkpoint, withdrawn=trust.withdrawn)
        return state["usable"] is True, state

    def _require_pilot_ancestry(self, protocol, receipt):
        protected = set(receipt["protected_sources"])
        for checkpoint in (protocol["baseline"], protocol["candidate"]):
            ancestry = self.store.current_training_use("checkpoint", checkpoint, withdrawn=protected)
            require(not any(row["identity"] in protected for row in ancestry["withdrawals"]),
                    "PROMOTION_PILOT_CAMPAIGN_PROTECTED_LINEAGE")

    def _pilot_campaign_guard(self, con, protocol, trust, now, max_age, *, freeze=None):
        selection = protocol.get("pilot_campaign")
        entry = con.execute("SELECT case_id FROM promotion_pilot_campaign_scopes WHERE campaign=?",
                            (protocol["campaign"],)).fetchone()
        if selection is None:
            require(self.pilot_campaign_selection is None and entry is None and (freeze is None or "pilot_campaign" not in freeze),
                    "PROMOTION_PILOT_CAMPAIGN_SCOPE_REQUIRED")
            return None
        raise VerificationError("PROMOTION_APPLICATION_REQUIRED",
                                "Reopen this campaign with its original selected release adapter")

    def _confirmation(self, con, p, trust, *, report=None, now=None):
        """Read custody and checkpoint ancestry in the caller's single locked database view."""
        c = p.get("confirmation")
        if c is None:
            return {"mode": "local-fixed-suite", "protected_confirmation_checked": False}, True
        require(self.lineage is not None, "PROMOTION_CONFIRMATION_LEDGER_REQUIRED")
        from . import decision_study
        custody = []
        for i, row in enumerate(c["cases"]):
            decision_study.check_holdout_reservation(con, p, row["holdout"])
            args = dict(checkpoint=decision_transfer.custody_checkpoint(p), generation=c["generation"], suite_digest=p["suite_digest"],
                        source=row["source"], evaluator=p["evaluator"], agent=p["producer"])
            if report is None:
                proof = self.lineage.holdout_for_promotion(con, row["holdout"], trust, **args)
            else:
                proof = self.lineage.confirmation_for_promotion(con, report["confirmation_exposures"][i], trust,
                                                               report_digest=identity(report), **args)
                require(proof["holdout"] == row["holdout"], "PROMOTION_CONFIRMATION_HOLDOUT")
            custody.append(proof)
        require(len({proof["family"] for proof in custody}) == len(custody), "PROMOTION_REUSED_CONFIRMATION_FAMILY")
        require(all(type(proof.get("family_sources")) is list and proof["source"] in proof["family_sources"]
                    for proof in custody), "PROMOTION_CONFIRMATION_FAMILY_INVENTORY")
        if "observed_scoring" in p:
            require(all(row["family"] == proof["family"] for row,proof in zip(
                p["observed_scoring"]["cases"],custody,strict=True)), "PROMOTION_OBSERVED_FAMILY")
        sources = {source for proof in custody for source in [proof["family"], *proof["family_sources"]]}
        if "decision_scoring" in p:
            sources.update(identification_promotion.check_custody(con, p, custody))
        if "checkpoint_execution" in p.get("observed_scoring", {}):
            predictor_sources = {row["predictor_source"] for row in p["observed_scoring"]["cases"]}
            if routed_forecast.enabled(p["observed_scoring"]):
                # Each selected input original is separately identified and protected
                # together with its measured outcome by the case's original custodian.
                rows = p["observed_scoring"]["cases"]
                require(len(predictor_sources) == len(rows) and all(row["predictor_source"] in proof["family_sources"]
                        and row["predictor_source"] != proof["source"] for row, proof in zip(rows, custody, strict=True)),
                        "ROUTED_FORECAST_PREDICTOR_CUSTODY")
            else:
                require(predictor_sources.isdisjoint(sources), "PROMOTION_FORECAST_HELDOUT_OVERLAP")
            sources.update(predictor_sources)
        if "measurement_calibration" in p.get("observed_scoring",{}):
            from .calibrated_promotion import pins
            require(pins(p["observed_scoring"]).isdisjoint(sources), "PROMOTION_CALIBRATION_REUSE")
        contamination = {}
        for label in ("baseline", "candidate"):
            current = self.store.current_training_use("checkpoint", p[label], withdrawn=sources)
            contamination[label] = [w for w in current["withdrawals"] if w["identity"] in sources]
        eligible = not any(contamination.values())
        if report is None:
            require(eligible, "PROMOTION_TRAINING_HOLDOUT_OVERLAP")
        witnessed = {}
        if report is not None and draw_witness.config(p):
            # p here can contain only the opened cases. The original record covers the entire frozen roster.
            audit = self.audit(report["protocol"])
            receipt = draw_witness.current(con, _protocol(audit["protocol_bytes"]), audit["freeze"], trust, now)
            require(canonical(receipt) == canonical(report.get("draw_witness")), "DRAW_WITNESS_BINDING")
            witnessed["draw_witness"] = receipt
        return {**witnessed, "mode": "protected-confirmation", "protected_confirmation_checked": report is not None and eligible,
                "generation": c["generation"], "case_custody": custody,
                "training_source_overlap": contamination}, eligible

    def audit_risk_family(self, family_digest, *, trust, now, max_age):
        """Revalidate and return the exact co-signed roster and original first protocols."""
        return promotion_family.audit(self, family_digest, trust=trust, now=now, max_age=max_age)

    def reserve_risk_family(self, raw, attestation, attachments, *, enrollments, trust, now, max_age):
        """Freeze a signed cross-campaign family and its co-signed weighted campaign roster."""
        return promotion_family.reserve(self, raw, attestation, attachments, enrollments=enrollments,
                                        trust=trust, now=now, max_age=max_age)

    def adopt(self, raw, attestation, attachments, *, trust, now, max_age):
        """Freeze one prospective comparison before its signed result. First adoption enrolls the baseline."""
        self._fresh(trust, now, max_age)
        p = _protocol(raw)
        key = identity(p)
        _roles(p, trust)
        approved = _signed(key, p["adopter"], "protocol-commitment", "ADOPT", attestation, attachments, trust, now, max_age)
        metrology = metrology_authority.verify(p,self.metrology_authorities,trust,now=now,adoption_time=attestation["issued_at"])
        if p["format"] in ORIGINAL_FORMATS:
            unavailable = trust.withdrawn
            if "decision_scoring" in p or "measurement_calibration" in p["observed_scoring"]:
                unavailable = unavailable | trust.advisories
            require(not original_dependencies(p).intersection(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
        require(not {raw_digest(raw), p["suite_digest"], p["harness_digest"]}.intersection(trust.withdrawn),
                "PROMOTION_PROTOCOL_WITHDRAWN")
        with self._transaction() as con:
            fit_update = decision_fit.promotion_binding(self, p, trust, now, max_age, cutoff=attestation["issued_at"])
            prior = con.execute("SELECT protocol,adoption,receipt FROM promotion_freezes WHERE id=?", (key,)).fetchone()
            if prior:
                require(prior[0] == raw and prior[1] == canonical(approved), "PROMOTION_RETRY_CONFLICT")
                prior_receipt = decode(prior[2])
                self._pilot_campaign_guard(con, p, trust, now, max_age, freeze=prior_receipt)
                require(prior_receipt.get("decision_training_update") == fit_update, "DECISION_FIT_PROMOTION_BINDING")
                require(prior_receipt.get("metrology") == metrology, "METROLOGY_FREEZE_BINDING")
                calibrated_promotion.panel_standards(con,p,freeze=prior_receipt)
                if routed_forecast.enabled(p.get("observed_scoring", {})):
                    update, _ = routed_forecast.check_update(self, p, trust, now, max_age, cutoff=prior_receipt["adopted_at"])
                    require(update == prior_receipt.get("routed_training_update"), "ROUTED_FORECAST_ANCESTRY")
                self._shared_ticket(p, raw, approved, trust, now, freeze=prior_receipt)
                if promotion_panel.frozen(con, p, key, prior_receipt) is not None:
                    require(promotion_panel.authorities(prior_receipt).isdisjoint(trust.withdrawn), "PROMOTION_PROTOCOL_WITHDRAWN")
                allocation = promotion_risk.enrollment(con, p, stored=True)
                require(prior_receipt.get("campaign_risk") == allocation, "PROMOTION_CAMPAIGN_RISK_HISTORY")
                if allocation and "registered_family" in allocation:
                    _family_authority(con, p, allocation, approved, trust, now, self.lineage)
                    _campaign_authority(con, allocation, approved, protocol_id=key, trust=trust, now=now)
                return prior_receipt
            pilot_scope = self._pilot_campaign_guard(con, p, trust, now, max_age)
            head = con.execute("SELECT head,revision FROM promotion_heads WHERE campaign=?", (p["campaign"],)).fetchone()
            require(head is None or head[0] == p["baseline"], "PROMOTION_STALE_BASELINE")
            base_ok, _, _ = self._selection_use(con, p["campaign"], p["baseline"], trust, now)
            candidate_ok, candidate = self._current_use(p["candidate"], trust)
            require(base_ok and candidate_ok, "PROMOTION_INELIGIBLE_CHECKPOINT")
            require(p["baseline"] in candidate["parents"], "PROMOTION_CHECKPOINT_LINEAGE")
            require(con.execute("SELECT 1 FROM promotion_freezes WHERE campaign=? AND candidate=?",
                                (p["campaign"], p["candidate"])).fetchone() is None, "PROMOTION_CANDIDATE_ALREADY_ADOPTED")
            allocation = promotion_risk.enrollment(con, p, original=raw)
            risk_authority = _campaign_authority(con, allocation, approved, protocol_id=key, trust=trust, now=now)
            risk_authority.update(_family_authority(con, p, allocation, approved, trust, now, self.lineage))
            require(not risk_authority.intersection(trust.withdrawn), "PROMOTION_PROTOCOL_WITHDRAWN")
            binding, _, study_dependencies = owner_criterion.promotion_study(
                con, p, self.scientific_protocols, candidate_manifest=candidate["manifest"],
                trust=trust, now=now, max_age=max_age, cutoff=now, store=self.store)
            require(not study_dependencies.intersection(trust.withdrawn), "PROMOTION_PROTOCOL_WITHDRAWN")
            scope, _ = self._confirmation(con, p, trust)
            routed_update, _ = routed_forecast.check_update(self, p, trust, now, max_age, cutoff=now, custody=scope)
            # A governing owner requirement for the complete measured suite must be evaluated on every case.
            for row in p.get("confirmation", {}).get("cases", []):
                require(con.execute("SELECT 1 FROM promotion_confirmation_reservations WHERE holdout=?",
                                    (row["holdout"],)).fetchone() is None, "PROMOTION_CONFIRMATION_ALREADY_RESERVED")
            promotion_family.advance(con, p["campaign"], now)
            _, calibration_roster = calibrated_promotion.panel_standards(con,p,incoming=attachments,cutoff=attestation["issued_at"])
            shared, _ = self._shared_ticket(p, raw, approved, trust, now)
            draw = None
            if promotion_panel.enabled(p):
                draw = shared["panel_draw"] if shared is not None else promotion_panel.issue(p, key)
                require(not (binding or routed_update) or draw["sample_blocks"] == draw["population_blocks"],
                        "PROMOTION_OWNER_REQUIRES_COMPLETE_SUITE")
            if head is None:
                con.execute("INSERT INTO promotion_heads VALUES (?,?,1)", (p["campaign"], p["baseline"]))
                # Initial enrollment is a host-selected baseline, not a promotion.
                con.execute("INSERT INTO promotion_history VALUES (?,1,?,'')", (p["campaign"], p["baseline"]))
            revision = head[1] if head else 1
            receipt = {"format": "scicert-promotion-freeze/1", "protocol": key, "campaign": p["campaign"],
                       "baseline": p["baseline"], "candidate": p["candidate"], "revision": revision,
                       "adopted_at": now, "adopter": p["adopter"], "trust_snapshot": trust.identity(),
                       **({"calibration_roster":calibration_roster} if calibration_roster else {}),
                       **({"campaign_risk": allocation} if allocation else {}),
                       "evidence_scope": scope, **({"owner_accuracy_requirement": binding} if binding else {}), **_AUTHORITY}
            if fit_update is not None:
                receipt["decision_training_update"] = fit_update
            if routed_update is not None:
                receipt["routed_training_update"] = routed_update
            if metrology is not None:
                receipt["metrology"] = metrology
            if shared is not None:
                receipt["shared_risk_ticket"] = shared
            if pilot_scope is not None:
                receipt["pilot_campaign"] = pilot_scope
                con.execute("INSERT OR IGNORE INTO promotion_pilot_campaign_scopes VALUES (?,?)",
                            (p["campaign"], pilot_scope["case"]))
            if draw is not None:
                receipt["panel_draw"] = draw
                if draw_witness.config(p):
                    receipt["draw_witness_request"] = draw_witness.statement(p, receipt)
            con.execute("INSERT INTO promotion_freezes(id,campaign,base_revision,protocol,adoption,receipt,candidate) VALUES(?,?,?,?,?,?,?)",
                        (key, p["campaign"], revision, raw, canonical(approved), canonical(receipt), p["candidate"]))
            if draw is not None:
                promotion_panel.record(con, draw)
            if allocation:
                promotion_risk.record(con, key, allocation)
            con.executemany("INSERT INTO promotion_confirmation_reservations VALUES (?,?)",
                            ((r["holdout"], key) for r in p.get("confirmation", {}).get("cases", [])))
            return receipt

    def witness_draw(self, protocol, envelope, attachments, *, trust, now, max_age):
        """Register the independent acquisition record before any protected case can open."""
        self._fresh(trust, now, max_age)
        with self._transaction() as con:
            audit = self.audit(protocol)
            p = _protocol(audit["protocol_bytes"])
            _roles(p, trust)
            att, data = _restore(audit["signed_adoption"])
            _signed(protocol, p["adopter"], "protocol-commitment", "ADOPT", att, data, trust, now, None)
            return draw_witness.record(con, p, audit["freeze"], envelope, attachments, trust, now, max_age)

    def score(self, protocol, *, originals, exposures, uncertainty_losses=None, trust, now, max_age, frame_installation=None):
        """Produce the signable report for the frozen comparison after managed exposure."""
        self._fresh(trust, now, max_age)
        require(self.lineage is not None, "PROMOTION_CONFIRMATION_LEDGER_REQUIRED")
        with self._transaction() as con:
            audit = self.audit(protocol)
            p = _protocol(audit["protocol_bytes"])
            require(p["format"] in ORIGINAL_FORMATS and identity(p) == protocol, "PROMOTION_OBSERVED_PLAN")
            self._pilot_campaign_guard(con, p, trust, now, max_age, freeze=audit["freeze"])
            witness_receipt = draw_witness.current(con, p, audit["freeze"], trust, now)
            _roles(p, trust)
            envelope, attachments = _restore(audit["signed_adoption"])
            allocation = promotion_risk.enrollment(con, p, stored=True)
            require(audit["freeze"].get("campaign_risk") == allocation, "PROMOTION_CAMPAIGN_RISK_HISTORY")
            if allocation and "registered_family" in allocation:
                _family_authority(con, p, allocation, audit["signed_adoption"], trust, now, self.lineage)
                _campaign_authority(con, allocation, audit["signed_adoption"], protocol_id=protocol, trust=trust, now=now)
            _signed(protocol,p["adopter"],"protocol-commitment","ADOPT",envelope,attachments,trust,now,None)
            fit_update = decision_fit.promotion_binding(self, p, trust, now, max_age, cutoff=envelope["issued_at"])
            require(fit_update == audit["freeze"].get("decision_training_update"), "DECISION_FIT_PROMOTION_BINDING")
            self._metrology(p,audit["freeze"],envelope,trust,now)
            standards, _ = calibrated_promotion.panel_standards(con,p,freeze=audit["freeze"])
            if standards:
                require(type(originals) is dict, "PROMOTION_OBSERVED_ORIGINALS")
                originals = standards | originals
            dependencies = original_dependencies(p) | {raw_digest(audit["protocol_bytes"]),p["suite_digest"],p["harness_digest"]}
            require(dependencies.isdisjoint(trust.withdrawn), "PROMOTION_PROTOCOL_WITHDRAWN")
            if "decision_scoring" in p or "measurement_calibration" in p["observed_scoring"]:
                require(dependencies.isdisjoint(trust.advisories), "PROMOTION_PROTOCOL_WITHDRAWN")
            self._shared_ticket(p, audit["protocol_bytes"], audit["signed_adoption"], trust, now, freeze=audit["freeze"])
            draw = audit["freeze"].get("panel_draw")
            if draw is not None:
                require(promotion_panel.authorities(audit["freeze"]).isdisjoint(trust.withdrawn), "PROMOTION_PROTOCOL_WITHDRAWN")
            p = promotion_panel.project(p, protocol, draw)
            require(type(exposures) is list and len(exposures) == len(p["cases"]), "PROMOTION_CONFIRMATION_EXPOSURES")
            comparison = p["confirmation"]
            for exposure, case in zip(exposures, comparison["cases"], strict=True):
                _digest(exposure)
                access = self.lineage.access_for_promotion(con, exposure, trust, checkpoint=decision_transfer.custody_checkpoint(p),
                    generation=comparison["generation"], suite_digest=p["suite_digest"], source=case["source"],
                    evaluator=p["evaluator"], agent=p["producer"])
                require(access["confirmation"]["holdout"] == case["holdout"], "PROMOTION_CONFIRMATION_HOLDOUT")
            if routed_forecast.enabled(p.get("observed_scoring", {})):
                require(type(originals) is dict and all(type(originals.get(p[k])) is bytes for k in ("baseline", "candidate")),
                        "PROMOTION_OBSERVED_ORIGINALS")
                routed_update, _ = routed_forecast.check_update(self, _protocol(audit["protocol_bytes"]), trust, now, max_age,
                                         cutoff=audit["freeze"]["adopted_at"], checkpoints=originals)
                require(routed_update == audit["freeze"].get("routed_training_update"), "ROUTED_FORECAST_ANCESTRY")
        def kernel_preflight(projected, validated):
            with self._transaction() as con:
                identification_promotion.check_proof_material(con, projected, validated, frame_installation)

        report = observed_evaluation(audit["protocol_bytes"], originals=originals, exposures=exposures,
                                   uncertainty_losses=uncertainty_losses, panel_draw=draw, calibration_cutoff=envelope["issued_at"],
                                   unavailable=trust.withdrawn | trust.advisories, frame_installation=frame_installation,
                                   witness_receipt=witness_receipt, _kernel_preflight=kernel_preflight)
        if any("simulation_originals" in row for row in p.get("decision_scoring", {}).get("cases", [])):
            with self._transaction() as con:
                identification_promotion.check_report_material(con, p, report, remember=True)
        return report

    def certify_frame(self, protocol_id, *, installation, trust, now, max_age, rule=None):
        """Independently check the finite-frame result of an already reviewed study."""
        self._fresh(trust, now, max_age)
        audit = self.audit(protocol_id)
        require(audit["decision"] is not None, "DECISION_FRAME_FINAL_REPORT_REQUIRED")
        evaluator, first = _restore(audit["signed_report"])
        reviewer, second = _restore(audit["signed_review"])
        return frame_proof.check_signed(self, audit, audit["report_bytes"], evaluator, reviewer, first | second,
                                        action=audit["decision"]["review_action"], trust=trust, now=now,
                                        signature_age=None, installation=installation, rule=rule)

    def decide(self, raw_report, evaluator_attestation, reviewer_attestation, attachments, *, action, trust, now, max_age,
               frame_installation=None):
        """Record one terminal decision per frozen candidate. Signed adverse outcomes remain auditable."""
        self._fresh(trust, now, max_age)
        require(action in ("APPROVE", "REJECT"), "PROMOTION_REVIEW_ACTION")
        require(type(raw_report) is bytes and len(raw_report) <= 8_000_000, "PROMOTION_REPORT_BYTES")
        incoming = decode(raw_report)
        require(type(incoming) is dict, "PROMOTION_REPORT_FIELDS")
        key = incoming.get("protocol")
        _digest(key)
        verified = case_proofs = None
        if frame_installation is not None:
            audit = self.audit(key)
            policy = decode(audit["protocol_bytes"])
            if "forward_proof" in policy and audit["decision"] is None:
                case_proofs = forward_proof.check_signed(self, audit, raw_report, evaluator_attestation, reviewer_attestation,
                    attachments, action=action, trust=trust, now=now, age=max_age, installation=frame_installation)
            if "frame_proof" in policy and audit["decision"] is None:
                proof = frame_proof.check_signed(self, audit, raw_report, evaluator_attestation, reviewer_attestation,
                                                 attachments, action=action, trust=trust, now=now,
                                                 signature_age=max_age, installation=frame_installation)
                verified = proof["certificate"]
        with self._transaction() as con:
            frozen = con.execute("SELECT protocol,adoption,receipt,base_revision FROM promotion_freezes WHERE id=?", (key,)).fetchone()
            require(frozen is not None, "PROMOTION_NOT_ADOPTED")
            p, a, freeze, revision = _protocol(frozen[0]), decode(frozen[1]), decode(frozen[2]), frozen[3]
            require(identity(p) == key and freeze["protocol"] == key, "PROMOTION_FREEZE_BINDING")
            pilot_scope = self._pilot_campaign_guard(con, p, trust, now, max_age, freeze=freeze)
            allocation = promotion_risk.enrollment(con, p, stored=True)
            require(freeze.get("campaign_risk") == allocation, "PROMOTION_CAMPAIGN_RISK_HISTORY")
            _roles(p, trust)
            att, data = _restore(a)
            _signed(key, p["adopter"], "protocol-commitment", "ADOPT", att, data, trust, now, None)
            metrology = self._metrology(p,freeze,att,trust,now)
            calibrated_promotion.panel_standards(con,p,freeze=freeze)
            family_authority = _family_authority(con, p, allocation, a, trust, now, self.lineage)
            if family_authority:
                family_authority.update(_campaign_authority(con, allocation, a, protocol_id=key, trust=trust, now=now))
            shared, shared_dependencies = self._shared_ticket(p, frozen[0], a, trust, now, freeze=freeze)
            draw = promotion_panel.frozen(con, p, key, freeze)
            report, scores, checks = _scores(raw_report, p, key, panel_draw=draw,calibration_cutoff=att["issued_at"])
            identification_promotion.check_report_material(con, promotion_panel.project(p, key, draw), report, remember=True)
            subject = identity(report)
            evaluated = _signed(subject, p["evaluator"], "origin", "REPORT", evaluator_attestation, attachments, trust, now, max_age)
            reviewed = _signed(subject, p["reviewer"], "review", action, reviewer_attestation, attachments, trust, now, max_age)
            require(freeze["adopted_at"] < evaluator_attestation["issued_at"] <= reviewer_attestation["issued_at"],
                    "PROMOTION_FREEZE_ORDER")
            attempt = identity({"report": raw_digest(raw_report), "evaluator": evaluated, "review": reviewed})
            prior = con.execute("SELECT attempt,receipt FROM promotion_results WHERE id=?", (key,)).fetchone()
            if prior:
                require(prior[0] == attempt, "PROMOTION_FINAL_DECISION")
                return decode(prior[1])
            if "forward_proof" in p:
                require(case_proofs is not None, "FORWARD_CASE_KERNEL_REQUIRED")
                require(case_proofs == scores["forward_certificates"], "FORWARD_CASE_PROOF_BINDING")
            if "frame_proof" in p:
                require(verified is not None, "DECISION_FRAME_KERNEL_REQUIRED")
                require(verified == scores["frame_certificate"], "DECISION_FRAME_PROOF_BINDING")
            head = con.execute("SELECT head,revision FROM promotion_heads WHERE campaign=?", (p["campaign"],)).fetchone()
            base_ok, base_withdrawals, base_revocations = self._selection_use(con, p["campaign"], p["baseline"], trust, now)
            candidate_ok, candidate = self._current_use(p["candidate"], trust)
            require(p["baseline"] in candidate["parents"], "PROMOTION_CHECKPOINT_LINEAGE")
            scope, eligible = self._confirmation(con, promotion_panel.project(p, key, draw), trust, report=report, now=now)
            reasons = [k for k, passed in checks.items() if not passed]
            if not eligible:
                reasons.append("protected case in checkpoint training lineage")
            if head != (p["baseline"], revision):
                reasons.append("stale baseline revision")
            if not base_ok or not candidate_ok:
                reasons.append("checkpoint ineligible")
            if action != "APPROVE":
                reasons.append("independent reviewer rejected")
            authority = {key, subject, raw_digest(frozen[0]), raw_digest(raw_report),
                         p["suite_digest"], p["harness_digest"], p["producer"]}
            authority.update(family_authority, shared_dependencies)
            if "draw_witness" in scope:
                authority.update(scope["draw_witness"]["authority_dependencies"])
            if verified is not None or case_proofs is not None:
                from .decision_study import role_authorities
                authority.update(role_authorities(p, trust))
            if verified is not None:
                authority.update(frame_proof.authorities(verified))
            if case_proofs is not None:
                authority.update(forward_proof.authorities(case_proofs))
            if metrology is not None:
                authority.update(metrology["authority_dependencies"])
            if draw is not None:
                authority.update(promotion_panel.authorities(freeze))
            if allocation and not family_authority:
                authority.update(_campaign_authority(con, allocation, a, protocol_id=key, trust=trust, now=now))
            for witness in (a, evaluated, reviewed):
                authority.update(_authority_dependencies(witness))
            for custody in scope.get("case_custody", []):
                authority.update(custody["authority_dependencies"])
            fit_update = decision_fit.promotion_binding(self, p, trust, now, max_age, cutoff=a["envelope"]["issued_at"])
            require(fit_update == freeze.get("decision_training_update"), "DECISION_FIT_PROMOTION_BINDING")
            if fit_update:
                authority.update((fit_update["trainer_receipt"], fit_update["trainer_attempt"], *fit_update["datasets"]))
                if "prospective_study" in fit_update:
                    authority.add(fit_update["prospective_study"])
            authority.update(original_dependencies(p))
            if "decision_scoring" in p:
                authority.update(scores["identification_comparison"]["source_dependencies"])
            binding, governing, study_dependencies = owner_criterion.promotion_study(
                con, p, self.scientific_protocols, candidate_manifest=candidate["manifest"],
                trust=trust, now=now, max_age=max_age, cutoff=freeze["adopted_at"], store=self.store, report=report)
            require("owner_accuracy_requirement" not in freeze or binding == freeze["owner_accuracy_requirement"],
                    "PROMOTION_SCIENTIFIC_RESERVATION_CHANGED")
            authority.update(study_dependencies)
            if pilot_scope is not None:
                authority.update(pilot_scope["authority_dependencies"])
            routed_update = None
            if routed_forecast.enabled(p.get("observed_scoring", {})):
                checkpoint_bytes = _unpack_observed({p[k]: report["observed_originals"][p[k]] for k in ("baseline", "candidate")})
                routed_update, update_authorities = routed_forecast.check_update(self, p, trust, now, max_age,
                    cutoff=freeze["adopted_at"], checkpoints=checkpoint_bytes, custody=scope)
                require(routed_update == freeze.get("routed_training_update"), "ROUTED_FORECAST_ANCESTRY")
                authority.update(update_authorities)
            withdrawn_authorities = sorted(authority.intersection(trust.withdrawn))
            if pilot_scope is not None or "decision_scoring" in p or "measurement_calibration" in p.get("observed_scoring",{}):
                withdrawn_authorities = sorted(authority.intersection(trust.withdrawn | trust.advisories))
            if withdrawn_authorities:
                reasons.append("promotion evidence withdrawn")
            accuracy = None
            if binding:
                accuracy = owner_criterion.evaluate_owner_accuracy(governing, p, scores,
                    roster_matched=owner_criterion.roster_matches(governing, p, scope),
                    evidence_current=base_ok and candidate_ok and not withdrawn_authorities)
                if accuracy["status"] != "MET":
                    reasons.append("owner maximum absolute error " + accuracy["status"].lower())
            passed = not reasons
            new_head = p["candidate"] if passed else head[0]
            new_revision = revision+1 if passed else head[1]
            if passed:
                con.execute("UPDATE promotion_heads SET head=?, revision=? WHERE campaign=?", (new_head, new_revision, p["campaign"]))
                con.execute("INSERT INTO promotion_history VALUES (?,?,?,?)", (p["campaign"], new_revision, new_head, p["producer"]))
            receipt = {"format": "scicert-promotion-decision/1", "status": "PROMOTED" if passed else "REJECTED",
                       "protocol": key, "report": subject, "attempt": attempt, "campaign": p["campaign"],
                       "baseline": p["baseline"], "candidate": p["candidate"], "head": new_head, "revision": new_revision,
                       "scores": scores, "checks": checks, "reasons": reasons, "review_action": action,
                       **({"campaign_risk": allocation} if allocation else {}),
                       "evidence_scope": scope, "authority_dependencies": sorted(authority),
                       **({"metrology":metrology} if metrology is not None else {}),
                       **({"owner_accuracy_requirement": binding, "owner_absolute_accuracy": accuracy} if binding else {}),
                       "withdrawn_promotion_authorities": withdrawn_authorities,
                       "baseline_withdrawals": base_withdrawals, "baseline_withdrawn_promotion_authorities": base_revocations,
                       "candidate_withdrawals": candidate["withdrawals"],
                       "decided_at": now, "trust_snapshot": trust.identity(), **_AUTHORITY}
            if fit_update is not None:
                receipt["decision_training_update"] = fit_update
            if routed_update is not None:
                receipt["routed_training_update"] = routed_update
            if shared is not None:
                receipt["shared_risk_ticket"] = shared
            if pilot_scope is not None:
                receipt["pilot_campaign"] = pilot_scope
            promotion_family.advance(con, p["campaign"], now)
            con.execute("INSERT INTO promotion_results VALUES (?,?,?,?,?,?)",
                        (key, attempt, raw_report, canonical(evaluated), canonical(reviewed), canonical(receipt)))
            return receipt

    def _metrology(self, p, freeze, envelope, trust, now):
        checked = metrology_authority.verify(p,self.metrology_authorities,trust,now=now,adoption_time=envelope["issued_at"])
        require(checked == freeze.get("metrology"), "METROLOGY_FREEZE_BINDING")
        return checked

    def _selection_use(self, con, campaign, checkpoint, trust, now, *, at_revision=None, rollback_evidence=None):
        usable, state = self._current_use(checkpoint, trust)
        # Resolve the actual selected revision. A later rollback can select the
        # same checkpoint again under a different signed authorization.
        if at_revision is None:
            revision = con.execute("SELECT MAX(revision) FROM promotion_history WHERE campaign=? AND head=?",
                                   (campaign, checkpoint)).fetchone()[0]
        else:
            revision = at_revision
            require(con.execute("SELECT head FROM promotion_history WHERE campaign=? AND revision=?",
                                (campaign, revision)).fetchone() == (checkpoint,), "PROMOTION_HISTORY")
        revoked = set()
        while revision is not None and revision > 1:
            prior = con.execute(
                "SELECT p.protocol,r.report,r.receipt,p.id,p.receipt,p.adoption,r.evaluator,r.review FROM promotion_freezes p JOIN promotion_results r ON r.id=p.id "
                "WHERE p.campaign=? AND p.candidate=? AND p.base_revision=?",
                (campaign, checkpoint, revision - 1)).fetchone()
            if prior is not None and (decision := decode(prior[2]))["status"] == "PROMOTED":
                require(decision["revision"] == revision and decision["head"] == checkpoint, "PROMOTION_HISTORY")
                revoked.update(trust.withdrawn.intersection(decision["authority_dependencies"]))
                p = _protocol(prior[0])
                require(identity(p) == prior[3] == decision["protocol"], "PROMOTION_FREEZE_BINDING")
                if "pilot_campaign" in decision or "pilot_campaign" in p:
                    try:
                        scope = decode(prior[4]).get("pilot_campaign")
                        require("pilot_campaign" in p and type(scope) is dict and scope == decision.get("pilot_campaign")
                                and scope.get("review_trust_snapshot") == trust.identity()
                                and all(scope.get(key) == value for key, value in p["pilot_campaign"].items())
                                and type(scope.get("protected_sources")) is list
                                and type(scope.get("authority_dependencies")) is list
                                and set(scope["authority_dependencies"]) <= set(decision["authority_dependencies"]),
                                "PROMOTION_PILOT_CAMPAIGN_FREEZE")
                        self._require_pilot_ancestry(p, scope)
                    except VerificationError:
                        revoked.add(prior[3])
                    revoked.update(trust.advisories.intersection(decision["authority_dependencies"]))
                if "measurement_calibration" in p.get("observed_scoring",{}):
                    revoked.update(trust.advisories.intersection(decision["authority_dependencies"]))
                    try:
                        calibrated_promotion.panel_standards(con,p,freeze=decode(prior[4]))
                        checked = self._metrology(p,decode(prior[4]),decode(prior[5])["envelope"],trust,now)
                        require(checked == decision.get("metrology") and
                                (checked is None or set(checked["authority_dependencies"]) <= set(decision["authority_dependencies"])),
                                "METROLOGY_FREEZE_BINDING")
                    except VerificationError:
                        revoked.add(identity(p["observed_scoring"]["measurement_calibration"]))
                if "decision_scoring" in p:
                    revoked.update(trust.advisories.intersection(decision["authority_dependencies"]))
                    report, scores, checks = _scores(prior[1], p, prior[3], panel_draw=decode(prior[4]).get("panel_draw"))
                    try:
                        projected = promotion_panel.project(p, prior[3], decode(prior[4]).get("panel_draw"))
                        identification_promotion.check_report_material(con, projected, report, remember=False)
                    except VerificationError:
                        revoked.add(prior[3])
                    required = original_dependencies(p) | set(scores["identification_comparison"]["source_dependencies"])
                    if "forward_proof" in p:
                        required.update(forward_proof.authorities(scores["forward_certificates"]))
                    if "frame_proof" in p:
                        required.update(frame_proof.authorities(scores["frame_certificate"]))
                    if draw_witness.config(p):
                        try:
                            checked = draw_witness.current(con, p, decode(prior[4]), trust, now)
                            require(canonical(checked) == canonical(report["draw_witness"]) ==
                                    canonical(decision["evidence_scope"].get("draw_witness")), "DRAW_WITNESS_BINDING")
                            required.update(checked["authority_dependencies"])
                        except VerificationError:
                            revoked.add(prior[3])
                    require(identity(report) == decision["report"] and scores == decision["scores"]
                            and checks == decision["checks"] and all(checks.values())
                            and required.issubset(decision["authority_dependencies"]), "PROMOTION_IDENTIFICATION_HISTORY")
                    try:
                        bound = decision_fit.promotion_binding(self, p, trust, now, now - trust.as_of,
                                                              cutoff=decode(prior[5])["envelope"]["issued_at"])
                        require(bound == decision.get("decision_training_update") == decode(prior[4]).get("decision_training_update"),
                                "DECISION_FIT_PROMOTION_BINDING")
                    except VerificationError:
                        revoked.add(prior[3])
                    if not revoked:
                        for stored, subject, role, purpose, action in (
                            (prior[5], prior[3], "adopter", "protocol-commitment", "ADOPT"),
                            (prior[6], decision["report"], "evaluator", "origin", "REPORT"),
                            (prior[7], decision["report"], "reviewer", "review", "APPROVE"),
                        ):
                            witness = decode(stored)
                            try:
                                envelope, data = _restore(witness)
                                _signed(subject, p[role], purpose, action, envelope, data, trust, now, None)
                            except VerificationError:
                                revoked.add(subject)
                measured = "verified_learning" in decision.get("owner_accuracy_requirement", {})
                if measured:
                    from .routed_selection import check_measured_decision
                    try:
                        check_measured_decision(con, decision)
                    except VerificationError:
                        revoked.add(decision["owner_accuracy_requirement"]["trainer_attempt"])
                if routed_forecast.enabled(p.get("observed_scoring", {})) or measured or "decision_scoring" in p:
                    actors = [p[role] for role in ("producer", "adopter", "evaluator", "reviewer")]
                    require(all(actor in trust.issuers for actor in actors), "PROMOTION_ROLE_SEPARATION")
                    keys = {raw_digest(bytes.fromhex(trust.issuers[actor]["public_key"])) for actor in actors}
                    revoked.update((trust.withdrawn | trust.advisories).intersection(
                        {raw_digest(prior[2]), *keys, *decision["authority_dependencies"]}))
                if promotion_panel.enabled(p):
                    freeze = decode(prior[4])
                    if not revoked:
                        ticket, deps = self._shared_ticket(p, prior[0], decode(prior[5]), trust, now, freeze=freeze)
                        require(ticket == decision.get("shared_risk_ticket") and deps.issubset(decision["authority_dependencies"]),
                                "SHARED_RISK_FREEZE_BINDING")
                    draw = promotion_panel.frozen(con, p, prior[3], freeze)
                    require(canonical(decode(prior[1]).get("panel_draw")) == canonical(draw) and
                            raw_digest(canonical(draw)) in decision["authority_dependencies"], "PROMOTION_PANEL_HISTORY")
                allocation = promotion_risk.enrollment(con, p, stored=True)
                require(decision.get("campaign_risk") == allocation, "PROMOTION_CAMPAIGN_RISK_HISTORY")
                if allocation and "registered_family" in allocation and not revoked:
                    deps = promotion_family.authority(con, allocation["registered_family"]["family_digest"],
                                                     trust, now, lineage=self.lineage, protocol=p)
                    require(deps.issubset(decision["authority_dependencies"]), "PROMOTION_FAMILY_HISTORY")
                revoked.update(trust.withdrawn.intersection((raw_digest(prior[0]), raw_digest(prior[1]))))
                checkpoint, revision = decision["baseline"], revision - 1
            else:
                row = con.execute(
                    "SELECT id,request,review,receipt FROM promotion_rollbacks "
                    "WHERE json_extract(CAST(receipt AS TEXT),'$.campaign')=? "
                    "AND json_extract(CAST(receipt AS TEXT),'$.revision')=?",
                    (campaign, revision)).fetchone()
                require(row is not None, "PROMOTION_HISTORY")
                rollback = decode(row[1])
                receipt = decode(row[3])
                require(type(rollback) is dict and type(receipt) is dict, "PROMOTION_HISTORY")
                require(identity(rollback) == row[0] and rollback.get("format") == ROLLBACK
                        and rollback.get("campaign") == campaign
                        and rollback["to"] == checkpoint and rollback["revision"] == revision - 1
                        and con.execute("SELECT head FROM promotion_history WHERE campaign=? AND revision=?",
                                        (campaign, revision - 1)).fetchone() == (rollback["from"],)
                        and receipt["rollback"] == row[0] and receipt["head"] == checkpoint
                        and receipt["previous"] == rollback["from"] and receipt["status"] == "ROLLED_BACK"
                        and receipt.get("format") == "scicert-promotion-rollback/1" and receipt["reason"] == rollback["reason"],
                        "PROMOTION_HISTORY")
                saved = decode(row[2])
                envelope, files = _restore(saved)
                require(type(receipt["rolled_back_at"]) is int and envelope["issued_at"] <= receipt["rolled_back_at"] <= now,
                        "PROMOTION_HISTORY")
                historical = TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers)
                _signed(row[0], rollback["reviewer"], "review", "ROLLBACK", envelope, files, historical, now, None)
                self._rollback_reviewer(con, rollback, trust)
                key = raw_digest(bytes.fromhex(trust.issuers[rollback["reviewer"]]["public_key"]))
                dependencies = {row[0], raw_digest(row[1]), key} | _authority_dependencies(saved)
                if rollback_evidence is not None:
                    rollback_evidence.update(dependencies)
                revoked.update((trust.withdrawn | trust.advisories).intersection(dependencies | {raw_digest(row[3])}))
                revision = con.execute("SELECT MAX(revision) FROM promotion_history "
                                       "WHERE campaign=? AND head=? AND revision<?",
                                       (campaign, checkpoint, revision - 1)).fetchone()[0]
                require(revision is not None, "PROMOTION_HISTORY")
        return usable and not revoked, state["withdrawals"], sorted(revoked)

    def current(self, campaign, *, trust, now, max_age):
        """Historical selection remains visible even if a withdrawal makes current use ineligible."""
        self._fresh(trust, now, max_age)
        _name(campaign)
        with self._transaction() as con:
            row = con.execute("SELECT head,revision FROM promotion_heads WHERE campaign=?", (campaign,)).fetchone()
            require(row is not None, "PROMOTION_UNKNOWN_CAMPAIGN")
            usable, withdrawals, revoked = self._selection_use(con, campaign, row[0], trust, now)
            return {"campaign": campaign, "checkpoint": row[0], "revision": row[1], "usable": usable,
                    "withdrawals": withdrawals, "withdrawn_promotion_authorities": revoked, **_AUTHORITY}

    @staticmethod
    def _rollback_reviewer(con, request, trust):
        issuers = trust.issuers
        reviewer = request["reviewer"]
        require(reviewer in issuers, "PROMOTION_ROLE_SEPARATION")
        for (producer,) in con.execute("SELECT DISTINCT producer FROM promotion_history WHERE campaign=? AND head IN (?,?)",
                                       (request["campaign"], request["from"], request["to"])):
            if producer:
                require(producer in issuers and issuers[producer]["public_key"] != issuers[reviewer]["public_key"],
                        "PROMOTION_ROLE_SEPARATION")

    def rollback(self, raw, attestation, attachments, *, trust, now, max_age):
        """Move the current head to an earlier selected, still-usable checkpoint under signed independent review."""
        self._fresh(trust, now, max_age)
        require(type(raw) is bytes and len(raw) <= 4096, "PROMOTION_ROLLBACK_BYTES")
        r = decode(raw)
        _fields(r, ("format", "campaign", "from", "to", "revision", "reason", "reviewer"), "PROMOTION_ROLLBACK_FIELDS")
        require(r["format"] == ROLLBACK and type(r["revision"]) is int and r["revision"] > 0
                and type(r["reason"]) is str and 0 < len(r["reason"]) <= 512 and r["from"] != r["to"], "PROMOTION_ROLLBACK")
        _name(r["campaign"])
        _name(r["reviewer"])
        _digest(r["from"])
        _digest(r["to"])
        key = identity(r)
        auth = _signed(key, r["reviewer"], "review", "ROLLBACK", attestation, attachments, trust, now, max_age)
        with self._transaction() as con:
            prior = con.execute("SELECT request,review,receipt FROM promotion_rollbacks WHERE id=?", (key,)).fetchone()
            if prior:
                require(prior[:2] == (raw, canonical(auth)), "PROMOTION_RETRY_CONFLICT")
                return decode(prior[2])
            head = con.execute("SELECT head,revision FROM promotion_heads WHERE campaign=?", (r["campaign"],)).fetchone()
            require(head == (r["from"], r["revision"]), "PROMOTION_STALE_BASELINE")
            history = con.execute("SELECT producer FROM promotion_history WHERE campaign=? AND head=? AND revision<?",
                                  (r["campaign"], r["to"], r["revision"])).fetchall()
            require(history, "PROMOTION_ROLLBACK_HISTORY")
            # Independent of producers that introduced both the abandoned and the restored checkpoint.
            self._rollback_reviewer(con, r, trust)
            usable, _, _ = self._selection_use(con, r["campaign"], r["to"], trust, now)
            require(usable, "PROMOTION_INELIGIBLE_CHECKPOINT")
            revision = r["revision"]+1
            con.execute("UPDATE promotion_heads SET head=?,revision=? WHERE campaign=?", (r["to"], revision, r["campaign"]))
            con.execute("INSERT INTO promotion_history VALUES (?,?,?,?)", (r["campaign"], revision, r["to"], history[0][0]))
            receipt = {"format": "scicert-promotion-rollback/1", "status": "ROLLED_BACK", "rollback": key,
                       "campaign": r["campaign"], "head": r["to"], "revision": revision, "previous": r["from"],
                       "reason": r["reason"], "trust_snapshot": trust.identity(), "rolled_back_at": now, **_AUTHORITY}
            promotion_family.advance(con, r["campaign"], now)
            con.execute("INSERT INTO promotion_rollbacks VALUES (?,?,?,?)", (key, raw, canonical(auth), canonical(receipt)))
            return receipt

    def audit(self, protocol_id):
        """Export the original frozen bytes, signature attachments and terminal report for independent inspection."""
        _digest(protocol_id)
        rows = self.store.connection.execute(
            "SELECT f.protocol,f.adoption,f.receipt,r.report,r.evaluator,r.review,r.receipt FROM promotion_freezes f "
            "LEFT JOIN promotion_results r ON r.id=f.id WHERE f.id=?", (protocol_id,)).fetchone()
        require(rows is not None, "PROMOTION_NOT_ADOPTED")
        p = _protocol(rows[0])
        freeze = decode(rows[2])
        require(identity(p) == protocol_id == freeze["protocol"], "PROMOTION_FREEZE_BINDING")
        if promotion_panel.enabled(p):
            promotion_panel.frozen(self.store.connection, p, protocol_id, freeze)
        witness = {}
        if draw_witness.config(p):
            require(canonical(freeze.get("draw_witness_request")) == canonical(draw_witness.statement(p, freeze)),
                    "DRAW_WITNESS_BINDING")
            witness["signed_draw_witness"] = draw_witness.export(self.store.connection, protocol_id)
        return {**witness, "protocol_bytes": rows[0], "signed_adoption": decode(rows[1]), "freeze": freeze,
                "report_bytes": rows[3], "signed_report": decode(rows[4]) if rows[4] else None,
                "signed_review": decode(rows[5]) if rows[5] else None, "decision": decode(rows[6]) if rows[6] else None}

    def decisions(self, campaign):
        """Return every accepted and rejected candidate decision in database commit order."""
        _name(campaign)
        rows = self.store.connection.execute(
            "SELECT r.receipt FROM promotion_results r JOIN promotion_freezes p ON r.id=p.id WHERE p.campaign=? ORDER BY r.rowid",
            (campaign,))
        return [decode(row[0]) for row in rows]
