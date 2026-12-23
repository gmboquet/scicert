"""Bind finite-population kernel obligations to an authenticated decision comparison."""
from pathlib import Path
import tempfile

from ..core.codec import canonical, raw_digest
from ..core.errors import require
from ..numerics.rational import rational
from . import decision_sampling

RULE = "kernel-finite-decision-cell-bounds/v1"
CONFIDENCE_RULE = "kernel-finite-decision-cell-bounds/v2"
RANK_RULE = "kernel-finite-decision-cell-bounds/v3"
_RULES = (RULE, CONFIDENCE_RULE, RANK_RULE)
_CONFIDENCE_FIELDS = ("sample_winning_blocks", "lower_confidence_bound_on_winning_blocks",
                      "test_level", "population_mean_block_gain_confidence_lower")
_FIELDS = ("population_mean_block_gain_range", "population_mean_block_brier_increase_range",
           "informative_success_fraction_lower", "informative_opportunities", "informative_successes",
           "population_blocks", "sample_blocks", "met", "checks")
_METRICS = ("baseline_utility", "candidate_utility", "baseline_uncertainty_loss", "candidate_uncertainty_loss")


def _id(document):
    return raw_digest(canonical(document))


def validate(p):
    from .promotion import _digest, _name

    policy = p["frame_proof"]
    require("decision_transfer" in p and decision_sampling.partial(p) and type(policy) is dict
            and set(policy) in ({"rule", "environment"}, {"rule", "environment", "draw_recorder"})
            and policy["rule"] in _RULES, "DECISION_FRAME_PROOF_POLICY")
    if "draw_recorder" in policy:
        recorder = policy["draw_recorder"]
        require(policy["rule"] == RANK_RULE and type(recorder) is dict and set(recorder) == {"issuer", "source"},
                "DRAW_WITNESS_POLICY")
        _name(recorder["issuer"])
        _digest(recorder["source"])
    _digest(policy["environment"])


def _rule(p, requested):
    adopted = p.get("frame_proof", {}).get("rule", RULE)
    selected = adopted if requested is None else requested
    require(selected in _RULES and adopted in _RULES and _RULES.index(selected) >= _RULES.index(adopted),
            "DECISION_FRAME_PROOF_RULE")
    return selected


def packet(p, report, draw, scores, *, rule=None):
    """Use the complete adopted roster and only the scores reconstructed from opened originals."""
    require("decision_transfer" in p and decision_sampling.partial(p) and draw is not None,
            "DECISION_FRAME_PROOF_DESIGN")
    plan = p["paired_skill_test"]
    blocks = {}
    for case in p["cases"]:
        blocks.setdefault(plan["case_blocks"][case], []).append(case)
    selected_rule = _rule(p, rule)
    confidence = selected_rule != RULE
    strata = decision_sampling.cell_strata(p)
    sampling = {}
    if confidence:
        sampling["sampling"] = {"alpha": plan["alpha"], "minimum_block_gain": plan["minimum_block_gain"],
                                "confidence_level": scores["decision_transfer"]["simultaneous_gain_confidence_level"],
                                "alpha_shares": [stratum["alpha_share"] for _, stratum in strata]}
    cells = []
    for cell, stratum in strata:
        cells.append({"name": stratum["name"], "sample_blocks": stratum["sample_blocks"],
                      "blocks": [{"name": b, "cases": blocks[b]} for b in stratum["blocks"]],
                      **{k: cell[k] for k in ("minimum_mean_utility_gain", "maximum_mean_brier_increase",
                                              "minimum_informative_success_fraction")}})
    comparisons = [("reference", scores["identification_comparison"], scores["decision_transfer"])]
    if "decision_harnesses" in p:
        alternate = scores["decision_factorial_harnesses"]
        comparisons.append(("alternate", alternate["alternate_summary"], alternate["alternate_transfer"]))
    harnesses = []
    for name, comparison, transfer in comparisons:
        rows = [{"case": row["case"], **{k: row[k] for k in _METRICS},
                 "informative_opportunity": row["informative_opportunity"],
                 "candidate_satisfied": row["candidate"]["criterion_satisfied"],
                 "candidate_abstained": row["candidate"]["answer"]["action"] == "abstain"} for row in comparison["cases"]]
        arm = {"name": name, "rows": rows, "cells": [
            {"name": cell["stratum"], **{k: cell[k] for k in _FIELDS}} for cell in transfer["cells"]],
            "all_cells_meet_requirements": transfer["all_cells_meet_requirements"]}
        if confidence:
            level = transfer["simultaneous_gain_confidence_level"]
            require(type(transfer["harness_count"]) is int and transfer["harness_count"] == len(comparisons)
                    and level == sampling["sampling"]["confidence_level"] and rational(level) + rational(plan["alpha"]) == 1
                    and all(cell["minimum_block_gain"] == plan["minimum_block_gain"] for cell in transfer["cells"]),
                    "DECISION_FRAME_CONFIDENCE_BINDING")
            arm["confidence"] = [{"name": cell["stratum"], **{k: cell[k] for k in _CONFIDENCE_FIELDS}}
                                 for cell in transfer["cells"]]
        harnesses.append(arm)
    version = _RULES.index(selected_rule) + 1
    if selected_rule == RANK_RULE:
        from . import promotion_panel
        require(canonical(promotion_panel.replay_draw(p, _id(p), draw)) == canonical(draw), "PROMOTION_PANEL_DRAW")
        ordered = plan["finite_panel"]["strata"]
        sampling["rank_draw"] = {"rank": str(draw["subset_rank"]), "strata": [
            {"name": stratum["name"], "blocks": stratum["blocks"], "sample_blocks": stratum["sample_blocks"],
             "subset_rank": str(part["subset_rank"]), "selected_blocks": part["selected_blocks"]}
            for stratum, part in zip(ordered, draw["strata"], strict=True)],
            **({"entropy": draw["entropy"]} if "entropy" in draw else {})}
    return {"format": f"scicert-native-decision-frame-input/{version}", **sampling, "protocol": _id(p),
            "report": _id({k: v for k, v in report.items() if k != "frame_certificate"}), "draw": _id(draw),
            "selected_blocks": draw["selected_blocks"], "cells": cells, "harnesses": harnesses}


def verify_statement(p, report, draw, scores):
    """Rebuild the signed projection. Fresh kernel checking belongs to scoring and independent decision."""
    from .promotion import _digest

    cert = report["frame_certificate"]
    rule = p["frame_proof"]["rule"]
    fields = {"rule", "environment", "projection", "proof_source", "checker_build", "method_sources", "helper_sources"}
    if rule != RULE:
        fields.add("confidence")
    if rule == RANK_RULE:
        fields.add("rank_draw")
    projection = packet(p, report, draw, scores)
    require(type(cert) is dict and cert.keys() == fields and cert["rule"] == rule and
            cert["environment"] == p["frame_proof"]["environment"] and cert["projection"] == _id(projection),
            "DECISION_FRAME_PROOF_BINDING")
    if rule != RULE:
        from .decision_frame_native import confidence_summary
        require(canonical(cert["confidence"]) == canonical(confidence_summary(projection)), "DECISION_FRAME_CONFIDENCE_BINDING")
    if rule == RANK_RULE:
        from .decision_frame_native import rank_summary
        require(canonical(cert["rank_draw"]) == canonical(rank_summary(projection)), "DECISION_FRAME_RANK_BINDING")
    for field in ("method_sources", "helper_sources"):
        sources = cert[field]
        require(type(sources) is dict and sources and all(type(path) is str and path for path in sources),
                "DECISION_FRAME_PROOF_BINDING")
        for pin in sources.values():
            _digest(pin)
    for key in ("environment", "projection", "proof_source", "checker_build"):
        _digest(cert[key])
    return cert


def authorities(cert):
    return {_id(cert), cert["environment"], cert["projection"], cert["proof_source"], cert["checker_build"],
            *cert["method_sources"].values(), *cert["helper_sources"].values()}


def certify(p, report, draw, scores, installation, *, rule=None):
    """Generate one proof for all arms, then extract the reproducible fields that the reviewers sign."""
    from ..core.lean_bridge import LeanInstallation
    from .decision_frame_native import certify as prove

    require(isinstance(installation, LeanInstallation), "DECISION_FRAME_KERNEL_REQUIRED")
    env = installation.proof_environment.identity
    require("frame_proof" not in p or env == p["frame_proof"]["environment"], "DECISION_FRAME_PROOF_ENVIRONMENT")
    selected = _rule(p, rule)
    projection = packet(p, report, draw, scores, rule=selected)
    destination = installation.artifact_directory
    if destination is not None:
        Path(destination).mkdir(parents=True, exist_ok=True)
        directory = Path(tempfile.mkdtemp(prefix="decision-frame-", dir=destination))
        details = prove(projection, installation=installation, proof_path=directory / "DecisionFrame.lean")
    else:
        with tempfile.TemporaryDirectory(prefix="scicert-frame-proof-") as parent:
            details = prove(projection, installation=installation, proof_path=Path(parent) / "DecisionFrame.lean")
        directory = None
    native = details["native"]
    require(details["kernel_checked"] is True and details["projection_sha256"] == _id(projection)
            and native["per_input_kernel_proof"] is True and native["proof_environment"]["manifest_sha256"] == env,
            "DECISION_FRAME_PROOF_BINDING")
    if selected != RULE:
        require(details["statistical_confidence_kernel_checked"] is True
                and details["simultaneous_confidence_kernel_checked"] is True, "DECISION_FRAME_CONFIDENCE_PROOF_REQUIRED")
    cert = {"rule": selected, "environment": env, "projection": details["projection_sha256"],
            "proof_source": native["proof_source_sha256"], "checker_build": native["checker_build"],
            "method_sources": native["method_sources"], "helper_sources": native["helper_sources"]}
    if selected != RULE:
        cert["confidence"] = details["confidence"]
    if selected == RANK_RULE:
        require(details["draw_mapping_kernel_checked"] is True and details["entropy_mapping_kernel_checked"] is
                ("entropy" in projection["rank_draw"]), "DECISION_FRAME_RANK_PROOF_REQUIRED")
        cert["rank_draw"] = details["rank_draw"]
    return {"certificate": cert, "verification": details, "proof_directory": str(directory) if directory else None}


def check_signed(gate, audit, raw_report, evaluator, reviewer, attachments, *, action, trust, now, signature_age, installation, rule=None):
    """Authenticate the signed case material before submitting a reconstructed statement to Lean."""
    from . import decision_study, identification_promotion, promotion_panel
    from .promotion import _authority_dependencies, _protocol, _restore, _roles, _scores, _signed, original_dependencies

    p = _protocol(audit["protocol_bytes"])
    key = _id(p)
    draw = audit["freeze"].get("panel_draw")
    require("decision_transfer" in p and decision_sampling.partial(p) and draw is not None, "DECISION_FRAME_PROOF_DESIGN")
    _roles(p, trust)
    adopter, adoption_data = _restore(audit["signed_adoption"])
    _signed(key, p["adopter"], "protocol-commitment", "ADOPT", adopter, adoption_data, trust, now, None)
    report, scores, checks = _scores(raw_report, p, key, panel_draw=draw, calibration_cutoff=adopter["issued_at"])
    subject = _id(report)
    evaluated = _signed(subject, p["evaluator"], "origin", "REPORT", evaluator, attachments, trust, now, signature_age)
    reviewed = _signed(subject, p["reviewer"], "review", action, reviewer, attachments, trust, now, signature_age)
    require(audit["freeze"]["adopted_at"] < evaluator["issued_at"] <= reviewer["issued_at"], "PROMOTION_FREEZE_ORDER")
    unavailable = trust.withdrawn | trust.advisories
    required = original_dependencies(p) | {key, raw_digest(audit["protocol_bytes"]), subject, raw_digest(raw_report),
                                           p["harness_digest"], p["suite_digest"]}
    required.update(decision_study.role_authorities(p, trust))
    required.update(scores["identification_comparison"]["source_dependencies"], promotion_panel.authorities(audit["freeze"]))
    for witness in (audit["signed_adoption"], evaluated, reviewed):
        required.update(_authority_dependencies(witness))
    previous = audit["decision"]
    if previous is not None:
        require(previous["protocol"] == key and previous["report"] == subject and canonical(previous["scores"]) == canonical(scores)
                and canonical(previous["checks"]) == canonical(checks) and previous["attempt"] == _id(
                    {"report": raw_digest(raw_report), "evaluator": evaluated, "review": reviewed}),
                "DECISION_FRAME_SIGNED_HISTORY")
        required.update(previous["authority_dependencies"])
        if "frame_proof" in p:
            require(authorities(scores["frame_certificate"]).issubset(previous["authority_dependencies"]),
                    "DECISION_FRAME_SIGNED_HISTORY")
    with gate._transaction() as con:
        projection = promotion_panel.project(p, key, promotion_panel.frozen(con, p, key, audit["freeze"]))
        custody, _ = gate._confirmation(con, projection, trust, report=report, now=now)
        for record in custody["case_custody"]:
            required.update(record["authority_dependencies"])
        if previous is not None:
            require(required.isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
        require(previous is not None or rule is None, "DECISION_FRAME_PROOF_RULE")
        identification_promotion.check_proof_material(con, projection, report, installation)
    proof = certify(p, report, draw, scores, installation, rule=rule)
    recorded = scores.get("frame_certificate")
    fresh = proof["certificate"]
    same_rule = recorded is not None and fresh["rule"] == recorded["rule"]
    if same_rule and (previous is None or fresh["checker_build"] == recorded["checker_build"]):
        require(fresh == recorded, "DECISION_FRAME_PROOF_BINDING")
    if previous is not None:
        require(authorities(fresh).isdisjoint(unavailable), "PROMOTION_PROTOCOL_WITHDRAWN")
        # A later checker may prove the same signed projection. Keep its identity distinct from the original.
        require(not same_rule or fresh["projection"] == recorded["projection"], "DECISION_FRAME_PROOF_BINDING")
        proof["reviewed_report"] = subject
        if "draw_witness" in custody:
            proof["draw_witness"] = custody["draw_witness"]
        proof["recorded_certificate"] = recorded
        proof["matches_recorded_certificate"] = (fresh == recorded) if recorded is not None else None
    return proof
