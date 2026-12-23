"""Kernel evidence for completion bounds and confidence limits on an authenticated finite frame."""
import json
from pathlib import Path
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_source import kernel_decision
from ..core.owned_kernel import check_owned_source
from ..numerics.rational import rational

FORMAT = "scicert-native-decision-frame-input/1"
CONFIDENCE_FORMAT = "scicert-native-decision-frame-input/2"
RANK_FORMAT = "scicert-native-decision-frame-input/3"
RANK_RECEIPT = "scicert-native-decision-frame-proof/3"
CONFIDENCE_RECEIPT = "scicert-native-decision-frame-proof/2"
RECEIPT = "scicert-native-decision-frame-proof/1"
BOUNDS = "SciCert.Statistics.DecisionFrameBounds"
EVIDENCE = "SciCert.Statistics.DecisionFrameEvidence"
METHODS = [BOUNDS + "." + name for name in ("paired_change_bounded", "block_mean_bounded", "bounds_all_completions",
                                             "all_completions", "meets_iff_all_completions")]
METHODS.extend([EVIDENCE + ".case_completion_compatible", EVIDENCE + ".sound"])
LAW = "SciCert.Statistics.FiniteSamplingConfidence"
SUBSETS = "SciCert.Statistics.UniformSubsetConfidence"
CONFIDENCE = "SciCert.Statistics.DecisionFrameConfidence"
CONFIDENCE_METHODS = [
    *(LAW + "." + name for name in ("lowerCount_spec", "first_retained", "coverage", "mass_eq_choose", "total_eq_choose")),
    *(SUBSETS + "." + name for name in ("count_exact", "all_counts_normalized", "uniform_event_count",
                                      "uniform_subset_coverage", "checkedLower_sound")),
    *(CONFIDENCE + "." + name for name in ("gain_on_coverage", "joint_failure_bound", "sound", "checkReports_sound", "joint_from_frame", "joint_gain_from_frame")),
]
COMBINATION = "SciCert.Statistics.CombinationRank"
STRATIFIED = "SciCert.Statistics.StratifiedDraw"
ENTROPY = "SciCert.Statistics.DrawEntropy"
RANK_METHODS = [COMBINATION + ".rankEquiv_apply", COMBINATION + ".event_count",
                STRATIFIED + ".rankEquiv_apply", STRATIFIED + ".marginal_event_count",
                STRATIFIED + ".master_rank_coverage", STRATIFIED + ".sound"]
ENTROPY_RULE = "uniform-bytes-first-accepted-rank/v1"
NAMESPACE = "SciCertFrameInput"


def _fields(value, keys):
    require(type(value) is dict and value.keys() == set(keys), "FRAME_KERNEL_FIELDS")


def _list(items, convert):
    require(type(items) is list, "FRAME_KERNEL_LIST")
    return "[" + ",".join(convert(item) for item in items) + "]"


def _tuple(*values):
    return "⟨" + ",".join(values) + "⟩"


def _text(value):
    require(type(value) is str and value, "FRAME_KERNEL_LABEL")
    # canonical() has required printable ASCII. Lean ordinary string literals
    # and JSON then use exactly the same quoting for backslash and double quote.
    return json.dumps(value, ensure_ascii=True)


def _q(value):
    q = rational(value, 2048)
    return str(q.numerator) if q.denominator == 1 else f"({q.numerator}/{q.denominator}:ℚ)"


def _nat(value):
    require(type(value) is int and value >= 0, "FRAME_KERNEL_COUNT")
    return str(value)


def _flag(value):
    require(type(value) is bool, "FRAME_KERNEL_FLAG")
    return "true" if value else "false"


def _range(pair):
    require(type(pair) is list and len(pair) == 2, "FRAME_KERNEL_RANGE")
    return [_q(v) for v in pair]


def _block(b):
    _fields(b, ("name", "cases"))
    return _tuple(_text(b["name"]), _list(b["cases"], _text))


def _cell(c):
    thresholds = ("minimum_mean_utility_gain", "maximum_mean_brier_increase", "minimum_informative_success_fraction")
    _fields(c, ("name", "blocks", "sample_blocks", *thresholds))
    return _tuple(_text(c["name"]), _list(c["blocks"], _block), _nat(c["sample_blocks"]),
                  _tuple(*(_q(c[k]) for k in thresholds)))


def _row(r):
    scores = ("baseline_utility", "candidate_utility", "baseline_uncertainty_loss", "candidate_uncertainty_loss")
    flags = ("informative_opportunity", "candidate_satisfied", "candidate_abstained")
    _fields(r, ("case", *scores, *flags))
    return _tuple(_text(r["case"]), *(_q(r[k]) for k in scores), *(_flag(r[k]) for k in flags))


def _report(r):
    counts = ("informative_opportunities", "informative_successes", "population_blocks", "sample_blocks")
    checks = ("mean_utility_gain", "mean_brier_increase", "informative_success")
    _fields(r, ("name", "population_mean_block_gain_range", "population_mean_block_brier_increase_range",
                "informative_success_fraction_lower", *counts, "checks", "met"))
    _fields(r["checks"], checks)
    lower = r["informative_success_fraction_lower"]
    return _tuple(*_range(r["population_mean_block_gain_range"]), *_range(r["population_mean_block_brier_increase_range"]),
                  "none" if lower is None else "(some " + _q(lower) + ")",
                  *(_nat(r[k]) for k in counts), *(_flag(r["checks"][k]) for k in checks), _flag(r["met"]))


def _confidence_report(row):
    _fields(row, ("name", "test_level", "sample_winning_blocks", "lower_confidence_bound_on_winning_blocks",
                  "population_mean_block_gain_confidence_lower"))
    return _tuple("margin", _q(row["test_level"]), _nat(row["sample_winning_blocks"]),
                  _nat(row["lower_confidence_bound_on_winning_blocks"]), _q(row["population_mean_block_gain_confidence_lower"]))


def _declare_confidence(name, reports):
    claims = f"{name}ConfidenceReports"
    inputs = f"cells selected {name}Rows shares alpha margin armCount"
    computation = f"{CONFIDENCE}.evaluate {inputs} = some {claims}"
    witness = name + "_confidence_witness"
    accepted = f"{CONFIDENCE}.checkReports {inputs} {claims} = true"
    computed = name + "_confidence_reconstructed"
    guarantee = name + "_confidence_guaranteed"
    lines = [f"def {claims} : List {CONFIDENCE}.Report := {reports}",
             f"theorem {witness} : {accepted} := " + kernel_decision(accepted, "FRAME_KERNEL_CONFIDENCE_MISMATCH"),
             f"theorem {computed} : {computation} := {CONFIDENCE}.checkReports_sound {witness}",
             f"theorem {guarantee} : {CONFIDENCE}.Guarantees {inputs} {claims} := {CONFIDENCE}.sound {computed}"]
    return lines, [witness, computed, guarantee]


def _rank(value):
    require(type(value) is str and re.fullmatch(r"0|[1-9][0-9]*", value), "FRAME_KERNEL_RANK")
    return value


def _word(value):
    require(type(value) is str and re.fullmatch(r"(?:[0-9a-f]{2})+", value), "FRAME_KERNEL_ENTROPY_WORD")
    return _list(list(bytes.fromhex(value)), _nat)


def _declare_rank(data):
    require(type(data) is dict, "FRAME_KERNEL_FIELDS")
    has_entropy = "entropy" in data
    _fields(data, {"rank", "strata"} | ({"entropy"} if has_entropy else set()))
    require(type(data["strata"]) is list, "FRAME_KERNEL_LIST")
    strata = []
    draws = []
    for row in data["strata"]:
        _fields(row, ("name", "blocks", "sample_blocks", "subset_rank", "selected_blocks"))
        name = _text(row["name"])
        strata.append(_tuple(name, _list(row["blocks"], _text), _nat(row["sample_blocks"])))
        draws.append(_tuple(name, _rank(row["subset_rank"]), _list(row["selected_blocks"], _text)))
    inputs = "cells strata masterRank draws selected"
    accepted = f"{STRATIFIED}.check {inputs} = true"
    lines = [f"def strata : List {STRATIFIED}.Stratum := [" + ",".join(strata) + "]",
             f"def masterRank : Nat := {_rank(data['rank'])}",
             f"def draws : List {STRATIFIED}.Draw := [" + ",".join(draws) + "]",
             f"theorem ranked_draw_matches : {accepted} := " + kernel_decision(accepted, "FRAME_KERNEL_DRAW_MISMATCH"),
             f"theorem ranked_draw_guarantee : {STRATIFIED}.Guarantees {inputs} := {STRATIFIED}.sound ranked_draw_matches"]
    names = ["ranked_draw_matches", "ranked_draw_guarantee"]
    if has_entropy:
        trace = data["entropy"]
        _fields(trace, ("rule", "words"))
        require(trace["rule"] == ENTROPY_RULE, "FRAME_KERNEL_ENTROPY_RULE")
        inputs = f"({STRATIFIED}.choices strata) drawWords masterRank"
        accepted = f"{ENTROPY}.check {inputs} = true"
        lines.extend([f"def drawWords : List (List Nat) := {_list(trace['words'], _word)}",
                      f"theorem draw_words_match : {accepted} := " + kernel_decision(accepted, "FRAME_KERNEL_ENTROPY_MISMATCH"),
                      f"theorem draw_words_guarantee : {ENTROPY}.Guarantees {inputs} := {ENTROPY}.sound draw_words_match"])
        names.extend(["draw_words_match", "draw_words_guarantee"])
    lines.extend("#print axioms " + name for name in names)
    return lines, [NAMESPACE + "." + name for name in names]


def render(packet):
    """Quote only typed data and fixed theorem names into the owned proof template."""
    ranked = type(packet) is dict and packet.get("format") == RANK_FORMAT
    confidence = ranked or (type(packet) is dict and packet.get("format") == CONFIDENCE_FORMAT)
    fields = {"format", "protocol", "report", "draw", "selected_blocks", "cells", "harnesses"}
    if confidence:
        fields.add("sampling")
    if ranked:
        fields.add("rank_draw")
    _fields(packet, fields)
    require(packet["format"] in (FORMAT, CONFIDENCE_FORMAT, RANK_FORMAT) and all(type(packet[k]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", packet[k])
            for k in ("protocol", "report", "draw")), "FRAME_KERNEL_PINS")
    pin = raw_digest(canonical(packet))
    design = _list(packet["cells"], _cell)
    selected = _list(packet["selected_blocks"], _text)
    arms = packet["harnesses"]
    require(type(arms) is list and all(type(arm) is dict for arm in arms)
            and [arm.get("name") for arm in arms] in (["reference"], ["reference", "alternate"]), "FRAME_KERNEL_HARNESSES")
    lines = [f"import {EVIDENCE}", "set_option maxRecDepth 40000", "set_option maxHeartbeats 6000000",
             f"namespace {NAMESPACE}", f"open {EVIDENCE}", f"-- Host projection {pin}",
             f"def cells : List Cell := {design}", f"def selected : List String := {selected}"]
    audited = []
    if confidence:
        sampling = packet["sampling"]
        _fields(sampling, ("alpha", "confidence_level", "minimum_block_gain", "alpha_shares"))
        lines.insert(1, f"import {CONFIDENCE}")
        level_check = "confidenceLevel + alpha = 1"
        lines.extend([f'def shares : List Rat := {_list(sampling["alpha_shares"], _q)}',
                      f'def alpha : Rat := {_q(sampling["alpha"])}',
                      f'def margin : Rat := {_q(sampling["minimum_block_gain"])}',
                      f"def armCount : Nat := {len(arms)}",
                      f'def confidenceLevel : Rat := {_q(sampling["confidence_level"])}',
                      f"theorem confidence_level_matches : {level_check} := "
                      + kernel_decision(level_check, "FRAME_KERNEL_CONFIDENCE_LEVEL_MISMATCH"),
                      "#print axioms confidence_level_matches"])
        audited.append(NAMESPACE + ".confidence_level_matches")
    if ranked:
        data = packet["rank_draw"]
        declarations, names = _declare_rank(data)
        lines.insert(1, f"import {STRATIFIED}")
        if "entropy" in data:
            lines.insert(1, f"import {ENTROPY}")
        lines.extend(declarations)
        audited.extend(names)
    for arm in arms:
        fields = {"name", "rows", "cells", "all_cells_meet_requirements"}
        _fields(arm, fields | ({"confidence"} if confidence else set()))
        name = arm["name"]  # Already checked against the two fixed names.
        claims = _list(arm["cells"], _report)
        require([c["name"] for c in arm["cells"]] == [c["name"] for c in packet["cells"]], "FRAME_KERNEL_CELL_ORDER")
        rows = _list(arm["rows"], _row)
        passed = _flag(arm["all_cells_meet_requirements"])
        reconstructed = f"{name}_reconstructed"
        guaranteed = f"{name}_all_completions"
        decision = f"{name}_all_cells"
        obligation = f"evaluate cells selected {name}Rows = some {name}Reports"
        result = f"{name}Reports.all (·.met) = {passed}"
        lines.extend([f"def {name}Rows : List Row := {rows}", f"def {name}Reports : List Report := {claims}",
                      f"theorem {reconstructed} : {obligation} := " + kernel_decision(obligation, "FRAME_KERNEL_SCORE_MISMATCH"),
                      f"theorem {guaranteed} : FrameGuarantees cells selected {name}Rows {name}Reports := sound {reconstructed}",
                      f"theorem {decision} : {result} := " + kernel_decision(result, "FRAME_KERNEL_DECISION_MISMATCH")])
        theorems = [reconstructed, guaranteed, decision]
        if confidence:
            reports = _list(arm["confidence"], _confidence_report)
            require([c["name"] for c in arm["confidence"]] == [c["name"] for c in packet["cells"]], "FRAME_KERNEL_CELL_ORDER")
            declarations, names = _declare_confidence(name, reports)
            lines.extend(declarations)
            theorems.extend(names)
        for theorem in theorems:
            lines.append("#print axioms " + theorem)
            audited.append(NAMESPACE + "." + theorem)
    if confidence:
        for name, statement, theorem in (
            ("simultaneous_coverage", "JointGuarantee cells shares alpha armCount", "joint_from_frame"),
            ("simultaneous_gain_coverage", "JointGainGuarantee cells shares alpha margin armCount", "joint_gain_from_frame"),
        ):
            lines.extend([f"theorem {name} : {CONFIDENCE}.{statement} := {CONFIDENCE}.{theorem} reference_confidence_guaranteed",
                          "#print axioms " + name])
            audited.append(NAMESPACE + "." + name)
    lines.append("end " + NAMESPACE)
    return "\n".join(lines) + "\n", audited


def confidence_summary(packet):
    """Return the user-facing inference claims recorded by the v2 kernel projection."""
    require(packet["format"] in (CONFIDENCE_FORMAT, RANK_FORMAT), "FRAME_KERNEL_CONFIDENCE_FORMAT")
    sampling = packet["sampling"]
    return {"family_error_probability_upper": sampling["alpha"],
            "confidence_level": sampling["confidence_level"],
            "minimum_block_gain": sampling["minimum_block_gain"],
            "by_harness": {arm["name"]: arm["confidence"] for arm in packet["harnesses"]}}


def rank_summary(packet):
    """Expose the signed draw and sampling premise alongside the arithmetic checked by Lean."""
    require(packet["format"] == RANK_FORMAT, "FRAME_KERNEL_RANK_FORMAT")
    draw = packet["rank_draw"]
    premise = ("independent uniform source words and complete recording from the first attempt"
               if "entropy" in draw else "uniform master rank over the registered combinations")
    return {**draw, "selected_blocks": packet["selected_blocks"], "uniformity_premise": premise}


def certify(packet, *, installation, proof_path, budget=None):
    """Check the registered bounds and inference rule under every supplied harness."""
    require(installation is not None, "FRAME_KERNEL_INSTALLATION_REQUIRED")
    raw = canonical(packet)
    frozen = decode(raw)
    proof, names = render(frozen)
    ranked = frozen["format"] == RANK_FORMAT
    confidence = ranked or frozen["format"] == CONFIDENCE_FORMAT
    modules = [BOUNDS, EVIDENCE] + ([LAW, SUBSETS, CONFIDENCE] if confidence else [])
    methods = METHODS + (CONFIDENCE_METHODS if confidence else [])
    if ranked:
        modules.extend([COMBINATION, STRATIFIED])
        methods.extend(RANK_METHODS)
        if "entropy" in frozen["rank_draw"]:
            modules.append(ENTROPY)
            methods.extend([ENTROPY + ".acceptedEquiv", ENTROPY + ".sound"])
    native = check_owned_source(installation, modules, methods, names, proof, proof_path,
                                budget or Budget(Limits(seconds=installation.timeout)), helpers=[Path(__file__)])
    receipt = {
        "format": RECEIPT, "protocol": frozen["protocol"], "report": frozen["report"], "draw": frozen["draw"],
        "projection_sha256": raw_digest(raw), "kernel_checked": True,
        "all_cells_meet_requirements": {arm["name"]: arm["all_cells_meet_requirements"] for arm in frozen["harnesses"]},
        "scope": "deterministic bounds for all bounded completions of the supplied scored frame",
        "score_projection": "host reconstruction from the signed campaign evaluation",
        "statistical_confidence_kernel_checked": False, "empirical_qualification_established": False, "native": native,
    }
    if confidence:
        receipt.update(format=CONFIDENCE_RECEIPT,
                       scope="deterministic completion bounds and simultaneous finite-population gain bounds under uniform sampling",
                       statistical_confidence_kernel_checked=True, simultaneous_confidence_kernel_checked=True,
                       uniform_sampling_established=False,
                       confidence=confidence_summary(frozen))
    if ranked:
        receipt.update(format=RANK_RECEIPT, draw_mapping_kernel_checked=True,
                       entropy_mapping_kernel_checked="entropy" in frozen["rank_draw"], rank_draw=rank_summary(frozen))
    return receipt
