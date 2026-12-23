"""Exact paired block sign-flip comparison under a declared symmetry null."""
from fractions import Fraction
from math import lcm
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational


DESIGN_FORMAT = "scicert-paired-block-design/1"
REQUEST_FORMAT = "scicert-paired-block-request/1"
SCORES_FORMAT = "scicert-paired-losses/1"
RESULT_FORMAT = "scicert-paired-block-result/1"
NULL = "joint-invariance-under-independent-blockwise-candidate-swaps/v1"
TAIL = "baseline-minus-candidate-mean-loss-greater-or-equal/v1"
MAX_BLOCKS = 16
MAX_ROWS = 512
LIMITS = Limits(bytes=262144, nodes=24000, depth=12, string_chars=2048)


def _document(raw, schema, *fields):
    value = decode(raw, LIMITS)
    require(type(value) is dict and set(value) == {"format", *fields} and value["format"] == schema,
            "PAIRED_DOCUMENT", schema)
    return value


def _text(value):
    return type(value) is str and 0 < len(value.strip()) <= 128


def _read_protocol(design, request):
    target = _document(request, REQUEST_FORMAT, "design_sha256", "score_protocol_sha256", "baseline_checkpoint",
                       "candidate_checkpoint", "metric", "alpha", "tail")
    require(type(design) is bytes and raw_digest(design) == target["design_sha256"], "PAIRED_DESIGN_IDENTITY")
    require(all(type(target[key]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", target[key])
                for key in ("score_protocol_sha256", "baseline_checkpoint", "candidate_checkpoint"))
            and target["baseline_checkpoint"] != target["candidate_checkpoint"], "PAIRED_CHECKPOINTS")
    require(_text(target["metric"]) and target["tail"] == TAIL and 0 < rational(target["alpha"], 128) < 1,
            "PAIRED_TEST_REQUEST")
    plan = _document(design, DESIGN_FORMAT, "sampling_context", "null", "partition_policy",
                     "calibration_rows", "confirmation_blocks")
    require(plan["sampling_context"] in ("retrospective-public/v1", "external-holdout/v1")
            and plan["null"] == NULL and plan["partition_policy"] == "fixed-external-blocks/v1",
            "PAIRED_DESIGN_ASSUMPTIONS")
    groups, calibration = plan["confirmation_blocks"], plan["calibration_rows"]
    require(type(calibration) is list and len(calibration) <= MAX_ROWS and all(_text(s) for s in calibration)
            and len(set(calibration)) == len(calibration), "PAIRED_CALIBRATION_ROWS")
    require(type(groups) is dict and 0 < len(groups) <= MAX_ROWS and all(_text(k) and _text(v)
            for k, v in groups.items()), "PAIRED_CONFIRMATION_ROWS")
    require(not set(calibration).intersection(groups), "PAIRED_CALIBRATION_LEAKAGE")
    require(len(set(groups.values())) <= MAX_BLOCKS, "PAIRED_BLOCK_LIMIT")
    return target, plan


def _tail(weights):
    # Each assignment has equal probability under the joint null, including
    # sign choices on zero blocks. Integer scaling preserves exact ties.
    observed = sum(weights)
    assignments = [(0, 0)]
    greater = equal = 0
    while assignments:
        index, total = assignments.pop()
        if index == len(weights):
            greater += total > observed
            equal += total == observed
        else:
            weight = weights[index]
            assignments.extend(((index + 1, total + weight), (index + 1, total - weight)))
    return greater, equal


def evaluate_paired_comparison(scores: bytes, *, design: bytes, request: bytes) -> dict:
    """Compare nonnegative paired losses, weighting each planned row equally.

    The caller supplies a fixed request and partition independently of the score
    table. The one-sided p-value conditions on exact block-swap invariance
    under the null. This host calculation cannot establish that assumption.
    """
    target, plan = _read_protocol(design, request)
    pins = ("score_protocol_sha256", "baseline_checkpoint", "candidate_checkpoint", "metric")
    table = _document(scores, SCORES_FORMAT, *pins, "rows")
    require(all(table[key] == target[key] for key in pins), "PAIRED_SCORE_BINDING")
    groups, rows = plan["confirmation_blocks"], table["rows"]
    require(type(rows) is dict and set(rows) <= groups.keys(), "PAIRED_UNPLANNED_ROW")
    differences = {}
    for row, losses in rows.items():
        require(type(losses) is dict and set(losses) == {"baseline_loss", "candidate_loss"}, "PAIRED_LOSSES")
        pair = [None if losses[k] is None else rational(losses[k], 128) for k in ("baseline_loss", "candidate_loss")]
        require(all(loss is None or loss >= 0 for loss in pair), "PAIRED_NEGATIVE_LOSS")
        if None not in pair:
            differences[row] = pair[0] - pair[1]
    missing = sorted(set(groups) - differences.keys())
    result = {
        "format": RESULT_FORMAT, "status": "OPEN", "resolution": "INCOMPLETE_PAIRS" if missing else "EXACT_CONDITIONAL_TAIL",
        "score_source": "SUPPLIED_PAIRED_LOSSES", "score_sha256": raw_digest(scores),
        "design_sha256": raw_digest(design), "request_sha256": raw_digest(request),
        **{key: target[key] for key in (*pins, "tail", "alpha")},
        "null": plan["null"], "sampling_context": plan["sampling_context"],
        "assumptions": ["FIXED_TARGET_AND_BLOCK_PARTITION", "JOINT_BLOCK_SIGN_INVARIANCE_UNDER_NULL"],
        "planned_rows": len(groups), "block_count": len(set(groups.values())), "missing_pair_ids": missing,
        "block_difference_sums": None, "mean_loss_improvement": None, "assignments": 0,
        "strictly_greater": None, "equal": None, "p_value": None, "at_or_below_alpha": None,
        "prospective_preregistration_established": False, "exchangeability_established": False,
        "randomized_assignment_established": False, "prospective_skill_established": False,
        "rsi_training_eligibility_established": False,
    }
    if missing:
        return result
    denominator = 1
    for difference in differences.values():
        denominator = lcm(denominator, difference.denominator)
        require(denominator.bit_length() <= 2048, "PAIRED_ARITHMETIC_LIMIT")
    sums = dict.fromkeys(sorted(set(groups.values())), 0)
    for row, difference in differences.items():
        sums[groups[row]] += difference.numerator * (denominator // difference.denominator)
    weights = list(sums.values())
    greater, equal = _tail(weights)
    assignments = 2 ** len(weights)
    p_value = Fraction(greater + equal, assignments)
    result.update(
        block_difference_sums={name: format_q(Fraction(weight, denominator)) for name, weight in sums.items()},
        mean_loss_improvement=format_q(Fraction(sum(weights), len(groups) * denominator)),
        assignments=assignments, strictly_greater=greater, equal=equal, p_value=format_q(p_value),
        at_or_below_alpha=p_value <= rational(target["alpha"], 128),
    )
    return result
