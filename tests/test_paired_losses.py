import pytest

from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import VerificationError
from scicert.evidence.paired_losses import (
    DESIGN_FORMAT, MAX_BLOCKS, NULL, REQUEST_FORMAT, SCORES_FORMAT, TAIL,
    evaluate_paired_comparison,
)


def documents(groups, pairs):
    plan = {
        "format": DESIGN_FORMAT, "sampling_context": "external-holdout/v1", "null": NULL,
        "partition_policy": "fixed-external-blocks/v1", "calibration_rows": ["fit"],
        "confirmation_blocks": groups,
    }
    pins = {"score_protocol_sha256": "sha256:" + "1" * 64, "baseline_checkpoint": "sha256:" + "2" * 64,
            "candidate_checkpoint": "sha256:" + "3" * 64, "metric": "absolute_error_K"}
    request = {"format": REQUEST_FORMAT, "design_sha256": raw_digest(canonical(plan)), "tail": TAIL,
               "alpha": "1/2", **pins}
    scores = {"format": SCORES_FORMAT, **pins, "rows": {
        name: {"baseline_loss": a, "candidate_loss": b} for name, (a, b) in pairs.items()
    }}
    return plan, request, scores


def evaluate(plan, request, scores):
    return evaluate_paired_comparison(canonical(scores), design=canonical(plan), request=canonical(request))


def test_joint_swap_and_inclusive_ties_at_threshold():
    # The first two rows may move only together. Their differences sum to one,
    # the third block contributes two, and the last contributes zero.
    plan, request, scores = documents({"a": "G1", "b": "G1", "c": "G2", "d": "G3"}, {
        "a": ("5/2", "0/1"), "b": ("0/1", "3/2"), "c": ("2/1", "0/1"), "d": ("7/1", "7/1"),
    })
    request["alpha"] = "1/4"
    result = evaluate(plan, request, scores)
    assert result["block_difference_sums"] == {"G1": "1/1", "G2": "2/1", "G3": "0/1"}
    assert result["mean_loss_improvement"] == "3/4"
    assert (result["assignments"], result["strictly_greater"], result["equal"]) == (8, 0, 2)
    assert result["p_value"] == "1/4"
    assert result["at_or_below_alpha"] is True


@pytest.mark.parametrize("pair,tail,equal,greater", [
    (("3/1", "3/1"), "1/1", 2, 0), (("2/1", "3/1"), "1/1", 1, 1),
])
def test_ties_and_adverse_results(pair, tail, equal, greater):
    got = evaluate(*documents({"row": "g"}, {"row": pair}))
    assert (got["p_value"], got["equal"], got["strictly_greater"]) == (tail, equal, greater)


def test_missing_rows_and_missing_half_pairs_withhold_the_entire_test():
    result = evaluate(*documents({"a": "g", "b": "g", "c": "h"}, {
        "a": ("1/1", "0/1"), "b": (None, "2/1"),
    }))
    assert result["resolution"] == "INCOMPLETE_PAIRS"
    assert result["missing_pair_ids"] == ["b", "c"] and result["assignments"] == 0
    assert result["p_value"] is result["at_or_below_alpha"] is result["mean_loss_improvement"] is None


def test_request_guards_repartitioned_rows_and_score_target_substitution():
    plan, request, scores = documents({"a": "g", "b": "g"}, {"a": ("1/1", "0/1"), "b": ("1/1", "0/1")})
    plan["confirmation_blocks"]["b"] = "h"
    with pytest.raises(VerificationError, match="PAIRED_DESIGN_IDENTITY"):
        evaluate(plan, request, scores)
    plan["confirmation_blocks"]["b"] = "g"
    scores["candidate_checkpoint"] = "sha256:" + "4" * 64
    with pytest.raises(VerificationError, match="PAIRED_SCORE_BINDING"):
        evaluate(plan, request, scores)


def test_excessive_enumeration_leakage_or_unplanned_score_fail_before_inference():
    with pytest.raises(VerificationError, match="PAIRED_BLOCK_LIMIT"):
        evaluate(*documents({str(i): str(i) for i in range(MAX_BLOCKS + 1)}, {}))
    with pytest.raises(VerificationError, match="PAIRED_CALIBRATION_LEAKAGE"):
        evaluate(*documents({"fit": "g"}, {}))
    with pytest.raises(VerificationError, match="PAIRED_UNPLANNED_ROW"):
        evaluate(*documents({"a": "g"}, {"fit": ("1/1", "0/1")}))
    with pytest.raises(VerificationError, match="PAIRED_NEGATIVE_LOSS"):
        evaluate(*documents({"a": "g"}, {"a": (None, "-1/1")}))

    with pytest.raises(VerificationError, match="PAIRED_CONFIRMATION_ROWS"):
        evaluate(*documents({str(i): "a" for i in range(513)}, {}))


def test_significance_is_conditional_even_with_uniform_improvement():
    groups = {str(i): str(i) for i in range(6)}
    result = evaluate(*documents(groups, {k: ("1/1", "0/1") for k in groups}))
    assert result["p_value"] == "1/64"
    assert result["status"] == "OPEN"
    assert result["exchangeability_established"] is False
    assert result["rsi_training_eligibility_established"] is False
