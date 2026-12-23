"""Prepare original optimization claims on an independently selected domain."""

from ..core.budget import Budget
from ..core.codec import raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .inference_diagnostics import _packet, _q, _request

_PREFIX = "OPTIMIZATION_SEARCH"
_TARGET_ROLES = {"optimization": ("feasible_class", "objective")}


def _band(estimate, material, budget):
    code = _PREFIX + "_NUMERICAL"
    fields(estimate, ("original", "computed", "error"), code)
    material(estimate["original"])
    value = _q(estimate["computed"], budget)
    error = _q(estimate["error"], budget)
    require(error >= 0, code)
    return budget.fraction(value - error), budget.fraction(value + error)


def _lower_bound(bound, material, budget):
    code = _PREFIX + "_GLOBAL"
    fields(bound, ("original", "lower_estimate", "search_error"), code)
    material(bound["original"])
    estimate = _q(bound["lower_estimate"], budget)
    error = _q(bound["search_error"], budget)
    require(error >= 0, code)
    return budget.fraction(estimate - error)


def prepare_original_optimization(request_raw, result_raw, *, adopted_request_sha256,
                                  originals, restricted=(), budget=None):
    """Check the original search packet and conditional signed-score arithmetic."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    require(type(request_raw) is bytes and type(result_raw) is bytes, _PREFIX + "_ORIGINALS")
    require(len(request_raw) + len(result_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, result_pin = raw_digest(request_raw), raw_digest(result_raw)
    require(request_pin == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_pin, result_pin)), _PREFIX + "_RESTRICTED")
    read = original_reader(originals, blocked | {result_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    request = _request(request_raw, material, budget, target_roles=_TARGET_ROLES)
    packet = _packet(result_raw, request, "geolean-inference-search-result/1",
                     ("profile",), limits, _PREFIX + "_PACKET")
    code = _PREFIX + "_PROFILE"
    profile = fields(packet["profile"], ("kind", "termination", "candidate", "global", "peer", "verdict"), code)
    require(profile["kind"] == "search", code)
    material(profile["termination"])
    candidate_lower, candidate_upper = _band(profile["candidate"], material, budget)
    gap = None
    peer_gap = None
    if profile["global"] is not None:
        whole_lower = _lower_bound(profile["global"], material, budget)
        gap = budget.fraction(candidate_upper - whole_lower)
        require(gap >= 0, _PREFIX + "_INCONSISTENT_BOUNDS")
    if profile["peer"] is not None:
        _, peer_upper = _band(profile["peer"], material, budget)
        peer_gap = budget.fraction(candidate_lower - peer_upper)
        require(gap is None or peer_gap <= gap, _PREFIX + "_INCONSISTENT_BOUNDS")

    target = request["target"]
    requested = _q(target["requested_gap"], budget)
    if gap is not None and gap <= requested:
        verdict = "met"
    elif peer_gap is not None and peer_gap > requested:
        verdict = "adverse"
    else:
        verdict = "unresolved"
    require(verdict == profile["verdict"], _PREFIX + "_VERDICT")
    return {
        "format": "scicert-optimization-source-preparation/1",
        "status": "PENDING_NATIVE_MEANING",
        "request_sha256": request_pin,
        "result_sha256": result_pin,
        "target": target,
        "signed_candidate_band": {"lower": format_q(candidate_lower), "upper": format_q(candidate_upper)},
        "whole_domain_gap_upper": None if gap is None else format_q(gap),
        "feasible_peer_gap_lower": None if peer_gap is None else format_q(peer_gap),
        "conditional_verdict": verdict,
        "candidate_profile": profile,
        "physical_performance_established": False,
        "intervention_executed": False,
    }
