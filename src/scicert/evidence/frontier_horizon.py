"""Bind primary and reference claims on the exact same long-horizon target."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.language_models import verify_doubling_horizon
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

_PREFIX = "FRONTIER_HORIZON"
_CONTEXT = ("model", "observable", "initial_or_law", "assumptions")
_METHOD = ("method", "observer", "request", "report")
_ROUTES = {
    "same_initial": "same_initial_orbit",
    "uniform_mean": "invariant_average",
    "finite_history": "finite_history",
    "first_crossing": "first_transition",
}


def _checked_method(originals, read, material, *, maximum_steps, limits):
    code = _PREFIX + "_METHOD"
    fields(originals, _METHOD, code)
    pins = {role: material(originals[role]) for role in _METHOD}
    request_raw = read(pins["request"], limits.bytes)
    packet_raw = read(pins["report"], limits.bytes)
    request = fields(decode(request_raw, limits), ("format", "declaration"), code)
    declaration = request["declaration"]
    require(type(declaration) is dict and set(_CONTEXT) <= declaration.keys(), code)
    contexts = {role: read(material(declaration[role]), limits.bytes) for role in _CONTEXT}
    checked = verify_doubling_horizon(
        request_raw, packet_raw, adopted_digest=pins["request"], contexts=contexts,
        maximum_steps=maximum_steps, limits=limits,
    )
    return pins, checked


def prepare_original_horizon_review(review_raw, *, adopted_review_sha256, adopted_candidate_sha256,
                                    originals, maximum_steps, restricted=(), budget=None):
    """Check original-byte scope and matching host results while native review remains pending."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = _PREFIX + "_REVIEW"
    require(type(review_raw) is bytes and len(review_raw) <= limits.bytes, code)
    review_pin = raw_digest(review_raw)
    require(review_pin == adopted_review_sha256, _PREFIX + "_REVIEW_IDENTITY")
    blocked = frozenset(restricted)
    require(review_pin not in blocked, _PREFIX + "_RESTRICTED")
    read = original_reader(originals, blocked | {review_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    review = fields(decode(review_raw, limits),
                    ("format", "review_evidence", "scope", "authority", "primary", "reference", "reviewer"), code)
    require(review["format"] == "geolean-frontier-claim-review/1"
            and review["authority"] == "conditional_mathematics", code)
    evidence = material(review["review_evidence"])
    reviewer = material(review["reviewer"])
    scope = fields(review["scope"], ("route", "candidate", "target", "output_meaning"), _PREFIX + "_SCOPE")
    candidate = material(scope["candidate"])
    require(candidate == adopted_candidate_sha256, _PREFIX + "_CANDIDATE")
    material(scope["target"])
    material(scope["output_meaning"])

    primary, primary_result = _checked_method(
        review["primary"], read, material, maximum_steps=maximum_steps, limits=limits,
    )
    reference, reference_result = _checked_method(
        review["reference"], read, material, maximum_steps=maximum_steps, limits=limits,
    )
    require(all(primary[role] != reference[role] for role in ("method", "observer", "report"))
            and reviewer not in (primary["observer"], reference["observer"]), _PREFIX + "_ROLE_ALIAS")
    declaration = primary_result["declaration"]
    require(canonical(declaration, limits) == canonical(reference_result["declaration"], limits),
            _PREFIX + "_TARGET_MISMATCH")
    require(scope["route"] == _ROUTES[declaration["target"]["kind"]]
            and scope["target"] == declaration["initial_or_law"]
            and scope["output_meaning"] == declaration["observable"], _PREFIX + "_SCOPE")
    require(primary_result["report"] == reference_result["report"], _PREFIX + "_RESULT_MISMATCH")
    return {
        "format": "scicert-frontier-horizon-preparation/1",
        "status": "PENDING_NATIVE_REVIEW",
        "review_sha256": review_pin,
        "review_evidence_sha256": evidence,
        "reviewer_sha256": reviewer,
        "scope": scope,
        "declaration": declaration,
        "primary_originals": primary,
        "reference_originals": reference,
        "report": primary_result["report"],
        "maximum_steps": maximum_steps,
        "native_kernel_checked": False,
        "independent_empirical_review_established": False,
    }
