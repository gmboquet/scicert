"""Bind finite refinement, solver, terminal and same-law QoI evidence for GeoLean."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..numerics.rational import format_q
from .fem_refinement_intake import prepare_fem_refinement
from .geolean_handoff_common import fields, original_reader


REQUEST = "scicert-refined-qoi-proof-request/1"
NUMERICAL = "scicert-refined-qoi-numerical-evidence/1"
STATISTICAL = "scicert-refined-qoi-statistical-evidence/1"
PROOF_INPUT = "scicert-refined-qoi-proof-input/1"
_SCOPE = ("context_sha256", "quantity_sha256", "law_sha256", "procedure_sha256")
_REFINEMENT = ("family_sha256", "refinement_request_sha256", "reference_sha256")
_EVIDENCE = ("numerical_sha256", "statistical_sha256")


def _nonnegative(value, budget):
    parsed = q(value, budget)
    require(parsed >= 0, "REFINED_QOI_RADIUS")
    return parsed


def _risk(value, budget):
    parsed = q(value, budget)
    require(0 <= parsed <= 1, "REFINED_QOI_RISK")
    return parsed


def _check_role(value, states, number, read, budget):
    fields(value, (*states.keys(), number, "proof_sha256"), "REFINED_QOI_EVIDENCE_ROLE")
    require(all(value[name] == pin for name, pin in states.items()), "REFINED_QOI_LEVEL_BINDING")
    read(value["proof_sha256"], budget.limits.bytes)
    if number == "failure_upper":
        return _risk(value[number], budget)
    return _nonnegative(value[number], budget)


def prepare_refined_qoi(request_raw, original, *, budget=None):
    """Prepare the selected coverage obligation with all original proof premises."""
    budget = budget or Budget()
    require(callable(original), "REFINED_QOI_ORIGINAL_READER")
    limits = budget.limits
    read = original_reader(original, (), prefix="REFINED_QOI")
    request = fields(decode(request_raw, limits), (
        "format", *_SCOPE, *_REFINEMENT, *_EVIDENCE, "maximum_radius", "maximum_failure",
    ), "REFINED_QOI_REQUEST")
    require(request["format"] == REQUEST, "REFINED_QOI_REQUEST")
    scope = {key: request[key] for key in _SCOPE}
    for pin in scope.values():
        read(pin, limits.bytes)

    refinement = prepare_fem_refinement(*(read(request[key], limits.bytes) for key in _REFINEMENT), budget=budget)
    numerical = fields(decode(read(request["numerical_sha256"], limits.bytes), limits), (
        "format", *_SCOPE, "refinement_request_sha256", "adjacent", "terminal", "solver", "failure",
    ), "REFINED_QOI_NUMERICAL")
    statistical = fields(decode(read(request["statistical_sha256"], limits.bytes), limits), (
        "format", *_SCOPE, "allowance", "failure",
    ), "REFINED_QOI_STATISTICAL")
    require(numerical["format"] == NUMERICAL and statistical["format"] == STATISTICAL,
            "REFINED_QOI_FORMAT")
    require(all(numerical[key] == statistical[key] == scope[key] for key in _SCOPE),
            "REFINED_QOI_SAME_SCOPE")
    require(numerical["refinement_request_sha256"] == refinement["request_sha256"],
            "REFINED_QOI_REFINEMENT_BINDING")

    edges = refinement["transfers"]
    adjacent = numerical["adjacent"]
    require(type(adjacent) is list and len(adjacent) == len(edges), "REFINED_QOI_ADJACENT_ROSTER")
    numerical_radius = Fraction()
    for edge, selected in zip(edges, adjacent, strict=True):
        states = {key: edge[key] for key in ("from_state_sha256", "to_state_sha256", "transfer_sha256")}
        radius = _check_role(selected, states, "radius", read, budget)
        numerical_radius = budget.fraction(numerical_radius + radius)
    for role, index in (("terminal", -1), ("solver", 0)):
        selected = {"state_sha256": refinement["levels"][index]["state_sha256"]}
        radius = _check_role(numerical[role], selected, "radius", read, budget)
        numerical_radius = budget.fraction(numerical_radius + radius)

    statistical_radius = _check_role(statistical["allowance"], {}, "radius", read, budget)
    total = budget.fraction(numerical_radius + statistical_radius)
    failure = budget.fraction(
        _check_role(numerical["failure"], {}, "failure_upper", read, budget)
        + _check_role(statistical["failure"], {}, "failure_upper", read, budget)
    )
    require(total <= _nonnegative(request["maximum_radius"], budget), "REFINED_QOI_RADIUS_CAP")
    require(failure <= _risk(request["maximum_failure"], budget), "REFINED_QOI_FAILURE_CAP")
    return {
        "format": PROOF_INPUT,
        "request_sha256": raw_digest(request_raw),
        **scope, **{key: request[key] for key in (*_REFINEMENT, *_EVIDENCE)},
        "refinement": refinement,
        "numerical_evidence": numerical,
        "statistical_evidence": statistical,
        "numerical_radius": format_q(numerical_radius),
        "total_radius": format_q(total),
        "failure_upper_if_premises_checked": format_q(failure),
        "coverage_lower_if_premises_checked": format_q(budget.fraction(1 - failure)),
        "intake_task": "GEOLEAN-IN-W42-A03",
        "theorem": "GeoLean.FEM.RefinedQoICoverage.CheckedSelection.same_law_coverage",
        "required_premises": [
            "The exact selected context and quantity define one measurable target and report.",
            "Each finite adjacent bound, the original coarse solver bound and the terminal bound hold for that quantity.",
            "The numerical and statistical error events and both failure bounds apply under the selected same law and procedure.",
        ],
        "coverage_established": False,
        "proof_premises_checked": False,
    }
