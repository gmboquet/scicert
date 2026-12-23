"""Compose the original solver and signed scientific error channels on one target."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..core.measures import q, unit
from ..numerics.rational import format_q, rational
from .solver_error_budget_intake import _prepare_solver_error_budget


RESULT = "scicert-solver-error-budget-composition/1"


def _computed(value, budget):
    return budget.fraction(rational(value, max_bits=budget.limits.arithmetic_bits))


def _project_solver(checked, budget):
    claim = checked["solver"]["claim"]
    target = checked["target"]
    selector = target["selector"]
    _, scale, offset = unit(target["unit"], budget)
    algebraic = _computed(checked["solver"]["algebraic_radius"], budget)
    if selector["kind"] == "coordinate/v1":
        value = q(claim["candidate"][selector["index"]], budget)
        multiplier = Fraction(1)
    else:
        quantity = claim["qoi"]
        value = q(quantity["offset"], budget)
        multiplier = Fraction(0)
        for weight, coordinate in zip(quantity["weights"], claim["candidate"], strict=True):
            weight = q(weight, budget)
            value = budget.fraction(value + weight * q(coordinate, budget))
            multiplier = budget.fraction(multiplier + abs(weight))
    return budget.fraction(scale * value + offset), budget.fraction(scale * multiplier * algebraic)


def _interval(center, radius, budget):
    return {"lower": format_q(budget.fraction(center - radius)),
            "upper": format_q(budget.fraction(center + radius))}


def compose_solver_error_budget(request_raw, original, *, adopted_digest, budget=None):
    """Return the conditional same-target enclosure or an explicit open or failed result."""
    return _compose_solver_error_budget(request_raw, original, adopted_digest, budget or Budget())


def _compose_solver_error_budget(request_raw, original, adopted_digest, budget, certificate=None):
    base = {
        "format": RESULT,
        "request_sha256": (
            raw_digest(request_raw) if type(request_raw) is bytes and len(request_raw) <= budget.limits.bytes else None
        ),
        "bound_established": False,
        "conditional_quantity_enclosure": None,
        "proof_input": None,
        "numerical_failure_events": [],
    }
    try:
        checked = _prepare_solver_error_budget(request_raw, original, adopted_digest, budget, certificate)
        base["proof_input"] = checked
        resources = checked["resources"]
        failures = resources["failures"]
        resource_blockers = {name: status for name, status in resources.get("targets", {}).items()
                             if status != "MET"}
        base["numerical_failure_events"] = failures
        center, algebraic = _project_solver(checked, budget)
        algebraic_entry = checked["channels"]["algebraic"]
        if algebraic_entry["status"] != "unresolved":
            require(_computed(algebraic_entry["radius"], budget) >= algebraic,
                    "SOLVER_ERROR_BUDGET_ALGEBRAIC_RADIUS")

        blockers = list(checked["unresolved_channels"])
        if checked["reference_value"] is None:
            blockers.append("independent_reference")
        result = {
            **base,
            "reported_quantity": format_q(center),
            "projected_discrete_radius": format_q(algebraic),
            "projected_discrete_enclosure": _interval(center, algebraic, budget),
            "missing_decomposition_inputs": blockers,
            "resource_target_blockers": resource_blockers,
            "signed_channel_sum": None,
            "conditional_radius": None,
            "status": "OPEN",
        }
        if blockers:
            return result

        difference = radius = Fraction(0)
        for row in checked["channels"].values():
            difference = budget.fraction(difference + _computed(row["difference"], budget))
            radius = budget.fraction(radius + _computed(row["radius"], budget))
        reference = _computed(checked["reference_value"], budget)
        require(budget.fraction(reference - center) == difference, "SOLVER_ERROR_BUDGET_DECOMPOSITION")
        return {
            **result,
            "signed_channel_sum": format_q(difference),
            "conditional_radius": format_q(radius),
            "conditional_quantity_enclosure": _interval(center, radius, budget),
            "status": "OPEN" if failures or resource_blockers else "CONDITIONAL",
        }
    except VerificationError as error:
        return {
            **base, "status": error.status,
            "numerical_failure_events": [*base["numerical_failure_events"], error.diagnostic()],
        }
