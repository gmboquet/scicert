"""Condition continuous trajectory alternatives on shared ages and proxy readings."""
from fractions import Fraction

from ..core.errors import require
from ..numerics import continuous_forward
from . import affine_worlds, finite_world_measurements, forward_worlds


def _response_details(response, budget):
    return {
        "age_bounds": [affine_worlds._wire_fraction(q, budget) for q in response.age],
        "reduction_error": affine_worlds._wire_fraction(response.reduction_error, budget),
        "structural_error": affine_worlds._wire_fraction(response.structural_error, budget),
    }


def evaluate(ref, observations, bounds, sources, target_type, attachment, budget):
    remainder = continuous_forward.TARGET_REMAINDER
    require(remainder not in bounds, "CONTINUOUS_FORWARD_RESERVED_AXIS")
    constraints = ref["nuisance_constraints"]
    finite_world_measurements._inventory(constraints, 0)
    for row in constraints.values():
        require(type(row) is dict and type(row.get("coefficients")) is dict, "FINITE_WORLD_NUISANCE_COORDINATES")
        require(remainder not in row["coefficients"], "CONTINUOUS_FORWARD_RESERVED_AXIS")

    bounds = dict(sorted(bounds.items()))
    projected_bounds = {**bounds, remainder: (Fraction(-1), Fraction(1))}
    probes = {None: ref["probes"]["target"], **ref["probes"]["channels"]}
    observed_ages = {name: observation[0] for name, observation in observations.items()}
    enclosed = False

    def law_responses(law):
        nonlocal enclosed
        computed = continuous_forward.evaluate(law, bounds, probes, observed_ages, budget)
        responses, readings = {}, {}
        for label, response in computed.items():
            radius = budget.fraction(response.reduction_error + response.structural_error)
            enclosed |= radius > 0
            # A target remainder variable encodes the interval sum in the
            # projection. No reading may constrain or use this artificial axis.
            coefficients = (*response.coefficients, radius if label is None else continuous_forward.ZERO)
            responses[label] = response.kind, response.constant, coefficients, radius
            if label is not None:
                age, _, _, lower, upper = observations[label]
                readings[label] = {
                    **_response_details(response, budget),
                    "reading_age_bounds": [affine_worlds._wire_fraction(q, budget) for q in age],
                    "reading_bounds": [affine_worlds._wire_fraction(q, budget) for q in (lower, upper)],
                }
        return responses, {"target": _response_details(computed[None], budget), "channels": readings}

    fact, worlds, pins = forward_worlds.project_study(
        ref, observations, projected_bounds, sources, target_type, attachment, budget,
        axes=tuple(projected_bounds), evaluate_law=law_responses)
    fact["result_kind"] = "outer-enclosure" if enclosed else "exact-attainable-set"
    if enclosed:
        fact["enclosed_intervals"] = fact.pop("identified_intervals")
        fact["prior_enclosed_intervals"] = fact.pop("prior_intervals")
        fact["target_enclosure_intervals"] = fact.pop("identified_target_intervals")
        fact["prior_target_enclosure_intervals"] = fact.pop("prior_target_intervals")
        if fact["enclosed_intervals"]:
            fact["status"] = "outer-enclosure-model-conditional/v1"
    return fact, worlds, pins
