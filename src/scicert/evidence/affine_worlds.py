"""Joint affine measurement constraints for finite scientific world identification."""
from decimal import Decimal
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from ..numerics import affine_feasibility
from ..numerics.rational import rational
from . import finite_world_measurements as model


def _wire_fraction(q, budget):
    # Large determinants can exceed Python's integer-to-decimal conversion limit.
    limit = budget.limits.string_chars
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 4 * limit, "STRING_LIMIT")
    text = f"{Decimal(q.numerator):f}/{Decimal(q.denominator):f}"
    require(len(text) <= limit, "STRING_LIMIT")
    return text


def _coefficients(terms, variables):
    require(type(terms) is dict and terms.keys() <= set(variables), "FINITE_WORLD_NUISANCE_COORDINATES")
    return tuple(rational(terms[k], 256) if k in terms else Fraction(0) for k in variables)


def _prior(ref, bounds, variables):
    rows = {}
    for index, axis in enumerate(variables):
        lo, hi = bounds[axis]
        e = tuple(Fraction(i == index) for i in range(len(variables)))
        rows["bound", axis, "upper"] = (e, hi)
        rows["bound", axis, "lower"] = (tuple(-q for q in e), -lo)
    constraints = ref["nuisance_constraints"]
    model._inventory(constraints, 0)
    for name, row in sorted(constraints.items()):
        model._fields(row, ("coefficients", "upper"))
        rows["prior", name, "upper"] = (_coefficients(row["coefficients"], variables), rational(row["upper"], 256))
    return rows


def _channel_rows(predictions, observations, variables):
    require(type(predictions) is dict and predictions.keys() == observations.keys(), "FINITE_WORLD_CHANNEL_COVERAGE")
    rows = {}
    for name, prediction in sorted(predictions.items()):
        model._fields(prediction, ("interval", "sensitivities"))
        lo, hi = model._interval(prediction["interval"])
        _, scale, offset, measured_lo, measured_hi = observations[name]
        a = tuple(k * scale for k in _coefficients(prediction["sensitivities"], variables))
        # The predicted interval translated by a·z must intersect the measured interval.
        rows["channel", name, "upper"] = (a, measured_hi - (scale * lo + offset))
        rows["channel", name, "lower"] = (tuple(-k for k in a), scale * hi + offset - measured_lo)
    return rows


def _subset(rows, names):
    return {label: row for label, row in rows.items() if label[0] != "channel" or label[1] in names}


def _solve(rows, dimension, budget):
    return affine_feasibility.solve(tuple(rows.values()), dimension, budget=budget)


def _support(rows, multipliers):
    return sorted({label[1] for label, weight in zip(rows, multipliers, strict=True) if weight and label[0] == "channel"})


def _exclusions(rows, result, observations, dimension, budget):
    # Start with verified dual support. Drop any channel unnecessary for the contradiction.
    # A subset that is feasible stays feasible if additional constraints are removed.
    active = set(_support(rows, result["multipliers"]))
    require(active, "FINITE_WORLD_EMPTY_PRIOR")
    for name in sorted(active):
        trial = active - {name}
        if trial and "multipliers" in _solve(_subset(rows, trial), dimension, budget):
            active = trial
    singles = []
    for name in sorted(observations):
        if active == {name} or "multipliers" in _solve(_subset(rows, {name}), dimension, budget):
            singles.append(name)
    return singles, sorted(active) if len(active) > 1 else None


def witnessed_joint_exclusion(world, names):
    """Require that removing any cited channel restores a common feasible nuisance vector."""
    selected = set(names)
    rows = world["affine_rows"]
    known = {label[1] for label in rows if label[0] == "channel"}
    if world["feasible"] or len(selected) < 2 or not selected <= known:
        return False
    if selected == set(world["joint_exclusion"] or ()):
        return True
    dimension = len(world["variables"])
    budget = Budget()
    if "point" in _solve(_subset(rows, selected), dimension, budget):
        return False
    return all("point" in _solve(_subset(rows, selected - {name}), dimension, budget) for name in sorted(selected))


def evaluate(ref, observations, bounds, sources, target_scale, target_offset, budget):
    variables = tuple(sorted(bounds))
    prior = _prior(ref, bounds, variables)
    dimension = len(variables)
    prior_result = _solve(prior, dimension, budget)
    require("point" in prior_result, "FINITE_WORLD_EMPTY_PRIOR",
            "The registered nuisance domain must admit a common point before observations are considered")
    worlds, witnesses = {}, {}
    for name, world in sorted(ref["worlds"].items()):
        model._fields(world, ("target_value", "predictions"))
        rows = {**prior, **_channel_rows(world["predictions"], observations, variables)}
        result = _solve(rows, dimension, budget)
        feasible = "point" in result
        excluded, joint = ([], None) if feasible else _exclusions(rows, result, observations, dimension, budget)
        worlds[name] = {"world_id": name, "target_value": rational(world["target_value"], 256) * target_scale + target_offset,
                        "baseline_compatible": True, "feasible": feasible, "variables": variables, "affine_rows": rows,
                        "certificate": result, "prior_certificate": prior_result, "excluded_by": excluded, "joint_exclusion": joint}
        witnesses[name] = {"feasible_point": {k: _wire_fraction(v, budget) for k, v in zip(variables, result["point"], strict=True)}
                           if feasible else None, "excluded_by": excluded, "joint_exclusion": joint,
                           "contradiction": None if feasible else [
                               {"constraint": list(label), "weight": _wire_fraction(w, budget)}
                               for label, w in zip(rows, result["multipliers"], strict=True) if w]}
    retained = [name for name in worlds if worlds[name]["feasible"]]
    values = sorted({worlds[w]["target_value"] for w in retained})
    status = "empty-world-class" if not values else "point-model-conditional/v1" if len(values) == 1 else "set-model-conditional/v1"
    fact = {"status": status, "reference_format": model.AFFINE_FORMAT, "model_identity": ref["model_id"],
            "study_sampling": "supplied-measurements", "measurement_witnesses": witnesses,
            "retained_worlds": retained, "identified_target_values": values,
            "prior_feasible_point": {k: _wire_fraction(v, budget) for k, v in zip(variables, prior_result["point"], strict=True)}}
    return fact, worlds, sorted(sources)
