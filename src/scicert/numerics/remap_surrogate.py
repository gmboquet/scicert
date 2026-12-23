"""Project source-bound affine and polynomial donor means over a shared parameter box."""
from dataclasses import dataclass
from fractions import Fraction

from scicert.core.codec import canonical
from scicert.core.errors import require
from scicert.evidence.vector_observations import _fields, _label
from .polynomial_bounds import bernstein_bounds
from .rational import format_q, rational


MEAN_MAP = "scicert-spacetime-donor-affine-mean-map/1"
POLYNOMIAL_MEAN_MAP = "scicert-spacetime-donor-polynomial-mean-map/1"
_CODE = "SPACETIME_SURROGATE"


@dataclass
class DonorPair:
    axes: dict
    point: dict
    reference: dict
    surrogate: dict
    subdivision_depth: int | None


def _affine(row, axes, budget):
    _fields(row, ("offset", "coefficients"), _CODE + "_FORM")
    coefficients = row["coefficients"]
    require(type(coefficients) is dict and coefficients.keys() <= axes.keys(), _CODE + "_FORM")
    budget.tick(1 + len(coefficients))
    bits = budget.limits.input_integer_bits
    terms = {((axis, 1),): rational(value, bits) for axis, value in coefficients.items()}
    terms[()] = rational(row["offset"], bits)
    return terms


def _polynomial(row, axes, budget):
    _fields(row, ("terms",), _CODE + "_FORM")
    require(type(row["terms"]) is list, _CODE + "_FORM")
    terms = {}
    for term in row["terms"]:
        _fields(term, ("powers", "coefficient"), _CODE + "_FORM")
        powers = term["powers"]
        require(type(powers) is dict and powers.keys() <= axes.keys(), _CODE + "_POWER")
        budget.tick(1 + len(powers))
        require(all(type(power) is int and 0 < power <= 4 for power in powers.values()) and
                sum(powers.values()) <= 4, _CODE + "_POWER")
        monomial = tuple(sorted(powers.items()))
        value = rational(term["coefficient"], budget.limits.input_integer_bits)
        require(value and monomial not in terms, _CODE + "_TERM")
        terms[monomial] = value
    return terms


def _model(doc, context, inputs, budget):
    _fields(doc, ("format", *context, "axes", "donor_means"), _CODE + "_MODEL")
    require(doc["format"] in (MEAN_MAP, POLYNOMIAL_MEAN_MAP) and all(
        canonical(doc[key]) == canonical(value) for key, value in context.items()
    ), _CODE + "_BINDING")
    bounds = doc["axes"]
    require(type(bounds) is dict and bounds, _CODE + "_AXES")
    bits = budget.limits.input_integer_bits
    axes = {}
    for axis, interval in bounds.items():
        budget.tick()
        _label(axis)
        require(type(interval) is list and len(interval) == 2, _CODE + "_AXES")
        lo, hi = (rational(value, bits) for value in interval)
        require(lo <= hi, _CODE + "_AXES")
        axes[axis] = lo, hi

    rows = doc["donor_means"]
    _fields(rows, inputs, _CODE + "_DONORS")
    parse = _affine if doc["format"] == MEAN_MAP else _polynomial
    return axes, {donor: parse(row, axes, budget) for donor, row in rows.items()}


def prepare(witness, original, context, inputs, budget):
    """Resolve the two original mean maps and bind the surrogate's nominal field."""
    extras = ("subdivision_depth",) if type(witness) is dict and "subdivision_depth" in witness else ()
    _fields(witness, ("reference_model_sha256", "surrogate_model_sha256", "parameter_point", *extras),
            _CODE + "_WITNESS")
    reference_doc = original(witness["reference_model_sha256"])
    surrogate_doc = original(witness["surrogate_model_sha256"])
    axes, reference = _model(reference_doc, context, inputs, budget)
    surrogate_axes, surrogate = _model(surrogate_doc, context, inputs, budget)
    require(surrogate_axes == axes, _CODE + "_SUPPORT")
    polynomial = POLYNOMIAL_MEAN_MAP in (reference_doc["format"], surrogate_doc["format"])
    depth = witness.get("subdivision_depth")
    require(bool(extras) == polynomial and (not polynomial or type(depth) is int and 0 <= depth <= 12),
            _CODE + "_SUBDIVISION")
    encoded = witness["parameter_point"]
    _fields(encoded, axes, _CODE + "_POINT")
    point = {}
    for axis, (lo, hi) in axes.items():
        budget.tick()
        value = rational(encoded[axis], budget.limits.input_integer_bits)
        require(lo <= value <= hi, _CODE + "_POINT")
        point[axis] = value
    for donor, terms in surrogate.items():
        budget.tick()
        value = Fraction(0)
        for powers, term in terms.items():
            for axis, power in powers:
                term = budget.fraction(term * budget.fraction(point[axis] ** power))
            value = budget.fraction(value + term)
        require(value == inputs[donor][0], _CODE + "_NOMINAL")
    return DonorPair(axes, point, reference, surrogate, depth)


def _projection(means, sensitivities, budget):
    projected = {}
    for donor, terms in means.items():
        budget.tick()
        sensitivity = sensitivities[donor]
        for powers, value in terms.items():
            term = budget.fraction(sensitivity * value)
            projected[powers] = budget.fraction(projected.get(powers, 0) + term)
    return projected


def _affine_bounds(form, axes, budget):
    lo = hi = form.get((), Fraction(0))
    for powers, coefficient in form.items():
        if not powers:
            continue
        (axis, _), = powers
        left, right = (budget.fraction(coefficient * endpoint) for endpoint in axes[axis])
        lo = budget.fraction(lo + min(left, right))
        hi = budget.fraction(hi + max(left, right))
    return lo, hi


def _bounds(form, axes, depth, budget):
    form = {powers: value for powers, value in form.items() if value}
    if all(not powers or len(powers) == 1 and powers[0][1] == 1 for powers in form):
        return _affine_bounds(form, axes, budget)
    active = sorted({axis for powers in form for axis, _ in powers})
    budget.tick(len(active) * len(form))
    dense = {}
    for powers, value in form.items():
        sparse = dict(powers)
        dense[tuple(sparse.get(axis, 0) for axis in active)] = value
    box = tuple(axes[axis] for axis in active)
    split_axes = [idx for idx, (lo, hi) in enumerate(box)
                  if lo < hi and any(powers[idx] > 1 for powers in dense)]
    if depth == 0 or not split_axes:
        return bernstein_bounds(dense, box, budget)

    # Bounds on all dyadic children cover the original box. Multiaffine
    # coordinates already attain their extrema at their boundary values.
    stack = [(box, 0)]
    lo = hi = None
    while stack:
        cell, level = stack.pop()
        budget.tick()
        if level == depth:
            lower, upper = bernstein_bounds(dense, cell, budget)
            lo = lower if lo is None else min(lo, lower)
            hi = upper if hi is None else max(hi, upper)
            continue
        axis = split_axes[level % len(split_axes)]
        left, right = cell[axis]
        mid = budget.fraction((left + right) / 2)
        for interval in ((mid, right), (left, mid)):
            stack.append((cell[:axis] + (interval,) + cell[axis + 1:], level + 1))
    return lo, hi


def enclose(pair, sensitivities, budget):
    """Keep the parameter shared across donors and the two model responses."""
    reference = _projection(pair.reference, sensitivities, budget)
    surrogate = _projection(pair.surrogate, sensitivities, budget)
    difference = {
        powers: budget.fraction(reference.get(powers, 0) - surrogate.get(powers, 0))
        for powers in sorted(reference.keys() | surrogate.keys())
    }
    depth = pair.subdivision_depth or 0
    reference_band = _bounds(reference, pair.axes, depth, budget)
    discrepancy = _bounds(difference, pair.axes, depth, budget)
    result = {
        "format": "scicert-spacetime-affine-surrogate-witness-result/1",
        "parameter_point": {axis: format_q(value) for axis, value in pair.point.items()},
        "parameter_box": {axis: list(map(format_q, interval)) for axis, interval in pair.axes.items()},
        "reference_response_enclosure": list(map(format_q, reference_band)),
        "surrogate_response_enclosure": list(map(format_q, _bounds(surrogate, pair.axes, depth, budget))),
        "signed_reference_minus_surrogate_enclosure": list(map(format_q, discrepancy)),
        "empirical_model_adequacy_established": False,
    }
    magnitude = format_q(max(map(abs, discrepancy)))
    if pair.subdivision_depth is not None:
        result.update(format="scicert-spacetime-polynomial-surrogate-witness-result/1",
                      bound_method="exact-rational-tensor-bernstein-dyadic-convex-hull/v1",
                      absolute_discrepancy_upper_bound=magnitude,
                      subdivision_depth=depth)
    else:
        result["maximum_absolute_discrepancy"] = magnitude
    return reference_band, result
