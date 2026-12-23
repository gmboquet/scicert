"""Sharp target ranges on a rational polytope with attainable endpoints and dual bounds."""
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from . import affine_feasibility as affine


def _objective(rows, dimension, offset, coefficients, budget):
    affine._system(rows, dimension, budget)
    affine._vector(coefficients, dimension, budget)
    require(type(offset) is Fraction, "AFFINE_RATIONAL")
    budget.fraction(offset)


def check(rows, dimension, offset, coefficients, result, *, budget=None):
    """Independently verify both endpoint witnesses against the initial inequalities."""
    budget = budget or Budget()
    _objective(rows, dimension, offset, coefficients, budget)
    require(type(result) is dict and result.keys() == {"lower", "upper"}, "AFFINE_PROJECTION_CERTIFICATE")
    for name, sign in (("lower", -1), ("upper", 1)):
        endpoint = result[name]
        require(isinstance(endpoint, (list, tuple)) and len(endpoint) == 3, "AFFINE_PROJECTION_CERTIFICATE")
        value, point, weights = endpoint
        require(type(value) is Fraction, "AFFINE_RATIONAL")
        budget.fraction(value)
        affine.check(rows, dimension, {"point": point}, budget=budget)
        affine._vector(weights, len(rows), budget)
        require(all(w >= 0 for w in weights), "AFFINE_PROJECTION_MULTIPLIERS")
        require(value == budget.fraction(offset + affine._dot(point, coefficients, budget)), "AFFINE_PROJECTION_VALUE")
        for j, c in enumerate(coefficients):
            require(affine._dot(weights, (a[j] for a, _ in rows), budget) == sign * c, "AFFINE_PROJECTION_MULTIPLIERS")
        require(affine._dot(weights, (b for _, b in rows), budget) == sign * (value-offset),
                "AFFINE_PROJECTION_MULTIPLIERS")


def _maximum(dictionary, dimension, coefficients, budget):
    """Maximize c·x from a feasible basis; leave the final basis available for the other end."""
    matrix, rhs, basic, nonbasic = dictionary
    width = 2 * dimension

    def cost(variable):
        if variable < dimension:
            return coefficients[variable]
        return -coefficients[variable-dimension] if variable < width else affine.ZERO

    # z + reduced·nonbasic = value. Substitute basic = rhs - matrix·nonbasic
    # into the original objective. This adds one row, independent of how many
    # measurements constrain the model.
    reduced = [-cost(v) for v in nonbasic]
    value = affine.ZERO
    for i, v in enumerate(basic):
        c = cost(v)
        budget.tick()
        if c:
            value = budget.fraction(value + budget.fraction(c * rhs[i]))
            budget.tick(width)
            for j, a in enumerate(matrix[i]):
                if a:
                    reduced[j] = budget.fraction(reduced[j] + budget.fraction(c * a))
    matrix.append(reduced)
    rhs.append(value)
    try:
        while True:
            budget.tick(width + 1)
            entering = min((j for j, a in enumerate(reduced) if a < 0), key=nonbasic.__getitem__, default=None)
            if entering is None:
                break
            # Bland's primal rule breaks ratio ties on the original variable ID.
            budget.tick(len(basic))
            choices = ((budget.fraction(rhs[i] / matrix[i][entering]), v, i)
                       for i, v in enumerate(basic) if matrix[i][entering] > 0)
            best = min(choices, default=None)
            require(best is not None, "AFFINE_PROJECTION_NO_FINITE_OPTIMUM")
            affine._pivot(matrix, rhs, basic, nonbasic, best[2], entering, budget)
        # Reduced costs for original slacks are precisely the nonnegative dual
        # weights at the optimum; basic slacks have zero reduced cost.
        weights = [affine.ZERO] * len(basic)
        for v, a in zip(nonbasic, reduced, strict=True):
            if v >= width:
                weights[v-width] = a
        return affine._point(basic, rhs, dimension, budget), tuple(weights)
    finally:
        matrix.pop()
        rhs.pop()


def project_or_exclude(rows, dimension, offset, coefficients, *, budget=None):
    """Return sharp endpoint certificates or the checked contradiction on the original rows."""
    budget = budget or Budget()
    _objective(rows, dimension, offset, coefficients, budget)
    result = {}
    feasible, dictionary = affine._phase_one(rows, dimension, budget)
    if "multipliers" in feasible:
        return feasible
    if not any(coefficients):
        endpoint = (offset, feasible["point"], (affine.ZERO,) * len(rows))
        result = {"lower": endpoint, "upper": endpoint}
    else:
        for name, c in (("lower", tuple(-a for a in coefficients)), ("upper", coefficients)):
            point, weights = _maximum(dictionary, dimension, c, budget)
            result[name] = (budget.fraction(offset + affine._dot(point, coefficients, budget)), point, weights)
    check(rows, dimension, offset, coefficients, result, budget=budget)
    return result


def project(rows, dimension, offset, coefficients, *, budget=None):
    """Compute the entire scalar image of a nonempty polytope with a bounded objective."""
    result = project_or_exclude(rows, dimension, offset, coefficients, budget=budget)
    require("lower" in result, "AFFINE_PROJECTION_NO_FINITE_OPTIMUM")
    return result
