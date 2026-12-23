"""Exact rational alternatives for a finite system A x <= b with unrestricted x."""
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


ZERO = Fraction(0)
ONE = Fraction(1)


def _vector(values, length, budget):
    require(isinstance(values, (list, tuple)) and len(values) == length, "AFFINE_VECTOR_SHAPE")
    for q in values:
        require(type(q) is Fraction, "AFFINE_RATIONAL")
        budget.fraction(q)


def _system(rows, dimension, budget):
    require(type(dimension) is int and dimension >= 0 and isinstance(rows, (list, tuple)), "AFFINE_SYSTEM")
    require((len(rows) + 1) * (dimension + 1) <= budget.limits.nodes, "RESOURCE_LIMIT", "Affine system size")
    for row in rows:
        require(isinstance(row, (list, tuple)) and len(row) == 2, "AFFINE_SYSTEM")
        coefficients, upper = row
        _vector(coefficients, dimension, budget)
        require(type(upper) is Fraction, "AFFINE_RATIONAL")
        budget.fraction(upper)


def _dot(left, right, budget):
    total = ZERO
    for a, b in zip(left, right, strict=True):
        if a and b:
            total = budget.fraction(total + budget.fraction(a * b))
        else:
            budget.tick()
    return total


def check(rows, dimension, result, *, budget=None):
    """Validate a primal point or a Farkas contradiction directly against the original rows."""
    budget = Budget() if budget is None else budget
    _system(rows, dimension, budget)
    require(type(result) is dict, "AFFINE_WITNESS")
    if result.keys() == {"point"}:
        point = result["point"]
        _vector(point, dimension, budget)
        for coefficients, upper in rows:
            require(_dot(coefficients, point, budget) <= upper, "AFFINE_POINT")
        return
    require(result.keys() == {"multipliers"}, "AFFINE_WITNESS")
    weights = result["multipliers"]
    _vector(weights, len(rows), budget)
    require(all(weight >= 0 for weight in weights), "AFFINE_MULTIPLIERS")
    active = [(weight, row) for weight, row in zip(weights, rows, strict=True) if weight]
    rhs = _dot((weight for weight, _ in active), (b for _, (_, b) in active), budget)
    require(rhs < 0, "AFFINE_MULTIPLIERS")
    for column in range(dimension):
        total = _dot((weight for weight, _ in active), (a[column] for _, (a, _) in active), budget)
        require(total == 0, "AFFINE_MULTIPLIERS")


def _pivot(matrix, rhs, basic, nonbasic, leaving, entering, budget):
    """Exchange one basic and one nonbasic variable in the exact simplex dictionary."""
    row = matrix[leaving]
    pivot = row[entering]
    rhs[leaving] = budget.fraction(rhs[leaving] / pivot)
    normalized = [budget.fraction(a / pivot) for a in row]
    normalized[entering] = budget.fraction(ONE / pivot)
    matrix[leaving] = normalized
    nonzero = [(j, a) for j, a in enumerate(normalized) if a and j != entering]
    for i, other in enumerate(matrix):
        budget.tick()
        if i == leaving or not other[entering]:
            continue
        factor = other[entering]
        rhs[i] = budget.fraction(rhs[i] - budget.fraction(factor * rhs[leaving]))
        for j, coefficient in nonzero:
            other[j] = budget.fraction(other[j] - budget.fraction(factor * coefficient))
        other[entering] = budget.fraction(-factor * normalized[entering])
    basic[leaving], nonbasic[entering] = nonbasic[entering], basic[leaving]


def _point(basic, rhs, dimension, budget):
    point = [ZERO] * dimension
    for i, variable in enumerate(basic):
        if variable < dimension:
            point[variable] = budget.fraction(point[variable] + rhs[i])
        elif variable < 2 * dimension:
            point[variable - dimension] = budget.fraction(point[variable - dimension] - rhs[i])
    return tuple(point)


def _phase_one(rows, dimension, budget):
    """Return a checked feasibility alternative and its exact final simplex dictionary."""
    _system(rows, dimension, budget)
    width = 2 * dimension
    require((len(rows) + 1) * (width + 1) <= budget.limits.nodes, "RESOURCE_LIMIT", "Affine simplex dictionary size")
    budget.tick((len(rows) + 1) * (width + 1))
    # Each equation reads basic[i] + sum(matrix[i,j] * nonbasic[j]) = rhs[i].
    matrix = [list(coefficients) + [-a for a in coefficients] for coefficients, _ in rows]
    rhs = [upper for _, upper in rows]
    basic = list(range(width, width + len(rows)))
    nonbasic = list(range(width))
    while True:
        budget.tick(len(rows) + 1)
        leaving = min((i for i, upper in enumerate(rhs) if upper < 0), key=basic.__getitem__, default=None)
        if leaving is None:
            result = {"point": _point(basic, rhs, dimension, budget)}
            break
        row = matrix[leaving]
        budget.tick(width + 1)
        entering = min((j for j, coefficient in enumerate(row) if coefficient < 0),
                       key=nonbasic.__getitem__, default=None)
        if entering is None:
            # All coefficients of this equation (including its basic variable) are
            # nonnegative, yet its RHS is negative. The coefficients on the original
            # slack columns give its exact nonnegative combination of original rows.
            weights = [ZERO] * len(rows)
            if basic[leaving] >= width:
                weights[basic[leaving] - width] = ONE
            for variable, coefficient in zip(nonbasic, row, strict=True):
                if variable >= width:
                    weights[variable - width] = coefficient
            result = {"multipliers": tuple(weights)}
            break
        _pivot(matrix, rhs, basic, nonbasic, leaving, entering, budget)
    check(rows, dimension, result, budget=budget)
    return result, (matrix, rhs, basic, nonbasic)


def solve(rows, dimension, *, budget=None):
    """Produce and check a feasible point or nonnegative multipliers proving infeasibility.

    Dual simplex starts with a zero objective and uses Bland's least-index rule
    for both pivot choices. Split coordinates let every dictionary variable be
    nonnegative. Slack columns encode the row multipliers of the original system.
    """
    result, _ = _phase_one(rows, dimension, budget or Budget())
    return result
