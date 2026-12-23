"""Exact rational operations on ordered convex polygons in two coordinates."""
from fractions import Fraction
from math import factorial

from ..core.errors import require


ZERO = Fraction(0)
ONE = Fraction(1)


def value(form, point, budget):
    """Evaluate constant + a*x + b*y at the given point."""
    constant, a, b = form
    x, y = point
    partial = budget.fraction(constant + budget.fraction(a * x))
    return budget.fraction(partial + budget.fraction(b * y))


def clip(poly, form, budget):
    """Intersect an ordered convex polygon with the closed half-plane form >= 0."""
    if not poly:
        return []
    previous = poly[-1]
    left = value(form, previous, budget)
    result = []
    for current in poly:
        right = value(form, current, budget)
        if left < 0 < right or right < 0 < left:
            t = budget.fraction(left / budget.fraction(left - right))
            intersection = tuple(budget.fraction(p + budget.fraction(t * budget.fraction(q - p)))
                                 for p, q in zip(previous, current, strict=True))
            result.append(intersection)
        if right >= 0:
            result.append(tuple(current))
        previous, left = current, right
    return list(dict.fromkeys(result))


def _triangle_moment(factors_at_vertices, budget):
    # In barycentric coordinates an affine factor is the sum of its three
    # vertex values times lambda_i. Expand their product in that basis.
    polynomial = {(0, 0): ONE}
    scale = ONE
    degree = 0
    for values in factors_at_vertices:
        if values[0] == values[1] == values[2]:
            scale = budget.fraction(scale * values[0])
            if scale == 0:
                return ZERO
            continue
        degree += 1
        require((degree + 1) * (degree + 2) // 2 <= budget.limits.nodes,
                "RESOURCE_LIMIT", "Triangle moment coefficients")
        product = {}
        for (i, j), coefficient in polynomial.items():
            for powers, weight in zip(((i + 1, j), (i, j + 1), (i, j)), values, strict=True):
                if weight:
                    term = budget.fraction(coefficient * weight)
                    product[powers] = budget.fraction(product.get(powers, ZERO) + term)
        polynomial = product
    denominator = factorial(degree + 2)
    result = ZERO
    for (i, j), coefficient in polynomial.items():
        k = degree - i - j
        moment = Fraction(factorial(i) * factorial(j) * factorial(k), denominator)
        result = budget.fraction(result + budget.fraction(coefficient * moment))
    return budget.fraction(scale * result)


def integral(poly, factors, budget):
    """Integrate the product of affine forms against planar area.

    Fan triangles have disjoint interiors. Each barycentric monomial with
    exponents i,j,k integrates to |det| * i! j! k! / (i+j+k+2)!.
    The empty product measures area, including zero on lower-dimensional cells.
    """
    require(3 * len(factors) <= budget.limits.nodes, "RESOURCE_LIMIT", "Triangle factor values")
    if len(poly) < 3:
        return ZERO
    base = poly[0]
    initial = [value(form, base, budget) for form in factors]
    previous = [value(form, poly[1], budget) for form in factors]
    dx, dy = (budget.fraction(q - p) for p, q in zip(base, poly[1], strict=True))
    total = ZERO
    for vertex in poly[2:]:
        ux, uy = (budget.fraction(q - p) for p, q in zip(base, vertex, strict=True))
        determinant = budget.fraction(budget.fraction(dx * uy) - budget.fraction(dy * ux))
        current = [value(form, vertex, budget) for form in factors]
        if determinant:
            weights = zip(initial, previous, current, strict=True)
            moment = _triangle_moment(weights, budget)
            total = budget.fraction(total + budget.fraction(abs(determinant) * moment))
        previous = current
        dx, dy = ux, uy
    return total
