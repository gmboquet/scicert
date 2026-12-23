"""Integrate pointwise probability bounds for a fresh triangular reading on a fitted likelihood polygon."""
from . import affine_polygon as polygon


def _extent(vertices, form, budget):
    values = [polygon.value(form, point, budget) for point in vertices]
    return min(values), max(values)


def _split(vertices, form, cut, budget):
    """A constant form at the cut contributes its whole polygon exactly once."""
    if not vertices:
        return (), ()
    low, high = _extent(vertices, form, budget)
    if high <= cut:
        return vertices, ()
    if low >= cut:
        return (), vertices
    c, a, b = form
    offset = budget.fraction(cut - c)
    return polygon.clip(vertices, (offset, -a, -b), budget), polygon.clip(vertices, (-offset, a, b), budget)


def _reading_mass(vertices, factors, center, interval, width, denominator, budget, mass=None):
    """Integrate H(center) times the product of the affine likelihood factors."""
    if not vertices:
        return polygon.ZERO
    low, high = _extent(vertices, center, budget)
    lo, hi = interval
    support_lo = budget.fraction(low - width)
    support_hi = budget.fraction(high + width)
    if hi <= support_lo or support_hi <= lo:
        return polygon.ZERO
    # A saturated CDF or a constant center can reuse the component mass.
    if mass is None and (support_hi <= hi or low == high):
        mass = polygon.integral(vertices, factors, budget)
    if lo <= support_lo and support_hi <= hi:
        return mass

    def hinge_square(cut):
        if cut <= low:
            return polygon.ZERO
        if low == high:
            gap = budget.fraction(cut - low)
            return budget.fraction(mass * budget.fraction(gap * gap))
        hinge = budget.fraction(cut - center[0]), -center[1], -center[2]
        region = vertices if high <= cut else polygon.clip(vertices, hinge, budget)
        return polygon.integral(region, (*factors, hinge, hinge), budget)

    def cdf_mass(threshold):
        if threshold <= support_lo:
            return polygon.ZERO
        if support_hi <= threshold:
            return mass
        # F_w(t) = ((t+w)_+² - 2 t_+² + (t-w)_+²) / (2 w²).
        left = hinge_square(budget.fraction(threshold + width))
        middle = hinge_square(threshold)
        right = hinge_square(budget.fraction(threshold - width))
        numerator = budget.fraction(budget.fraction(left - budget.fraction(2 * middle)) + right)
        return budget.fraction(numerator / denominator)

    return budget.fraction(cdf_mass(hi) - cdf_mass(lo))


def envelope_masses(vertices, factors, mass, nominal, radius, interval, width, budget):
    """Return integrals of min and max H(y) for y in nominal ± radius at each point.

    Each integral uses the same supplied fitted density. A caller integrating its
    complement subtracts the opposite extremum from that density's mass.
    """
    lo, hi = interval
    if not mass or lo == hi:
        return polygon.ZERO, polygon.ZERO
    denominator = budget.fraction(2 * budget.fraction(width * width))

    def integrate(region, center):
        known = mass if region is vertices else None
        return _reading_mass(region, factors, center, interval, width, denominator, budget, known)

    if not radius:
        exact = integrate(vertices, nominal)
        return exact, exact

    midpoint = budget.fraction(budget.fraction(lo + hi) / 2)
    c, a, b = nominal
    lower_center = budget.fraction(c - radius), a, b
    upper_center = budget.fraction(c + radius), a, b
    # The farthest endpoint from the midpoint gives the probability minimum.
    left, right = _split(vertices, nominal, midpoint, budget)
    lower = budget.fraction(integrate(left, lower_center) + integrate(right, upper_center))
    # The closest admissible center is the midpoint clipped into the uncertainty band.
    left, rest = _split(vertices, nominal, budget.fraction(midpoint - radius), budget)
    middle, right = _split(rest, nominal, budget.fraction(midpoint + radius), budget)
    upper = budget.fraction(integrate(left, upper_center) + integrate(right, lower_center))
    upper = budget.fraction(upper + integrate(middle, (midpoint, polygon.ZERO, polygon.ZERO)))
    return lower, upper
