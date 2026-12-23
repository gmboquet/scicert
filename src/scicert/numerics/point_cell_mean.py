"""Enclose the difference between a point value and a uniform cell mean."""

from fractions import Fraction

from ..core.errors import require

Interval = tuple[Fraction, Fraction]


def _ordered(bounds: Interval) -> bool:
    return (type(bounds) is tuple and len(bounds) == 2
            and all(type(q) is Fraction for q in bounds) and bounds[0] <= bounds[1])


def _weighted_gradient_extrema(
    length: Fraction, position: Interval, left: Fraction, right: Fraction,
) -> Interval:
    locations = [*position]
    if left != right:
        stationary = -right * length / (left - right)
        if position[0] < stationary < position[1]:
            locations.append(stationary)
    amounts = [(left * a ** 2 - right * (length - a) ** 2) / (2 * length) for a in locations]
    return min(amounts), max(amounts)


def point_minus_cell_mean(length: Fraction, position: Interval, left: Interval, right: Interval) -> Interval:
    """Bound f(a) minus its mean on [0,length] from bounds on f' to each side.

    The scalar field is continuous across the point. The derivative bounds must hold to the indicated sides of the actual point,
    for every admitted position. The point coordinate is common to both sides.
    """
    require(type(length) is Fraction and length > 0 and all(map(_ordered, (position, left, right)))
            and 0 <= position[0] <= position[1] <= length, "POINT_CELL_MEAN_SUPPORT")
    lower, _ = _weighted_gradient_extrema(length, position, left[0], right[1])
    _, upper = _weighted_gradient_extrema(length, position, left[1], right[0])
    return lower, upper
