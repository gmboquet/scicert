"""Affine pieces bounding a triangular density under bounded response error."""
from fractions import Fraction

from ..core.errors import require


ZERO = Fraction(0)


def pieces(form, measured, width, radius, side, budget):
    """Return each density form with the closed half-planes on which it applies.

    A response within radius of f can be as far as |f-measured|+radius
    from the reading, or as near as max(0, |f-measured|-radius).
    Omitted regions have zero density. For nonconstant f, adjacent pieces
    share only a boundary line and can be integrated separately by area.
    """
    require(width > 0 and radius >= 0 and side in ("lower", "upper"), "TRIANGULAR_ENVELOPE")
    c, a, b = form
    residual = budget.fraction(c - measured)
    end = budget.fraction(width - radius if side == "lower" else width + radius)
    if end <= 0:
        return []
    denominator = budget.fraction(width * width)
    if not a and not b:
        # This includes a response coincident with a branch boundary everywhere.
        numerator = min(width, max(ZERO, budget.fraction(end - abs(residual))))
        density = budget.fraction(numerator / denominator)
        return [((density, ZERO, ZERO), ())] if density else []

    start = radius if side == "upper" else ZERO
    result = []
    if start:
        plateau = (budget.fraction(width / denominator), ZERO, ZERO)
        result.append((plateau, ((budget.fraction(start - residual), -a, -b),
                                 (budget.fraction(start + residual), a, b))))
    for d, x, y in ((residual, a, b), (-residual, -a, -b)):
        # start <= signed residual <= end on this sloping branch.
        left = (budget.fraction(d - start), x, y)
        right = (budget.fraction(end - d), -x, -y)
        density = tuple(budget.fraction(coefficient / denominator) for coefficient in right)
        result.append((density, (left, right)))
    return result
