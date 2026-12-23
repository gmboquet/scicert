"""Exact growth rate of a quadratic perspective along an affine update."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require

ZERO = Fraction(0)


def _number(value, work):
    require(type(value) in (int, Fraction), "AFFINE_PERSPECTIVE_RATIONAL")
    return work.fraction(Fraction(value))


def _square(values, work):
    return work.fraction(sum((work.fraction(value ** 2) for value in values), ZERO))


@dataclass(frozen=True)
class PerspectiveResidual:
    span: Fraction
    initial_carrier: Fraction
    carrier_rate: Fraction
    positive_quadratic: Fraction
    shear_square: Fraction
    opening_rate: Fraction

    def average_rate(self, elapsed, *, budget=None):
        """Return the change plus linear work divided by elapsed time.

        The zero-time value is the right directional rate, including
        kinetic energy acquired linearly on leaving exact vacuum.
        """
        work = budget or Budget()
        time = _number(elapsed, work)
        require(0 <= time <= self.span, "AFFINE_PERSPECTIVE_TIME")
        if time == 0:
            return self.opening_rate
        carrier = work.fraction(self.initial_carrier + time * self.carrier_rate)
        require(carrier > 0 or (carrier == 0 and self.shear_square == 0), "AFFINE_PERSPECTIVE_VACUUM")
        kinetic = work.fraction(self.shear_square / carrier) if self.shear_square else ZERO
        return work.fraction(self.opening_rate + time * work.fraction(self.positive_quadratic + kinetic) / 2)


def perspective_residual(opening_carrier, closing_carrier, opening_vector, closing_vector, span, *,
                         curvature, linear_coefficient=0, work_rate=0, budget=None):
    """Bind an exact perspective-energy budget to an affine conserved step.

    Energy is ||momentum||²/(2 carrier) + curvature*carrier²/2
    + linear_coefficient*carrier. At zero carrier only the zero vector
    is admissible. work_rate is a signed constant added to energy change
    per unit time. Nonnegative curvature and an admissible endpoint pair
    make the normalized residual nondecreasing throughout the segment.
    """
    work = budget or Budget()
    h, k, duration, gravity, linear, outward = (
        _number(value, work) for value in (opening_carrier, closing_carrier, span, curvature,
                                           linear_coefficient, work_rate))
    require(duration > 0 and min(h, k, gravity) >= 0, "AFFINE_PERSPECTIVE_DOMAIN")
    require(type(opening_vector) in (list, tuple) and type(closing_vector) in (list, tuple)
            and 0 < len(opening_vector) == len(closing_vector) <= work.limits.objects,
            "AFFINE_PERSPECTIVE_DIMENSION")
    p, q = (tuple(_number(value, work) for value in row) for row in (opening_vector, closing_vector))
    require((h > 0 or not any(p)) and (k > 0 or not any(q)), "AFFINE_PERSPECTIVE_VACUUM")
    dh = work.fraction((k - h) / duration)
    dp = tuple(work.fraction((b - a) / duration) for a, b in zip(p, q, strict=True))
    if h:
        velocity = tuple(work.fraction(value / h) for value in p)
        projected = work.fraction(sum((work.fraction(u * change) for u, change in zip(velocity, dp, strict=True)), ZERO))
        kinetic_rate = work.fraction(projected - _square(velocity, work) * dh / 2)
        shear = _square((work.fraction(change - u * dh) for u, change in zip(velocity, dp, strict=True)), work)
    else:
        kinetic_rate = work.fraction(_square(dp, work) / (2 * dh)) if dh else ZERO
        shear = ZERO
    rate = work.fraction(outward + kinetic_rate + (linear + gravity * h) * dh)
    quadratic = work.fraction(gravity * work.fraction(dh ** 2))
    return PerspectiveResidual(duration, h, dh, quadratic, shear, rate)
