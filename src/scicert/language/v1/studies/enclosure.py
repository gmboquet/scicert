"""Outward rational bounds for a time step of a smooth rational differential system."""
from dataclasses import dataclass
from fractions import Fraction as Q

from .balance import bounded


class Unresolved(ArithmeticError):
    """The requested box does not yet justify a numerical conclusion."""


def _round(x, direction):
    """Widen arithmetic results only. Domains and proposed witnesses stay exact."""
    if x.denominator.bit_length() <= 192:
        return x
    places = 96 + max(0, x.denominator.bit_length() - x.numerator.bit_length())
    scale = 1 << min(places, 3072)
    return Q(direction * ((direction * x * scale) // 1), scale)


def _outward(lo, hi):
    return Interval(_round(lo, 1), _round(hi, -1))


@dataclass(frozen=True, slots=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("Reversed interval")
        bounded(self.lo)
        bounded(self.hi)

    def __add__(self, other):
        return _outward(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        values = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return _outward(min(values), max(values))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise Unresolved("A denominator interval contains zero")
        return self * Interval(Q(1) / other.hi, Q(1) / other.lo)

    def __pow__(self, n):
        if n < 0:
            return point(1) / (self ** -n)
        ends = self.lo ** n, self.hi ** n
        lower = 0 if n and n % 2 == 0 and self.lo <= 0 <= self.hi else min(ends)
        return _outward(Q(lower), max(ends))

    def inside(self, other):
        return other.lo <= self.lo and self.hi <= other.hi

    def intersect(self, other):
        return Interval(max(self.lo, other.lo), min(self.hi, other.hi))

    @property
    def radius(self):
        return (self.hi - self.lo) / 2

    @property
    def mid(self):
        return (self.lo + self.hi) / 2


def point(x):
    return Interval(Q(x), Q(x))


@dataclass(frozen=True, slots=True)
class Jet:
    """An interval value and its total time derivative along the solution."""
    value: Interval
    rate: Interval

    def __add__(self, other):
        return Jet(self.value + other.value, self.rate + other.rate)

    def __neg__(self):
        return Jet(-self.value, -self.rate)

    def __sub__(self, other):
        return self + -other

    def __mul__(self, other):
        return Jet(self.value * other.value, self.value * other.rate + self.rate * other.value)

    def __truediv__(self, other):
        return Jet(self.value / other.value,
                   (self.rate * other.value - self.value * other.rate) / (other.value ** 2))

    def __pow__(self, n):
        return Jet(self.value ** n, point(n) * (self.value ** (n - 1)) * self.rate if n else point(0))


def advance(field, current, start, h, *, trace=None):
    """Enclose a whole step by a Picard inclusion and bound its endpoint twice.

    The model checks every denominator and moving face over the tube.
    On such a compact tube the rational field is smooth. The integral
    operator maps continuous functions in the tube into the same tube.
    Existence follows by compactness and uniqueness by local Lipschitz
    continuity. The chain rule bounds y'' over this whole step.
    """
    time, dt = Interval(start, start + h), Interval(Q(0), h)
    initial_rate = field(current, point(start))
    tube = current
    for _ in range(16):
        slopes = field(tube, time)
        image = {k: y + dt * slopes[k] for k, y in current.items()}
        if all(v.inside(tube[k]) for k, v in image.items()):
            break
        # Inflate the new enclosure before checking inclusion again.
        tube = {k: Interval(y.lo - y.radius / 4, y.hi + y.radius / 4) for k, y in image.items()}
    else:
        raise Unresolved("Step enclosure failed. Increase steps or split the parameter range")
    path = {k: Jet(y, slopes[k]) for k, y in tube.items()}
    derivatives = field(path, Jet(time, point(1)))
    result = {}
    for k, y in current.items():
        taylor = y + point(h) * initial_rate[k] + point(h*h/2) * derivatives[k].rate
        result[k] = taylor.intersect(y + point(h) * slopes[k])
        if trace is not None:
            trace.record(k, start, h, y, initial_rate[k], slopes[k], derivatives[k].rate, result[k])
    return result
