"""Exact outward area bounds for meridian/parallel rectangles."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor

from scicert.core.errors import require

from .circular_constants import _pi_enclosure
from .rational import format_q

_SCALE = 10**24
_pi = lru_cache(maxsize=1)(_pi_enclosure)


@dataclass(frozen=True, order=True)
class AngularRectangle:
    west: Fraction
    south: Fraction
    east: Fraction
    north: Fraction

    def __post_init__(self):
        require(0 <= self.west < self.east <= 360 and -90 <= self.south < self.north <= 90,
                "ANGULAR_RECTANGLE")

    def intersection(self, other):
        west, east = max(self.west, other.west), min(self.east, other.east)
        south, north = max(self.south, other.south), min(self.north, other.north)
        return AngularRectangle(west, south, east, north) if west < east and south < north else None

    def angular_measure(self):
        """An exact topology check for covers. This measure has no physical area units."""
        return (self.east - self.west) * (self.north - self.south)

    def wire(self):
        return [format_q(item) for item in (self.west, self.south, self.east, self.north)]


def _outward(lower, upper):
    return Fraction(floor(lower * _SCALE), _SCALE), Fraction(ceil(upper * _SCALE), _SCALE)


@lru_cache(maxsize=65536)
def _sin_degrees(degrees):
    if degrees < 0:
        lower, upper = _sin_degrees(-degrees)
        return -upper, -lower
    if degrees in (0, 90):
        return (Fraction(degrees, 90),) * 2
    pi_low, pi_high = _pi()
    x = degrees * pi_low / 180
    x_error = degrees * (pi_high - pi_low) / 180
    # Alternating sine terms decrease on the admitted argument range.
    # Sine is increasing before pi/2 and globally 1-Lipschitz.
    term, partial = x, x
    for k in range(1, 12):
        term *= -x * x / ((2 * k) * (2 * k + 1))
        partial += term
    previous = partial - term
    low, high = _outward(partial, previous + x_error)
    return max(Fraction(0), low), min(Fraction(1), high)


def _sine_magnitude_square(rectangle):
    closest = 0 if rectangle.south <= 0 <= rectangle.north else min(abs(rectangle.south), abs(rectangle.north))
    farthest = max(abs(rectangle.south), abs(rectangle.north))
    return _sin_degrees(closest)[0] ** 2, _sin_degrees(farthest)[1] ** 2


def area_bounds(rectangle, *, semi_major, semi_minor):
    """Enclose sphere or geodetic oblate ellipsoid area in square metres."""
    require(0 < semi_minor <= semi_major, "ANGULAR_SURFACE_AXES")
    pi_low, pi_high = _pi()
    south = _sin_degrees(rectangle.south)
    north = _sin_degrees(rectangle.north)
    width = (rectangle.east - rectangle.west) / 180
    unit_low = width * pi_low * max(Fraction(0), north[0] - south[1])
    unit_high = width * pi_high * (north[1] - south[0])
    # Geodetic ellipsoid area density divided by cos(phi) equals
    # b^2 / (1 - e^2 sin(phi)^2)^2. This also covers a sphere with e=0.
    eccentricity_squared = 1 - (semi_minor / semi_major) ** 2
    near, far = _sine_magnitude_square(rectangle) if eccentricity_squared else (0, 0)
    scale_low = semi_minor**2 / (1 - eccentricity_squared * near) ** 2
    scale_high = semi_minor**2 / (1 - eccentricity_squared * far) ** 2
    return _outward(unit_low * scale_low, unit_high * scale_high)


def angular_grid_overlaps(rectangle, *, columns, rows, budget):
    """Split the rectangle over an eastward center grid with clamped polar rows."""
    require(rows >= 2 and columns == 2 * (rows - 1), "ANGULAR_REGULAR_GRID")
    step = Fraction(360, columns)
    half = step / 2
    first_row = max(0, floor((90 - rectangle.north + half) / step))
    last_row = min(rows, ceil((90 - rectangle.south + half) / step))
    first_column = floor((rectangle.west + half) / step)
    last_column = ceil((rectangle.east + half) / step)
    for row in range(first_row, last_row):
        lat = 90 - row * step
        south, north = max(rectangle.south, lat - half), min(rectangle.north, lat + half)
        for column in range(first_column, last_column):
            budget.tick()
            lon = column * step
            west, east = max(rectangle.west, lon - half), min(rectangle.east, lon + half)
            if west < east and south < north:
                yield row * columns + column % columns, AngularRectangle(west, south, east, north)
