"""Exact comparison bounds for digitized observations, fluxes and classifications.

Callers supply the physical assumptions, units, measurement provenance and
decision thresholds. Use integers or fractions to avoid premature rounding.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction

Scalar = int | Fraction


def _exact(value: Scalar) -> Fraction:
    if type(value) not in (int, Fraction):
        raise TypeError("Expected an integer or Fraction")
    return Fraction(value)


def _count(value: int) -> int:
    if type(value) is not int or value < 0:
        raise ValueError("Expected a nonnegative integer count")
    return value


@dataclass(frozen=True)
class TraceBounds:
    """Lower bounds on a signed rise and a second difference at equal times."""

    ordinates: tuple[int, int, int, int]
    rise_px: int
    curvature_px: int
    rise: Fraction
    curvature: Fraction

    @property
    def minimum_error(self) -> Fraction:
        """Lower bound on the largest pointwise error of a fixed-head response.

        For H - p_i = (H - p_0) * r**i with 0 <= r <= 1, either
        the rise or the second difference is nonpositive. An error at
        most e per reading changes these by at most 2e and 4e.
        """
        return max(Fraction(0), min(self.rise / 2, self.curvature / 4))


def trace_bounds(
    strokes: Iterable[Sequence[int]], *, direction: int, allowance: Scalar,
    units_per_pixel: Scalar,
) -> TraceBounds:
    """Bound signed changes for three equally spaced closed pixel intervals.

    Sign the pixel axis before taking extrema. The four ordinates are the
    first minimum and maximum, middle maximum and last minimum. The pixel
    bounds precede the additional per-reading allowance. The scaled bounds
    include that allowance and use a common positive linear scale.
    """
    if type(direction) is not int or direction not in (-1, 1):
        raise ValueError("Pixel direction must be +1 or -1")
    padding, scale = _exact(allowance), _exact(units_per_pixel)
    if padding < 0 or scale <= 0:
        raise ValueError("Expected a nonnegative allowance and positive scale")
    signed = []
    for lo, hi in strokes:
        if type(lo) is not int or type(hi) is not int or lo > hi:
            raise ValueError("Expected a closed interval of integer pixels")
        signed.append((lo, hi) if direction == 1 else (-hi, -lo))
    if len(signed) != 3:
        raise ValueError("Expected three equally spaced strokes")
    (first_lo, first_hi), (_, middle_hi), (last_lo, _) = signed
    rise = last_lo - first_hi
    curve = first_lo + last_lo - 2 * middle_hi
    return TraceBounds(
        (first_lo, first_hi, middle_hi, last_lo), rise, curve,
        (rise - 2 * padding) * scale, (curve - 4 * padding) * scale,
    )


def cut_conductance_upper(
    cuts: Iterable[Sequence[int]], *, high: Scalar, low: Scalar,
) -> Fraction:
    """Trial upper bound from successive interfaces of a two-material network.

    Each triple counts high/high, mixed and low/low faces. A mixed face has
    equal half-lengths in each material. Equipotential planes place faces
    in parallel and planes in series. All crossings must be accounted for,
    with no edges bypassing a plane. An insulating cut gives zero.
    """
    h, l = _exact(high), _exact(low)
    if not (h > 0 and 0 <= l <= h):
        raise ValueError("Expected positive high and 0 <= low <= high")
    mixed = 2 * h * l / (h + l)
    resistance = Fraction(0)
    insulated = False
    for hh, hl, ll in cuts:
        conductance = _count(hh) * h + _count(hl) * mixed + _count(ll) * l
        if hh + hl + ll == 0:
            raise ValueError("Each cut needs at least one face")
        if conductance == 0:
            insulated = True
        else:
            resistance += 1 / conductance
    if insulated:
        return Fraction(0)
    if resistance == 0:
        raise ValueError("Expected at least one interface")
    return 1 / resistance


def layered_anisotropy(layers: Iterable[Sequence[Scalar]]) -> Fraction:
    """Effective parallel to normal permeability ratio for continuous layers.

    Each row gives thickness fraction, parallel permeability and normal
    permeability. Common gradients along layers give an arithmetic mean.
    Common flux through layers gives a harmonic mean.
    """
    thickness = parallel = resistance = Fraction(0)
    for weight, along, across in layers:
        w, kx, kz = _exact(weight), _exact(along), _exact(across)
        if w < 0 or kx <= 0 or kz <= 0:
            raise ValueError("Expected nonnegative thickness and positive permeabilities")
        thickness += w
        parallel += w * kx
        resistance += w / kz
    if thickness != 1:
        raise ValueError("Thickness fractions must sum to one")
    return parallel * resistance


def minimum_disagreements(total: int, predicted: int, observed: int) -> int:
    """Fewest mismatched labels given positive counts on the same population."""
    if max(_count(predicted), _count(observed)) > _count(total):
        raise ValueError("A class count exceeds the common population")
    return abs(predicted - observed)


def linear_gap_lower(
    x_upper: Scalar, measured_lower: Scalar, *, slope: Scalar, intercept: Scalar,
) -> Fraction:
    """Signed lower bound on observation minus a nondecreasing affine envelope."""
    a, b = _exact(slope), _exact(intercept)
    if a < 0:
        raise ValueError("An upper bound on x requires a nonnegative slope")
    return _exact(measured_lower) - (a * _exact(x_upper) + b)


def balance_error(
    inputs: Iterable[Scalar], outputs: Iterable[Scalar], *, accumulation: Scalar = 0,
) -> Fraction:
    """Absolute net input minus accumulation, all in consistent units."""
    incoming = tuple(_exact(v) for v in inputs)
    outgoing = tuple(_exact(v) for v in outputs)
    if not incoming and not outgoing:
        raise ValueError("Expected at least one explicit balance term")
    return abs(sum(incoming) - sum(outgoing) - _exact(accumulation))
