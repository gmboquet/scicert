"""Exact carrier/load interval cones, including the zero-carrier state."""

from dataclasses import dataclass
from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require
from .conservative_cut import _band

Interval = tuple[Fraction, Fraction]
ZERO = Fraction(0)


@dataclass(frozen=True)
class CarrierCone:
    carrier: Interval
    loads: tuple[Interval, ...]
    ratios: tuple[Interval, ...]


@dataclass(frozen=True)
class ClippedCarrierLoads:
    carrier: Interval
    loads: tuple[Interval, ...]


def _nonnegative(value, budget):
    require(type(value) in (int, Fraction) and value >= 0, "CARRIER_CONE_BOUND")
    return budget.fraction(Fraction(value))


def _ratio(lo, hi, low_carrier, high_carrier, cap, budget):
    if high_carrier == 0:
        return ZERO, ZERO
    if lo < 0:
        lower = -cap if low_carrier == 0 else max(-cap, budget.fraction(lo / low_carrier))
    else:
        lower = budget.fraction(lo / high_carrier)
    if hi > 0:
        upper = cap if low_carrier == 0 else min(cap, budget.fraction(hi / low_carrier))
    else:
        upper = budget.fraction(hi / high_carrier)
    return lower, upper


def project_carrier_cone(carrier, loads, caps, *, budget=None):
    """Project box bounds intersected with |load_i| <= cap_i * carrier.

    Use zero ratios at exact vacuum. The projections are exact for the
    stated cone and independent box. All ratios share the same actual
    carrier, which can make combinations of their endpoints infeasible.
    """
    work = budget or Budget()
    low, high = _band(carrier, work)
    require(low >= 0 and len(loads) == len(caps) and len(loads) <= work.limits.objects, "CARRIER_CONE_DOMAIN")
    capped = []
    for band, limit in zip(loads, caps, strict=True):
        lo, hi = _band(band, work)
        cap = _nonnegative(limit, work)
        least_load = max(ZERO, lo, -hi)
        require(cap > 0 or least_load == 0, "CARRIER_CONE_EMPTY")
        if least_load:
            low = max(low, work.fraction(least_load / cap))
        extent = work.fraction(cap * high)
        capped.append((max(lo, -extent), min(hi, extent), cap))
    require(low <= high, "CARRIER_CONE_EMPTY")
    return CarrierCone((low, high), tuple((lo, hi) for lo, hi, _ in capped),
                       tuple(_ratio(lo, hi, low, high, cap, work) for lo, hi, cap in capped))


def clip_carrier_loads(carrier, loads, offset, *, caps=None, budget=None):
    """Enclose removal of an exact nonnegative offset and proportional loads.

    For opening carrier h and signed load p, retain max(0, h - offset)
    and p times the same fraction of h. At h = 0 the physical load and
    the clipped load are zero. Optional caps require |p_i| <= caps_i * h
    on the opening state. All output bounds share the same opening carrier.
    """
    work = budget or Budget()
    removed = _nonnegative(offset, work)
    require(type(loads) in (list, tuple) and len(loads) <= work.limits.objects
            and (caps is None or type(caps) in (list, tuple)), "CARRIER_CONE_DOMAIN")
    if caps is None:
        low, high = _band(carrier, work)
        require(low >= 0, "CARRIER_CONE_DOMAIN")
        bounds = tuple(_band(load, work) for load in loads)
    else:
        opening = project_carrier_cone(carrier, loads, caps, budget=work)
        low, high = opening.carrier
        bounds = opening.loads

    dry = (ZERO, ZERO)
    if high == 0:
        require(all(lo <= 0 <= hi for lo, hi in bounds), "CARRIER_CONE_EMPTY")
        return ClippedCarrierLoads(dry, (dry,) * len(bounds))
    if removed == 0:
        return ClippedCarrierLoads((low, high), bounds)

    retained = tuple(max(ZERO, work.fraction(value - removed)) for value in (low, high))
    if retained[1] == 0:
        return ClippedCarrierLoads(retained, (dry,) * len(bounds))

    fraction_low = work.fraction(retained[0] / low) if retained[0] > 0 else ZERO
    fraction_high = work.fraction(retained[1] / high)
    clipped = tuple(
        (work.fraction(lo * (fraction_high if lo < 0 else fraction_low)),
         work.fraction(hi * (fraction_high if hi > 0 else fraction_low)))
        for lo, hi in bounds
    )
    return ClippedCarrierLoads(retained, clipped)


def mixture_ratio_cap(retained_ratio, arriving_ratio, retained_fraction, local_load_gain,
                      absolute_load, closing_carrier_lower, *, opening_carrier_upper=None, budget=None):
    """Bound a signed load divided by its updated nonnegative carrier.

    The retained carrier is at least retained_fraction times the opening
    carrier, and the local load gain is per unit opening carrier. All
    arriving carrier is nonnegative and has the stated ratio bound.
    A certified finite opening upper and strictly positive closing
    lower bound also fund the local load through the complete closing
    carrier, including when the retained fraction is zero.

    An independent absolute load needs a strictly positive lower bound
    on the total closing carrier. The result presupposes additivity of
    the retained and arriving carrier and no unaccounted load terms.
    """
    work = budget or Budget()
    retained, arriving, fraction, local, absolute, closing = (
        _nonnegative(value, work) for value in
        (retained_ratio, arriving_ratio, retained_fraction, local_load_gain, absolute_load, closing_carrier_lower)
    )
    opening = None if opening_carrier_upper is None else _nonnegative(opening_carrier_upper, work)
    funded_by_closing = local > 0 and opening is not None and closing > 0
    require(fraction <= 1 and (fraction > 0 or local == 0 or funded_by_closing),
            "CARRIER_CONE_UNFUNDED_LOCAL_LOAD")
    require(closing > 0 or absolute == 0, "CARRIER_CONE_UNFUNDED_ABSOLUTE_LOAD")

    caps = []
    if fraction > 0 or local == 0:
        retained_gain = work.fraction(local / fraction) if local else ZERO
        caps.append(max(retained + retained_gain, arriving))
    if funded_by_closing:
        local_absolute = work.fraction(local * opening)
        closing_gain = work.fraction(local_absolute / closing)
        caps.append(work.fraction(max(retained, arriving) + closing_gain))

    absolute_gain = work.fraction(absolute / closing) if absolute else ZERO
    return work.fraction(min(caps) + absolute_gain)
