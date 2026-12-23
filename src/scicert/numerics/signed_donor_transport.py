"""Project a conserved signed amount with direction-dependent donor state."""

from fractions import Fraction

from ..core.budget import Budget
from .conservative_cut import _band

ZERO = Fraction(0)


def signed_donor_transport(amount, positive_donor, negative_donor, *, budget=None):
    """Return exact marginal bounds for amount times its donor coefficient.

    Positive amounts use the positive donor band. Negative amounts use the
    negative donor band. Zero transports nothing on either branch. The bands
    enclose quantities on the same support. The projection is exact for the
    declared independent intervals on each sign branch.
    """
    work = budget or Budget()
    lo, hi = _band(amount, work)
    positive = _band(positive_donor, work)
    negative = _band(negative_donor, work)
    products = []
    if lo <= 0:
        products.extend(work.fraction(q * v) for q in (lo, min(hi, ZERO)) for v in negative)
    if hi >= 0:
        products.extend(work.fraction(q * v) for q in (max(lo, ZERO), hi) for v in positive)
    return min(products), max(products)
