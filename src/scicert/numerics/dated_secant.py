"""Exact secant extrapolation for a future point or a uniform time average."""

from fractions import Fraction as Q

from scicert.core.errors import require


def enclosure(early, latest, target, *, down, up):
    """Two bounded point readings and signed curvature bounds on the whole interval.

    The high coefficient multiplies the newer sample. The older coefficient
    is negative. Both endpoint errors include the shared extrapolation term.
    """
    a, x0, x1 = early
    b, y0, y1 = latest
    left, right = target
    require(all(type(v) in (Q, int) for v in (*early, *latest, *target, down, up))
            and a < b <= left <= right and 0 <= down and 0 <= up and x0 <= x1 and y0 <= y1,
            "DATED_SECANT_SUPPORT")
    gap = b-a
    elapsed = Q(left+right, 2)-b
    factor = elapsed/gap
    weight = (elapsed * (elapsed + gap) + Q((right-left)**2, 12)) / 2
    nominal = (y0 + (y0-x1)*factor, y1 + (y1-x0)*factor)
    return {"from_latest_s": elapsed, "multiplier": factor, "curvature_weight_s2": weight,
            "linear": nominal, "enclosed": (nominal[0]-down*weight, nominal[1]+up*weight)}
