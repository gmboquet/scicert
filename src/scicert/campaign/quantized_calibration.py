"""Exact extrema of a linear spline for a rounded observation and a common bias."""
from bisect import bisect_right


def _value(xs, ys, x):
    i = min(bisect_right(xs,x)-1,len(xs)-2)
    if len(xs) == 1:
        return ys[0]
    return ys[i]+(x-xs[i])*(ys[i+1]-ys[i])/(xs[i+1]-xs[i])


def _range(xs, ys, x, radius):
    """All possible extrema occur at an endpoint or an enclosed spline knot."""
    left, right = x-radius, x+radius
    candidates = [(_value(xs,ys,left),left),(_value(xs,ys,right),right)]
    candidates.extend((y,k) for k,y in zip(xs,ys,strict=True) if left < k < right)
    return min(candidates), max(candidates)


def envelopes(xs, ys, lo, hi, radius):
    """Lower and upper responses at each bias, allowing a separate bounded rounding error.

    Between successive knot-entry and knot-exit events the only candidates are
    two moving endpoints (affine) and constant interior extrema. Splitting at
    their crossings gives both exact envelopes, including interior reversals.
    """
    if not radius:
        return xs,ys,ys
    boundaries = sorted({lo,hi,*(k+s for k in xs for s in (-radius,radius) if lo < k+s < hi)})
    points = set(boundaries)
    for a,b in zip(boundaries,boundaries[1:]):
        mid = (a+b)/2
        constants = [v for k,v in zip(xs,ys,strict=True) if mid-radius < k < mid+radius]
        lines = [(_value(xs,ys,a+s),_value(xs,ys,b+s)) for s in (-radius,radius)]
        if constants:
            lines.extend((v,v) for v in {min(constants),max(constants)})
        for i,(a1,b1) in enumerate(lines):
            for a2,b2 in lines[i+1:]:
                d0,d1 = a1-a2,b1-b2
                if (d0 < 0 < d1) or (d1 < 0 < d0):
                    points.add(a+(b-a)*d0/(d0-d1))
    ordered = sorted(points)
    ranges = [_range(xs,ys,x,radius) for x in ordered]
    return ordered,[pair[0][0] for pair in ranges],[pair[1][0] for pair in ranges]


def residual_witness(xs, ys, bias, radius, end):
    return _range(xs,ys,bias,radius)[0 if end == "lower" else 1][1]-bias
