"""Exact support for sampled profiles and fitted linear predictions."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.errors import require


def _exact(x, work):
    require(type(x) in (int, Fraction), "OBSERVATION_EXACT_INPUT")
    q = Fraction(x)
    require(max(abs(q.numerator).bit_length(), q.denominator.bit_length())
            <= work.limits.input_integer_bits, "OBSERVATION_INPUT_BITS")
    return work.fraction(q)


def _sum(terms, work):
    total = Fraction()
    for term in terms:
        total = work.fraction(total + work.fraction(term))
    return total


def integrate_linear_profile(points, left, right, *, budget=None):
    """Integrate a piecewise linear profile between two in-support stations."""
    work = budget or Budget()
    require(type(points) in (tuple, list) and len(points) >= 2, "PROFILE_POINTS")
    left, right = _exact(left, work), _exact(right, work)
    require(left < right, "PROFILE_SUPPORT")
    total = Fraction()
    for i, point in enumerate(points):
        require(type(point) in (tuple, list) and len(point) == 2, "PROFILE_POINT")
        x, y = (_exact(q, work) for q in point)
        if i == 0:
            require(x <= left, "PROFILE_SUPPORT")
        else:
            require(x0 < x, "PROFILE_ORDER")
            lo, hi = max(left, x0), min(right, x)
            if lo < hi:
                # Midpoint quadrature is exact on each clipped linear segment.
                t = work.fraction(((lo + hi) / 2 - x0) / (x - x0))
                height = work.fraction(y0 + work.fraction((y - y0) * t))
                total = work.fraction(total + work.fraction((hi - lo) * height))
        x0, y0 = x, y
    require(right <= x0, "PROFILE_SUPPORT")
    return total


def linear_trend_weights(training_times, prediction_times, *, budget=None):
    """Weights on the training observations for OLS with slope and intercept."""
    work = budget or Budget()
    times = tuple(_exact(x, work) for x in training_times)
    require(len(times) >= 2, "TREND_DESIGN")
    average = work.fraction(_sum(times, work) / len(times))
    centered = tuple(work.fraction(x - average) for x in times)
    spread = _sum((x * x for x in centered), work)
    require(spread > 0, "TREND_DESIGN")
    intercept = Fraction(1, len(times))
    rows = []
    for time in prediction_times:
        slope = work.fraction((_exact(time, work) - average) / spread)
        rows.append(tuple(work.fraction(intercept + work.fraction(slope * x)) for x in centered))
    return tuple(rows)


def fitted_mae_support(differences, weights, training_radii, observation_radii,
                       forecast_radius, *, budget=None):
    """Bound mean absolute error with shared training and local errors.

    Returns (interval, witness). The witness is (signed mean weights, signs)
    when no error changes sign inside the box. Otherwise the interval is a
    conservative outer bound and the witness is None.
    """
    work = budget or Budget()
    train, observed, errors = (tuple(_exact(x, work) for x in values)
                               for values in (training_radii, observation_radii, differences))
    forecast = _exact(forecast_radius, work)
    n = len(errors)
    require(n and train and len(weights) == len(observed) == n, "MAE_SUPPORT_SHAPE")
    require(min(*train, *observed, forecast) >= 0, "MAE_SUPPORT_RADIUS")

    def radius(row):
        return _sum((abs(w) * r for w, r in zip(row, train, strict=True)), work)

    signs, bounds, rows = [], [], []
    for difference, row, actual in zip(errors, weights, observed, strict=True):
        require(len(row) == len(train), "MAE_SUPPORT_SHAPE")
        row = tuple(_exact(w, work) for w in row)
        rows.append(row)
        r = work.fraction(radius(row) + actual + forecast)
        signs.append(1 if difference >= r else -1 if difference <= -r else 0)
        bounds.append((max(Fraction(), abs(difference) - r), abs(difference) + r))
    if not all(signs):
        return tuple(work.fraction(_sum(side, work) / n) for side in zip(*bounds)), None
    # Combine coefficients before taking absolute values. A training error
    # that cancels across two forecasts must not widen their mean loss.
    mean_weights = tuple(work.fraction(_sum((s * w for s, w in zip(signs, col)), work) / n)
                         for col in zip(*rows))
    center = work.fraction(_sum(map(abs, errors), work) / n)
    r = work.fraction(radius(mean_weights) + _sum(observed, work) / n + forecast)
    return (work.fraction(center - r), work.fraction(center + r)), (mean_weights, tuple(signs))
