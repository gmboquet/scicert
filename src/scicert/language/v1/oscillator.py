"""Finite-horizon elastic peak response to a bounded acceleration history.

The state (omega^2 u, omega u') has acceleration units. In scaled time
its homogeneous flow and implicit midpoint update are nonexpansive in
Euclidean norm.
"""
from fractions import Fraction


def peak_response(samples, errors, dt, omega, damping, subdivisions, bits, *,
                  max_bits, tick, bounded, fail):
    if not samples or len(samples) != len(errors):
        fail("SHAPE_MISMATCH", "supply one error bound per acceleration interval")
    if dt <= 0 or omega <= 0 or damping < 0:
        fail("OSCILLATOR_DOMAIN", "positive interval and frequency and nonnegative damping required")
    if subdivisions < 1:
        fail("OSCILLATOR_DOMAIN", "supply at least one substep per interval")
    if bits < 0:
        fail("FUNCTION_PRECISION", "fractional bit count must be nonnegative")
    if bits + 2 > max_bits:
        fail("RESOURCE_LIMIT", "oscillator precision exceeds the arithmetic budget")
    scale = 1 << bits

    def round_up(x):
        scaled = bounded(x * scale)
        return bounded(Fraction(-(-scaled.numerator // scaled.denominator), scale))

    def nearest(x):
        return bounded(Fraction(round(bounded(x*scale)), scale))

    # (I - q A) z_mid = z_start + q b
    h = bounded(bounded(dt*omega) / subdivisions)
    q = bounded(h/2)
    drag = bounded(2*damping)
    diagonal = bounded(1+bounded(q*drag))
    determinant = bounded(diagonal+bounded(q*q))
    defect_factor = bounded(bounded(h**3)*bounded((1+drag)**2)/12)
    peak_factor = bounded(h*h/8)
    y = v = peak = defect = rounding = excursion = forcing = Fraction(0)
    lower = upper = numerical_lo = numerical_hi = Fraction(0)
    for sample, uncertainty in zip(samples, errors):
        tick()
        a = sample.reference_value
        noise = uncertainty.reference_value
        if noise < 0:
            fail("INVALID_INTERVAL", "acceleration error must be a nonnegative radius")
        impulse = bounded(q*a)
        for _ in range(subdivisions):
            tick()
            # The norm of the nominal time derivative cannot grow within
            # a constant-forcing step. Use the one-norm at the left end.
            speed = bounded(abs(v)+abs(bounded(y+bounded(drag*v)+a)))
            between = round_up(bounded(peak_factor*speed))
            excursion = max(excursion, between)
            defect = bounded(defect+round_up(bounded(defect_factor*speed)))
            forcing = bounded(forcing+round_up(bounded(h*noise)))
            rhs = bounded(v-impulse)
            mid_y = bounded(bounded(bounded(diagonal*y)+bounded(q*rhs))/determinant)
            mid_v = bounded(bounded(rhs-bounded(q*y))/determinant)
            end_y, end_v = bounded(2*mid_y-y), bounded(2*mid_v-v)
            previous = y
            y, v = nearest(end_y), nearest(end_v)
            error = bounded(abs(y-end_y)+abs(v-end_v))
            rounding = bounded(rounding+round_up(error))
            peak = max(peak, abs(y))
            endpoint = bounded(defect+rounding)
            roof = bounded(max(abs(previous), abs(y))+endpoint+between)
            numerical_lo = max(numerical_lo, bounded(abs(y)-endpoint))
            numerical_hi = max(numerical_hi, roof)
            lower = max(lower, bounded(abs(y)-endpoint-forcing))
            upper = max(upper, bounded(roof+forcing))
    return lower, upper, numerical_lo, numerical_hi, peak, defect, rounding, excursion, forcing
