"""Finite-volume backward Euler, with one shared flux and a measured solve residual."""

from fractions import Fraction as Q

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read


class Unavailable(Exception):
    pass


def _size(values):
    if any(max(x.numerator.bit_length(), x.denominator.bit_length()) > 4096 for x in values):
        raise Unavailable("OPEN_COLUMN_ARITHMETIC")
    return values


def _norm(values):
    return sum(map(abs, values), Q(0))


def _operator(level, external, h):
    n = len(level["cells"])
    volume = [read(c["volume_m3"]) for c in level["cells"]]
    # B = I - hL. Store the positive incoming coefficients of -B.
    diagonal = [Q(1)] * n
    incoming = [{} for _ in range(n)]
    force = [Q(0)] * n
    for face in level["shared_fluxes"]:
        i, j = face["cells"]
        a, b = map(read, face["coefficients_si"])
        incoming[j][i] = h*a/volume[i]
        incoming[i][j] = -h*b/volume[j]
        diagonal[i] += incoming[j][i]
        diagonal[j] += incoming[i][j]
    outgoing = [Q(0)] * n
    for i, cell in enumerate(level["cells"]):
        for j, q in incoming[i].items():
            if q < 0:
                raise Unavailable("OPEN_OFF_DIAGONAL_SIGN")
            outgoing[j] += q
        for term in cell["amount_rhs"]:
            if "port" in term:
                force[i] += read(term["coefficient"]) * external[term["port"]]
    if any(d-q != 1 for d, q in zip(diagonal, outgoing, strict=True)):
        raise Unavailable("OPEN_COLUMN_DOMINANCE")
    # ||B z||_1 >= sum_j (B_jj - sum_{i!=j}|B_ij|) |z_j| = ||z||_1.
    contraction = max(q/d for d, q in zip(diagonal, outgoing, strict=True))
    stamp = {"diagonal": list(map(wire, diagonal)),
             "incoming": [[[j, wire(q)] for j, q in row.items()] for row in incoming],
             "forcing_si": list(map(wire, force)), "column_gap": "1/1", "inverse_l1_upper": "1/1",
             "jacobi_weighted_l1_ratio": wire(contraction)}

    def off(z, i):
        return sum((q*z[j] for j, q in incoming[i].items()), Q(0))

    def apply(z):
        return _size([d*z[i]-off(z, i) for i, d in enumerate(diagonal)])

    def iterate(z, rhs):
        return _size([(rhs[i]+off(z, i))/d for i, d in enumerate(diagonal)])

    return force, apply, iterate, stamp


def _minus(a, b):
    return [x-y for x, y in zip(a, b, strict=True)]


def solve(level, x0, external, resolution, duration, space_time):
    """Charge every sweep and retain endpoint arithmetic. No field data enter the solver."""
    n, sweeps, bits = (resolution[k] for k in ("steps", "sweeps", "fraction_bits"))
    h, scale = duration / n, 2**bits
    force, apply, iterate, stability = _operator(level, external, h)
    state = x0
    trace = []
    iteration = rounding = Q(0)
    for step in range(1, n+1):
        rhs = _size([x+h*f for x, f in zip(state, force, strict=True)])
        trial = state
        for _ in range(sweeps):
            exact = iterate(trial, rhs)
            trial = [Q(round(y*scale), scale) for y in exact]
        # Decompose the actual algebraic residual. Earlier quantization affects
        # the starting iterate, so it is included in the unfinished solve.
        algebraic = _minus(apply(exact), rhs)
        arithmetic = apply(_minus(trial, exact))
        residual = _minus(apply(trial), rhs)
        if _minus(residual, arithmetic) != algebraic:
            raise Unavailable("OPEN_RESIDUAL_IDENTITY")
        iteration += _norm(algebraic)
        rounding += _norm(arithmetic)
        trace.append({"step": step, "mass_defect_si": wire(sum(residual, Q(0))),
                      "residual_l1_si": wire(_norm(residual)), "solve_si": wire(_norm(algebraic)),
                      "final_round_si": wire(_norm(arithmetic)),
                      "state": digest(list(map(wire, trial)))})
        if min(trial) < 0:
            raise Unavailable("REJECT_NEGATIVE_INVENTORY")
        state = trial
    spatial, temporal = space_time
    radius = None if None in space_time else spatial + temporal + iteration + rounding
    return state, {"stability": stability, "trace": trace, "time_step_s": wire(h),
                   "initial_projection_si": "0/1",
                   "spatial_si": None if spatial is None else wire(spatial),
                   "temporal_si": None if temporal is None else wire(temporal),
                   "unfinished_solve_si": wire(iteration), "last_rounding_si": wire(rounding),
                   "total_radius_si": None if radius is None else wire(radius)}


def steady_error(level, x0, external, duration):
    """Apply the stencil to the exact, time-invariant projected field."""
    force, apply, _, _ = _operator(level, external, duration)
    return _norm(_minus(apply(x0), [x+duration*f for x, f in zip(x0, force, strict=True)]))
