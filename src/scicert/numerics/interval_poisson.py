"""Exact flux majorants for affine diffusion and load on the normalized interval."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .rational import format_q, rational


FORMAT = "scicert-interval-poisson-flux-certificate/1"
REQUEST = "scicert-interval-poisson-flux-request/1"
PROFILE = "interval-poisson-flux-p1/v1"

_MODEL_FIELDS = {"coordinate_system", "nodes", "diffusion", "load"}
_CASE_FIELDS = {"format", "model", "candidate_nodal_values"}


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == names, code)


def _vector(values, size, budget, code):
    require(type(values) is list and len(values) == size, code)
    bits = min(256, budget.limits.input_integer_bits)
    return tuple(budget.fraction(rational(value, bits)) for value in values)


def _square_integral(coefficients, width, budget):
    square_integral = Fraction()
    moments = [budget.fraction(width ** order / order) for order in range(1, 6)]
    for i, left in enumerate(coefficients):
        for j, right in enumerate(coefficients):
            term = budget.fraction(left * right * moments[i + j])
            square_integral = budget.fraction(square_integral + term)
    return square_integral


def verify_interval_poisson(source, *, requested_claim, budget=None):
    """Check the flux witness for the separately selected weak Poisson problem.

    Each cell uses t = x - x_left. Flux continuity and -q' = f give the
    weak equilibrium identity on H^1_0(0,1). If u is the weak solution,
    the squared energy error of v is bounded by the integral of
    (q - a*v')**2 / alpha for any checked lower bound alpha on a.
    """
    budget = budget or Budget()
    require(type(source) is bytes and type(requested_claim) is bytes,
            "INTERVAL_POISSON_ORIGINAL_BYTES")
    packet = decode(source, budget.limits)
    request = decode(requested_claim, budget.limits)
    _fields(packet, _CASE_FIELDS | {"flux"}, "INTERVAL_POISSON_SOURCE")
    _fields(request, _CASE_FIELDS | {"coercivity_lower", "energy_radius"}, "INTERVAL_POISSON_REQUEST")
    require(packet["format"] == FORMAT and request["format"] == REQUEST, "INTERVAL_POISSON_FORMAT")
    for name in ("model", "candidate_nodal_values"):
        require(canonical(packet[name], budget.limits) == canonical(request[name], budget.limits),
                "INTERVAL_POISSON_REQUEST_BINDING", path=name)

    model = packet["model"]
    _fields(model, _MODEL_FIELDS, "INTERVAL_POISSON_MODEL")
    require(model["coordinate_system"] == "normalized-interval/v1", "INTERVAL_POISSON_COORDINATE")
    require(type(model["nodes"]) is list and 2 <= len(model["nodes"]) <= 129, "INTERVAL_POISSON_MESH")
    node_count = len(model["nodes"])
    nodes = _vector(model["nodes"], node_count, budget, "INTERVAL_POISSON_MESH")
    require(nodes[0] == 0 and nodes[-1] == 1 and all(left < right for left, right in zip(nodes, nodes[1:])),
            "INTERVAL_POISSON_MESH")
    candidate = _vector(packet["candidate_nodal_values"], node_count, budget, "INTERVAL_POISSON_CANDIDATE")
    require(candidate[0] == candidate[-1] == 0, "INTERVAL_POISSON_DIRICHLET")

    alpha, radius = _vector([request["coercivity_lower"], request["energy_radius"]], 2, budget,
                            "INTERVAL_POISSON_BOUND")
    require(alpha > 0, "INTERVAL_POISSON_COERCIVITY")
    require(radius >= 0, "INTERVAL_POISSON_ENERGY_RADIUS")
    cell_inputs = (model["diffusion"], model["load"], packet["flux"])
    require(all(type(rows) is list and len(rows) == node_count - 1 for rows in cell_inputs),
            "INTERVAL_POISSON_CELL_COUNT")

    cell_bounds = []
    total = Fraction()
    previous_right = None
    for cell, (diffusion, load, flux) in enumerate(zip(*cell_inputs, strict=True)):
        a0, a1 = _vector(diffusion, 2, budget, "INTERVAL_POISSON_DIFFUSION")
        f0, f1 = _vector(load, 2, budget, "INTERVAL_POISSON_LOAD")
        q0, q1, q2 = _vector(flux, 3, budget, "INTERVAL_POISSON_FLUX")
        width = budget.fraction(nodes[cell + 1] - nodes[cell])
        require(min(a0, budget.fraction(a0 + a1 * width)) >= alpha,
                "INTERVAL_POISSON_COERCIVITY", path=f"diffusion[{cell}]")
        require((f0, f1) == (-q1, budget.fraction(-2 * q2)),
                "INTERVAL_POISSON_FLUX_EQUILIBRIUM", path=f"flux[{cell}]")
        require(previous_right is None or previous_right == q0,
                "INTERVAL_POISSON_FLUX_TRACE", path=f"flux[{cell}]")
        previous_right = budget.fraction(q0 + width * (q1 + width * q2))

        slope = budget.fraction((candidate[cell + 1] - candidate[cell]) / width)
        residual = (budget.fraction(q0 - a0 * slope), budget.fraction(q1 - a1 * slope), q2)
        bound = budget.fraction(_square_integral(residual, width, budget) / alpha)
        total = budget.fraction(total + bound)
        cell_bounds.append(format_q(bound))

    require(total <= budget.fraction(radius * radius), "INTERVAL_POISSON_ENERGY_RADIUS")
    return {
        "status": "EXACT_INTERVAL_FLUX_MAJORANT_CHECKED",
        "source_sha256": raw_digest(source),
        "request_sha256": raw_digest(requested_claim),
        "energy_norm": "diffusion-weighted-gradient-l2/v1",
        "boundary_condition": "homogeneous-dirichlet",
        "coercivity_lower": format_q(alpha),
        "requested_energy_radius": format_q(radius),
        "squared_energy_upper_bound": format_q(total),
        "cell_squared_energy_upper_bounds": cell_bounds,
        "quadrature_error": "0/1",
        "kernel_checked": False,
        "continuum_error_established": False,
    }
