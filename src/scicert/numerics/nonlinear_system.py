"""Root enclosures for independently selected finite polynomial systems."""

from fractions import Fraction
from math import prod

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _digest, _fields, _polynomial_components
from .rational import format_q, rational


SYSTEM = "scicert-finite-polynomial-system/1"
REQUEST = "scicert-nonlinear-system-request/1"
PACKET = "scicert-nonlinear-system-witness/1"
RESULT = "scicert-nonlinear-system-result/1"


def _number(raw, budget):
    return budget.fraction(rational(raw, budget.limits.input_integer_bits))


def _vector(raw, dimension, budget):
    require(type(raw) is list and len(raw) == dimension, "NONLINEAR_SYSTEM_DIMENSION")
    return [_number(value, budget) for value in raw]


def _scaled_norm(vector, radii, budget):
    return max(budget.fraction(abs(value) / radius) for value, radius in zip(vector, radii, strict=True))


def _row_norm(row, radii, radius, budget):
    total = Fraction(0)
    for coefficient, scale in zip(row, radii, strict=True):
        total = budget.fraction(total + abs(coefficient) * scale)
    return budget.fraction(total / radius)


def _contraction_rows(equations, preconditioner, box, radii, degree, budget):
    maximum_powers = [
        [budget.fraction(max(abs(lo), abs(hi)) ** k) for k in range(degree + 1)]
        for lo, hi in box
    ]
    rows = []
    dimension = len(box)
    for i, row in enumerate(preconditioner):
        # Combine the polynomial for x_i - (P F)_i before taking absolute
        # values so the linear terms cancelled by P do not inflate the bound.
        terms = {tuple(int(i == j) for j in range(dimension)): Fraction(1)}
        for coefficient, equation in zip(row, equations, strict=True):
            if coefficient == 0:
                continue
            for exponents, value in equation.items():
                terms[exponents] = budget.fraction(terms.get(exponents, 0) - coefficient * value)
        derivative_bounds = [Fraction(0)] * dimension
        for exponents, coefficient in terms.items():
            if coefficient == 0:
                continue
            for j, order in enumerate(exponents):
                if order == 0:
                    continue
                bound = abs(coefficient) * order * prod(
                    maximum_powers[k][power - (j == k)] for k, power in enumerate(exponents)
                )
                derivative_bounds[j] = budget.fraction(derivative_bounds[j] + bound)
        rows.append(_row_norm(derivative_bounds, radii, radii[i], budget))
    return rows


def _correction(equations, preconditioner, point, degree, budget):
    powers = [[budget.fraction(value ** k) for k in range(degree + 1)] for value in point]
    residual = []
    for equation in equations:
        current = Fraction(0)
        for exponents, coefficient in equation.items():
            monomial = coefficient * prod(powers[i][power] for i, power in enumerate(exponents))
            current = budget.fraction(current + monomial)
        residual.append(current)
    correction = []
    for row in preconditioner:
        current = Fraction(0)
        for weight, value in zip(row, residual, strict=True):
            current = budget.fraction(current + weight * value)
        correction.append(current)
    return residual, correction


def _wire(vector):
    return [format_q(value) for value in vector]


def verify_nonlinear_system(request_raw: bytes, packet_raw: bytes, system_raw: bytes, *,
                            adopted_digest: str, limits: Limits | None = None) -> dict:
    """Check a preconditioned contraction and its root bound on the adopted box."""
    budget = Budget(limits)
    limits = budget.limits
    require(all(type(raw) is bytes for raw in (request_raw, packet_raw, system_raw)), "BYTE_INPUT_REQUIRED")
    require(len(request_raw) + len(packet_raw) + len(system_raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "NONLINEAR_SYSTEM_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {
        "format", "system_digest", "box", "initial_iterate",
        "maximum_contraction", "maximum_inverse_bound", "maximum_scaled_error",
    }, "NONLINEAR_SYSTEM_REQUEST")
    packet = _fields(decode(packet_raw, limits), {
        "format", "request_digest", "candidate", "preconditioner", "bounds",
    }, "NONLINEAR_SYSTEM_PACKET")
    require(request["format"] == REQUEST and packet["format"] == PACKET, "NONLINEAR_SYSTEM_FORMAT")
    require(packet["request_digest"] == adopted_digest, "NONLINEAR_SYSTEM_REQUEST_BINDING")
    _digest(request["system_digest"], "NONLINEAR_SYSTEM_DIGEST")
    require(raw_digest(system_raw) == request["system_digest"], "NONLINEAR_SYSTEM_ORIGINAL_PIN")
    system = _fields(decode(system_raw, limits), {"format", "variables", "equations"}, "NONLINEAR_SYSTEM_MODEL")
    require(system["format"] == SYSTEM, "NONLINEAR_SYSTEM_FORMAT")
    variables = system["variables"]
    require(type(variables) is list and 1 <= len(variables) <= 8, "NONLINEAR_SYSTEM_DIMENSION")
    require(all(type(name) is str and name for name in variables)
            and len(set(variables)) == len(variables), "NONLINEAR_SYSTEM_VARIABLES")
    dimension = len(variables)
    equations, degree = _polynomial_components(system["equations"], dimension,
                                               input_integer_bits=limits.input_integer_bits)
    max_gain = _number(request["maximum_contraction"], budget)
    max_inverse = _number(request["maximum_inverse_bound"], budget)
    max_error = _number(request["maximum_scaled_error"], budget)
    require(0 <= max_gain < 1 and max_inverse > 0 and max_error >= 0, "NONLINEAR_SYSTEM_LIMITS")

    box = request["box"]
    require(type(box) is list and len(box) == dimension, "NONLINEAR_SYSTEM_DIMENSION")
    box = [_vector(interval, 2, budget) for interval in box]
    require(all(lo < hi for lo, hi in box), "NONLINEAR_SYSTEM_DOMAIN")
    center = [budget.fraction((lo + hi) / 2) for lo, hi in box]
    radii = [budget.fraction((hi - lo) / 2) for lo, hi in box]
    initial = _vector(request["initial_iterate"], dimension, budget)
    candidate = _vector(packet["candidate"], dimension, budget)
    require(all(lo <= value <= hi for value, (lo, hi) in zip(initial, box, strict=True)),
            "NONLINEAR_SYSTEM_INITIAL_DOMAIN")
    require(all(lo <= value <= hi for value, (lo, hi) in zip(candidate, box, strict=True)),
            "NONLINEAR_SYSTEM_CANDIDATE_DOMAIN")
    matrix = packet["preconditioner"]
    require(type(matrix) is list and len(matrix) == dimension, "NONLINEAR_SYSTEM_DIMENSION")
    matrix = [_vector(row, dimension, budget) for row in matrix]

    rows = _contraction_rows(equations, matrix, box, radii, max(1, degree), budget)
    gain = max(rows)
    require(gain <= max_gain, "NONLINEAR_SYSTEM_CONTRACTION")
    slack = budget.fraction(1 - gain)
    _, center_correction = _correction(equations, matrix, center, degree, budget)
    center_defect = _scaled_norm(center_correction, radii, budget)
    require(budget.fraction(center_defect + gain) <= 1, "NONLINEAR_SYSTEM_BOX_INVARIANCE")

    # A gain below one makes P DF invertible on the box by the Neumann
    # bound. Its square factors are invertible, so the fixed point is a root.
    matrix_norm = max(_row_norm(row, radii, radius, budget) for row, radius in zip(matrix, radii, strict=True))
    inverse_bound = budget.fraction(matrix_norm / slack)
    require(inverse_bound <= max_inverse, "NONLINEAR_SYSTEM_INVERSE_BOUND")
    initial_residual, initial_correction = _correction(equations, matrix, initial, degree, budget)
    residual, correction = _correction(equations, matrix, candidate, degree, budget)
    correction_norm = _scaled_norm(correction, radii, budget)
    initial_error = budget.fraction(_scaled_norm(initial_correction, radii, budget) / slack)
    error = budget.fraction(correction_norm / slack)
    require(error <= max_error, "NONLINEAR_SYSTEM_ACCURACY")
    bounds = {
        "contraction": format_q(gain),
        "box_center_defect": format_q(center_defect),
        "inverse_jacobian_bound": format_q(inverse_bound),
        "scaled_residual": format_q(_scaled_norm(residual, radii, budget)),
        "scaled_correction": format_q(correction_norm),
        "initial_scaled_error": format_q(initial_error),
        "candidate_scaled_error": format_q(error),
    }
    require(canonical(packet["bounds"], limits) == canonical(bounds, limits), "NONLINEAR_SYSTEM_REPORT_MISMATCH")
    enclosure = []
    for value, radius, (lo, hi) in zip(candidate, radii, box, strict=True):
        allowance = budget.fraction(error * radius)
        enclosure.append(_wire([budget.fraction(max(lo, value - allowance)),
                                budget.fraction(min(hi, value + allowance))]))
    return {
        "format": RESULT, "status": "HOST_ROOT_ENCLOSURE",
        "request_digest": adopted_digest, "system_digest": request["system_digest"],
        "packet_digest": raw_digest(packet_raw), "variables": variables, "box": request["box"],
        "norm": {"kind": "box_scaled_supremum", "radii": _wire(radii)},
        "initial_iterate": _wire(initial), "candidate": _wire(candidate), "preconditioner": packet["preconditioner"],
        "center": _wire(center), "center_correction": _wire(center_correction),
        "initial_residual": _wire(initial_residual), "initial_correction": _wire(initial_correction),
        "candidate_residual": _wire(residual), "candidate_correction": _wire(correction),
        "contraction_row_bounds": _wire(rows), "preconditioner_norm": format_q(matrix_norm),
        "bounds": bounds, "root_enclosure": enclosure,
        "selected_limits": {key: request[key] for key in (
            "maximum_contraction", "maximum_inverse_bound", "maximum_scaled_error",
        )},
        "scope": "one real root in the selected closed box",
        "native_kernel_checked": False,
        "solver_iteration_trace_checked": False,
        "physical_qualification_established": False,
    }
