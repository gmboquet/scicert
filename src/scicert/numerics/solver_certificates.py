"""A posteriori exact-rational solver enclosures.

The certificate binds the complete original operator, right-hand side and
candidate.  A small residual or a producer convergence flag is not enough:
stability is checked independently and every declared error channel must carry
an explicit bound or remain visibly unresolved.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from importlib.resources import files
from functools import lru_cache
import json
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .csr import CSR
from .rational import format_q, rational
from .inverse_certificates import ApproximateInverseBound, verify_approximate_inverse
from .ieee import verify_ieee_enclosure


IEEE_UPPER_WITNESS = "finite-ieee-enclosure/v1"
IEEE_MAGNITUDE_WITNESS = "finite-ieee-residual-magnitudes/v1"
IEEE_WITNESSES = frozenset({IEEE_UPPER_WITNESS, IEEE_MAGNITUDE_WITNESS})


@lru_cache(maxsize=1)
def contract() -> dict[str, Any]:
    return json.loads(files("scicert.spec").joinpath("solver-certificates.json").read_text())


def _fields(value: Any, names: set[str]) -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, "SOLVER_CERTIFICATE_FIELDS")
    return value


def _vector(value: Any, size: int, code: str, budget: Budget) -> list[Fraction]:
    require(type(value) is list and len(value) == size, code)
    return [budget.fraction(rational(entry, budget.limits.input_integer_bits)) for entry in value]


def _identity(value: Any) -> dict[str, str]:
    value = _fields(value, {"kind", "digest"})
    require(type(value["kind"]) is str and bool(value["kind"]), "PRECONDITIONER_IDENTITY")
    require(type(value["digest"]) is str and bool(value["digest"]), "PRECONDITIONER_IDENTITY")
    return value


@dataclass(frozen=True)
class SolverResult:
    residual_squared: Fraction
    algebraic_radius: Fraction
    coordinate_enclosures: tuple[tuple[Fraction, Fraction], ...]
    qoi_enclosure: tuple[Fraction, Fraction] | None
    unresolved_channels: tuple[str, ...]
    total_error: Fraction | None
    status: str
    resource_use: dict[str, int]
    error_norm: str
    inverse_evidence: ApproximateInverseBound | None
    arithmetic: dict[str, Any]

    def as_dict(self) -> dict[str, Any]:
        def point(value: Fraction) -> str:
            return format_q(value)

        result = {
            "residual_squared": point(self.residual_squared),
            "algebraic_radius": point(self.algebraic_radius),
            "coordinate_enclosures": [
                {"lower": point(lower), "upper": point(upper)}
                for lower, upper in self.coordinate_enclosures
            ],
            "qoi_enclosure": None if self.qoi_enclosure is None else {
                "lower": point(self.qoi_enclosure[0]),
                "upper": point(self.qoi_enclosure[1]),
            },
            "unresolved_channels": list(self.unresolved_channels),
            "total_error": None if self.total_error is None else point(self.total_error),
            "status": self.status,
            "resource_use": self.resource_use,
            "error_norm": self.error_norm,
            "mathematical_scope": "exact-original-discrete-linear-system",
            "physical_error_channel_bounds_established": False,
            "physical_total_error_scope": "conditional-on-separate-error-channel-evidence-and-target-transport",
            "inverse_evidence": None if self.inverse_evidence is None else self.inverse_evidence.as_dict(),
        }
        # Preserve the exact-rational result schema consumed by frozen evidence.
        # Only the additive finite-IEEE profile exposes its checked witness here.
        if self.arithmetic["outward_rounding"] != "not-required":
            result["arithmetic"] = self.arithmetic
        return result


def verify_certificate(value: Any, *, budget: Budget | None = None) -> SolverResult:
    """Verify a certificate and return a bound only when no channel is open."""
    contract_value = contract()
    value = _fields(value, {
        "format", "operator", "rhs", "candidate", "stability", "residual",
        "arithmetic", "preconditioner", "error_channels", "qoi", "resource_bounds",
    })
    require(value["format"] == contract_value["format"], "SOLVER_CERTIFICATE_FORMAT")
    arithmetic = value["arithmetic"]
    require(type(arithmetic) is dict, "SOLVER_CERTIFICATE_FIELDS")
    rounding = arithmetic.get("outward_rounding")
    require(type(rounding) is str, "ARITHMETIC_MODEL")
    arithmetic_fields = {"model", "outward_rounding"}
    if rounding in IEEE_WITNESSES:
        arithmetic_fields.add("residual_upper_enclosure")
    if rounding == IEEE_MAGNITUDE_WITNESS:
        arithmetic_fields.add("residual_magnitude_enclosures")
    _fields(arithmetic, arithmetic_fields)
    require(arithmetic["model"] == "exact-rational/v1" and
            rounding in IEEE_WITNESSES | {"not-required"}, "ARITHMETIC_MODEL")
    operator = _fields(value["operator"], {"kind", "n", "rows", "columns", "values"})
    require(operator["kind"] == "csr/v1", "OPERATOR_KIND")
    require(type(operator["n"]) is int and 0 < operator["n"] <= 100000, "OPERATOR_DIMENSION")
    require(type(operator["values"]) is list and len(operator["values"]) <= 2000000, "OPERATOR_NNZ")
    matrix = CSR(operator["n"], operator["rows"], operator["columns"], operator["values"], budget)
    def q(entry):
        return matrix.budget.fraction(rational(entry, matrix.budget.limits.input_integer_bits))
    rhs = _vector(value["rhs"], matrix.n, "RHS_IDENTITY", matrix.budget)
    candidate = _vector(value["candidate"], matrix.n, "CANDIDATE_IDENTITY", matrix.budget)
    if value["preconditioner"] is not None:
        _identity(value["preconditioner"])

    stability = value['stability']
    require(type(stability) is dict and stability.get('model') in contract_value['stability_models'], 'STABILITY_MODEL')
    approximate = stability['model'] == 'verified-approximate-inverse/v1'
    stability = _fields(stability, {'model', 'operator', 'inverse', 'contraction'} if approximate else {'model', 'lower', 'operator'})
    require(stability["operator"] == "original", "FOREIGN_STABILITY_OPERATOR")
    inverse_bound, inverse_nonzeros = None, 0
    if approximate:
        inverse = _fields(stability['inverse'], {'kind', 'n', 'rows', 'columns', 'values'})
        require(inverse['kind'] == 'csr/v1', 'INVERSE_OPERATOR_KIND')
        require(type(inverse['n']) is int and inverse['n'] == matrix.n, 'INVERSE_OPERATOR_DIMENSION')
        require(type(inverse['values']) is list and len(inverse['values']) <= 2000000, 'INVERSE_OPERATOR_NNZ')
        inverse = CSR(inverse['n'], inverse['rows'], inverse['columns'], inverse['values'], matrix.budget)
        inverse_bound = verify_approximate_inverse(matrix, inverse, rhs, candidate,
                                                  q(stability['contraction']), budget=matrix.budget)
        inverse_nonzeros = len(inverse.values)
        radius = inverse_bound.radius
    else:
        stable = matrix.stability(q(stability['lower']))

    residual = _fields(value["residual"], {"norm", "upper"})
    require(residual["norm"] in contract_value["residual_norms"], "RESIDUAL_NORM")
    upper = q(residual["upper"])
    require(upper >= 0, "RESIDUAL_BOUND")
    applied = matrix.apply(candidate)
    magnitudes = None
    if rounding == IEEE_MAGNITUDE_WITNESS:
        magnitudes = arithmetic["residual_magnitude_enclosures"]
        require(type(magnitudes) is list and len(magnitudes) == matrix.n, "RESIDUAL_MAGNITUDE_COUNT")
    residual_squared = Fraction(0)
    magnitude_squared = Fraction(0)
    checked_magnitudes = []
    for index, (expected, actual) in enumerate(zip(rhs, applied, strict=True)):
        residual_value = expected - actual
        residual_squared = matrix.budget.fraction(residual_squared + residual_value ** 2)
        if magnitudes is not None:
            checked = verify_ieee_enclosure(abs(residual_value), magnitudes[index], require_finite=True)
            lower, endpoint = checked.lower.value, checked.upper.value
            require(lower <= abs(residual_value) <= endpoint, "IEEE_RESIDUAL_MAGNITUDE_ENCLOSURE")
            magnitude_squared = matrix.budget.fraction(magnitude_squared + endpoint ** 2)
            checked_magnitudes.append(checked.as_dict())
    require(residual_squared <= upper ** 2, "RESIDUAL_WITNESS")
    arithmetic_result = dict(arithmetic)
    if rounding in IEEE_WITNESSES:
        checked_ieee = verify_ieee_enclosure(
            upper, arithmetic["residual_upper_enclosure"], require_finite=True)
        matrix.budget.tick()
        arithmetic_result["residual_upper_enclosure"] = checked_ieee.as_dict()
        if magnitudes is not None:
            require(all(row["format"] == checked_ieee.format for row in checked_magnitudes),
                    "RESIDUAL_MAGNITUDE_FORMAT")
            require(magnitude_squared <= matrix.budget.fraction(upper ** 2), "RESIDUAL_MAGNITUDE_WITNESS")
            arithmetic_result["residual_magnitude_enclosures"] = checked_magnitudes
            arithmetic_result["residual_magnitude_squared_upper"] = format_q(magnitude_squared)
            arithmetic_result["scope"] = "finite IEEE bounds for the original discrete residual magnitudes and norm"
        else:
            arithmetic_result["scope"] = "checked finite-IEEE encoding of the exact rational residual bound only"
    else:
        arithmetic_result["scope"] = "exact rational arithmetic only"
    # Squaring a larger rational bound only makes the reported enclosure wider.
    if not approximate:
        radius = matrix.budget.fraction(upper / stable)

    channels = value["error_channels"]
    require(type(channels) is dict and set(channels) == set(contract_value["error_channels"]), "ERROR_CHANNEL_COVERAGE")
    extra_error = Fraction(0)
    unresolved = []
    for name in contract_value["error_channels"]:
        channel = _fields(channels[name], {"status", "bound", "basis"})
        require(type(channel["basis"]) is str and bool(channel["basis"]), "ERROR_CHANNEL_BASIS")
        require(channel["status"] in {"bound", "unresolved"}, "ERROR_CHANNEL_STATUS")
        if channel["status"] == "unresolved":
            require(channel["bound"] is None, "UNRESOLVED_CHANNEL_BOUND")
            unresolved.append(name)
        else:
            bound = q(channel["bound"])
            require(bound >= 0, "ERROR_CHANNEL_BOUND")
            if bound == 0:
                require(channel["basis"] != "omitted", "ZERO_ERROR_PROOF")
            extra_error = matrix.budget.fraction(extra_error + bound)
    total = None if unresolved else matrix.budget.fraction(radius + extra_error)
    enclosure_radius = radius if total is None else total
    enclosures = tuple((entry - enclosure_radius, entry + enclosure_radius) for entry in candidate)

    qoi_enclosure = None
    if value["qoi"] is not None:
        qoi = _fields(value["qoi"], {"offset", "weights"})
        offset = q(qoi["offset"])
        weights = _vector(qoi["weights"], matrix.n, "QOI_IDENTITY", matrix.budget)
        center = matrix.budget.fraction(offset + sum((w * x for w, x in zip(weights, candidate)), Fraction(0)))
        qoi_radius = matrix.budget.fraction(sum((abs(w) * enclosure_radius for w in weights), Fraction(0)))
        qoi_enclosure = (center - qoi_radius, center + qoi_radius)

    limits = _fields(value["resource_bounds"], {"max_dimension", "max_nonzeros", "max_arithmetic_bits"})
    require(all(type(limits[key]) is int and limits[key] > 0 for key in limits), "RESOURCE_BOUNDS")
    require(matrix.n <= limits["max_dimension"] and len(matrix.values) + inverse_nonzeros <= limits["max_nonzeros"], "RESOURCE_BOUND_EXCEEDED")
    require(limits["max_arithmetic_bits"] <= matrix.budget.limits.arithmetic_bits, "ARITHMETIC_RESOURCE_BOUND")
    require(matrix.budget.arithmetic_peak_bits <= limits['max_arithmetic_bits'], 'ARITHMETIC_RESOURCE_BOUND')
    resource_use = {"dimension": matrix.n, "nonzeros": len(matrix.values),
                    "verification_steps": matrix.budget.steps,
                    "checked_rational_peak_bits": matrix.budget.arithmetic_peak_bits}
    if approximate:
        resource_use.update(inverse_nonzeros=inverse_nonzeros,
                            total_nonzeros=len(matrix.values)+inverse_nonzeros)
    result = SolverResult(
        residual_squared, radius, enclosures, qoi_enclosure, tuple(unresolved), total,
        "OPEN" if unresolved else "BOUND_VERIFIED",
        resource_use,
        'infinity/v1' if approximate else 'euclidean/v1', inverse_bound,
        arithmetic_result,
    )
    return result
