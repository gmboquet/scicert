"""Exact a-posteriori checks for one-way coupled thermoelastic weak systems.

The producer supplies all three approximate fields.  This module never uses a
producer convergence flag or exact-solution witness: it evaluates the original
thermal, interface and mechanical residuals and propagates their bounds through
independently checked stability and operator-norm witnesses.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..core.budget import Budget
from ..core.errors import require
from .csr import CSR
from .rational import format_q, rational


FORMAT = "scicert-thermoelastic-certificate/0.1"


def _fields(value: Any, names: set[str], code: str = "THERMOELASTIC_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _vector(value: Any, size: int, code: str) -> list[Fraction]:
    require(type(value) is list and len(value) == size, code)
    return [rational(entry) for entry in value]


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


@dataclass(frozen=True)
class DenseMatrix:
    """A bounded rectangular matrix with exact rational entries."""

    rows: int
    columns: int
    values: tuple[tuple[Fraction, ...], ...]
    budget: Budget

    @classmethod
    def parse(cls, value: Any, budget: Budget) -> "DenseMatrix":
        value = _fields(value, {"rows", "columns", "values"}, "RECTANGULAR_MATRIX_FIELDS")
        rows, columns = value["rows"], value["columns"]
        require(type(rows) is int and type(columns) is int and rows > 0 and columns > 0,
                "RECTANGULAR_MATRIX_SHAPE")
        require(type(value["values"]) is list and len(value["values"]) == rows,
                "RECTANGULAR_MATRIX_SHAPE")
        entries = []
        for row in value["values"]:
            budget.tick()
            require(type(row) is list and len(row) == columns, "RECTANGULAR_MATRIX_SHAPE")
            entries.append(tuple(rational(entry, budget.limits.input_integer_bits) for entry in row))
        return cls(rows, columns, tuple(entries), budget)

    def apply(self, vector: list[Fraction]) -> list[Fraction]:
        require(len(vector) == self.columns, "RECTANGULAR_MATRIX_OPERAND")
        result = []
        for row in self.values:
            total = Fraction(0)
            for coefficient, entry in zip(row, vector):
                total = self.budget.fraction(total + coefficient * entry)
            result.append(total)
        return result

    def check_norm(self, upper: Fraction) -> None:
        # ||A||_2 <= ||A||_F.  Squaring a larger nonnegative rational bound is
        # conservative and avoids trusting an approximate square root.
        require(upper >= 0, "OPERATOR_NORM_RANGE")
        squared = Fraction(0)
        for row in self.values:
            for entry in row:
                squared = self.budget.fraction(squared + entry ** 2)
        require(squared <= upper ** 2, "OPERATOR_NORM_WITNESS")


@dataclass(frozen=True)
class ThermoelasticResult:
    thermal_residual_squared: Fraction
    interface_residual_squared: Fraction
    mechanical_residual_squared: Fraction
    temperature_error: Fraction
    interface_error: Fraction
    displacement_error: Fraction
    temperature_enclosures: tuple[tuple[Fraction, Fraction], ...]
    interface_enclosures: tuple[tuple[Fraction, Fraction], ...]
    displacement_enclosures: tuple[tuple[Fraction, Fraction], ...]

    def as_dict(self) -> dict[str, Any]:
        def enclosures(values):
            return [{"lower": format_q(lower), "upper": format_q(upper)} for lower, upper in values]

        return {
            "status": "BOUND_VERIFIED",
            "model": "one-way-discrete-thermoelastic/v1",
            "thermal_residual_squared": format_q(self.thermal_residual_squared),
            "interface_residual_squared": format_q(self.interface_residual_squared),
            "mechanical_residual_squared": format_q(self.mechanical_residual_squared),
            "temperature_error": format_q(self.temperature_error),
            "interface_error": format_q(self.interface_error),
            "displacement_error": format_q(self.displacement_error),
            "temperature_enclosures": enclosures(self.temperature_enclosures),
            "interface_enclosures": enclosures(self.interface_enclosures),
            "displacement_enclosures": enclosures(self.displacement_enclosures),
            "continuum_error": "NOT_ESTABLISHED",
            "physical_validation": "NOT_ESTABLISHED",
        }


def _residual_squared(terms: list[Fraction], budget: Budget) -> Fraction:
    result = Fraction(0)
    for term in terms:
        result = budget.fraction(result + term ** 2)
    return result


def _enclosures(candidate: list[Fraction], radius: Fraction) -> tuple[tuple[Fraction, Fraction], ...]:
    return tuple((entry - radius, entry + radius) for entry in candidate)


def verify_thermoelastic(value: Any, *, budget: Budget | None = None) -> ThermoelasticResult:
    budget = budget or Budget()
    value = _fields(value, {
        "format", "thermal", "mechanical", "transfer", "thermal_load", "candidate",
        "stability", "norm_bounds", "residual_bounds",
    })
    require(value["format"] == FORMAT, "THERMOELASTIC_FORMAT")

    def square_block(name):
        block = _fields(value[name], {"operator", "rhs"}, "SQUARE_BLOCK_FIELDS")
        operator = _fields(block["operator"], {"kind", "n", "rows", "columns", "values"},
                           "SQUARE_OPERATOR_FIELDS")
        require(operator["kind"] == "csr/v1", "SQUARE_OPERATOR_KIND")
        matrix = CSR(operator["n"], operator["rows"], operator["columns"], operator["values"], budget)
        return matrix, _vector(block["rhs"], matrix.n, "RHS_IDENTITY")

    thermal, thermal_rhs = square_block("thermal")
    mechanical, mechanical_rhs = square_block("mechanical")
    transfer = DenseMatrix.parse(value["transfer"], budget)
    thermal_load = DenseMatrix.parse(value["thermal_load"], budget)
    require(transfer.columns == thermal.n and thermal_load.rows == mechanical.n and
            thermal_load.columns == transfer.rows, "COUPLING_DIMENSION")

    candidate = _fields(value["candidate"], {"temperature", "interface_temperature", "displacement"},
                        "CANDIDATE_FIELDS")
    temperature = _vector(candidate["temperature"], thermal.n, "TEMPERATURE_CANDIDATE")
    interface = _vector(candidate["interface_temperature"], transfer.rows, "INTERFACE_CANDIDATE")
    displacement = _vector(candidate["displacement"], mechanical.n, "DISPLACEMENT_CANDIDATE")

    stability = _fields(value["stability"], {"thermal", "mechanical"}, "STABILITY_FIELDS")
    thermal_stability = thermal.stability(rational(stability["thermal"]))
    mechanical_stability = mechanical.stability(rational(stability["mechanical"]))
    norm_bounds = _fields(value["norm_bounds"], {"transfer", "thermal_load"}, "OPERATOR_NORM_FIELDS")
    transfer_norm = _nonnegative(norm_bounds["transfer"], "OPERATOR_NORM_RANGE")
    load_norm = _nonnegative(norm_bounds["thermal_load"], "OPERATOR_NORM_RANGE")
    transfer.check_norm(transfer_norm)
    thermal_load.check_norm(load_norm)

    # r_T = f_T-A_T(theta), r_I=I(theta)-t,
    # r_U=f_U+C(t)-A_U(u).  Every term comes from the submitted original model.
    thermal_residual = [b - a for b, a in zip(thermal_rhs, thermal.apply(temperature))]
    transferred = transfer.apply(temperature)
    interface_residual = [a - b for a, b in zip(transferred, interface)]
    loaded = thermal_load.apply(interface)
    mechanical_target = [budget.fraction(f + c) for f, c in zip(mechanical_rhs, loaded)]
    mechanical_residual = [b - a for b, a in zip(mechanical_target, mechanical.apply(displacement))]
    residual_squared = [
        _residual_squared(thermal_residual, budget),
        _residual_squared(interface_residual, budget),
        _residual_squared(mechanical_residual, budget),
    ]

    bounds = _fields(value["residual_bounds"], {"thermal", "interface", "mechanical"},
                     "RESIDUAL_BOUND_FIELDS")
    thermal_radius = _nonnegative(bounds["thermal"], "RESIDUAL_BOUND")
    interface_radius = _nonnegative(bounds["interface"], "RESIDUAL_BOUND")
    mechanical_radius = _nonnegative(bounds["mechanical"], "RESIDUAL_BOUND")
    for actual, declared in zip(residual_squared, [thermal_radius, interface_radius, mechanical_radius]):
        require(actual <= declared ** 2, "RESIDUAL_WITNESS")

    temperature_error = budget.fraction(thermal_radius / thermal_stability)
    interface_error = budget.fraction(interface_radius + transfer_norm * temperature_error)
    displacement_error = budget.fraction((mechanical_radius + load_norm * interface_error) /
                                         mechanical_stability)
    return ThermoelasticResult(
        *residual_squared, temperature_error, interface_error, displacement_error,
        _enclosures(temperature, temperature_error),
        _enclosures(interface, interface_error),
        _enclosures(displacement, displacement_error),
    )


TWO_WAY_FORMAT = "scicert-thermoelastic-certificate/0.2"


@dataclass(frozen=True)
class TwoWayThermoelasticResult:
    """Closed small-gain bounds for displacement-to-temperature feedback."""

    result: ThermoelasticResult
    thermal_gain: Fraction
    mechanical_gain: Fraction
    coupling_gain: Fraction

    def as_dict(self) -> dict[str, Any]:
        output = self.result.as_dict()
        output["model"] = "two-way-discrete-thermoelastic/v1"
        output.update({
            "thermal_feedback_gain": format_q(self.thermal_gain),
            "thermal_load_gain": format_q(self.mechanical_gain),
            "coupling_gain": format_q(self.coupling_gain),
        })
        return output


def verify_twoway_thermoelastic(value: Any, *, budget: Budget | None = None) -> TwoWayThermoelasticResult:
    """Verify A_T*T=f_T+G*U, tau=I*T and A_U*U=f_U+C*tau.

    With a=||G||/s_T and b=||C|| ||I||/s_U, the error inequalities are
    e_T<=t_0+a*e_U and e_U<=u_0+b*e_T.  The checked condition a*b<1
    closes them without assuming access to the exact coupled solution.
    """
    budget = budget or Budget()
    value = _fields(value, {
        "format", "thermal", "mechanical", "transfer", "thermal_load", "thermal_feedback",
        "candidate", "stability", "norm_bounds", "residual_bounds",
    })
    require(value["format"] == TWO_WAY_FORMAT, "THERMOELASTIC_FORMAT")

    def square_block(name):
        block = _fields(value[name], {"operator", "rhs"}, "SQUARE_BLOCK_FIELDS")
        operator = _fields(block["operator"], {"kind", "n", "rows", "columns", "values"},
                           "SQUARE_OPERATOR_FIELDS")
        require(operator["kind"] == "csr/v1", "SQUARE_OPERATOR_KIND")
        matrix = CSR(operator["n"], operator["rows"], operator["columns"], operator["values"], budget)
        return matrix, _vector(block["rhs"], matrix.n, "RHS_IDENTITY")

    thermal, thermal_rhs = square_block("thermal")
    mechanical, mechanical_rhs = square_block("mechanical")
    transfer = DenseMatrix.parse(value["transfer"], budget)
    thermal_load = DenseMatrix.parse(value["thermal_load"], budget)
    feedback = DenseMatrix.parse(value["thermal_feedback"], budget)
    require(transfer.columns == thermal.n and thermal_load.rows == mechanical.n and
            thermal_load.columns == transfer.rows and feedback.rows == thermal.n and
            feedback.columns == mechanical.n, "COUPLING_DIMENSION")

    candidate = _fields(value["candidate"], {"temperature", "interface_temperature", "displacement"},
                        "CANDIDATE_FIELDS")
    temperature = _vector(candidate["temperature"], thermal.n, "TEMPERATURE_CANDIDATE")
    interface = _vector(candidate["interface_temperature"], transfer.rows, "INTERFACE_CANDIDATE")
    displacement = _vector(candidate["displacement"], mechanical.n, "DISPLACEMENT_CANDIDATE")

    stability = _fields(value["stability"], {"thermal", "mechanical"}, "STABILITY_FIELDS")
    thermal_stability = thermal.stability(rational(stability["thermal"]))
    mechanical_stability = mechanical.stability(rational(stability["mechanical"]))
    norm_bounds = _fields(value["norm_bounds"], {"transfer", "thermal_load", "thermal_feedback"},
                          "OPERATOR_NORM_FIELDS")
    transfer_norm = _nonnegative(norm_bounds["transfer"], "OPERATOR_NORM_RANGE")
    load_norm = _nonnegative(norm_bounds["thermal_load"], "OPERATOR_NORM_RANGE")
    feedback_norm = _nonnegative(norm_bounds["thermal_feedback"], "OPERATOR_NORM_RANGE")
    transfer.check_norm(transfer_norm)
    thermal_load.check_norm(load_norm)
    feedback.check_norm(feedback_norm)

    # r_T=f_T+G(u)-A_T(theta), r_I=I(theta)-t,
    # r_U=f_U+C(t)-A_U(u).  All three original-equation residuals are checked.
    thermal_target = [budget.fraction(f + g) for f, g in
                      zip(thermal_rhs, feedback.apply(displacement))]
    thermal_residual = [b - a for b, a in zip(thermal_target, thermal.apply(temperature))]
    transferred = transfer.apply(temperature)
    interface_residual = [a - b for a, b in zip(transferred, interface)]
    loaded = thermal_load.apply(interface)
    mechanical_target = [budget.fraction(f + c) for f, c in zip(mechanical_rhs, loaded)]
    mechanical_residual = [b - a for b, a in zip(mechanical_target, mechanical.apply(displacement))]
    residual_squared = [
        _residual_squared(thermal_residual, budget),
        _residual_squared(interface_residual, budget),
        _residual_squared(mechanical_residual, budget),
    ]

    bounds = _fields(value["residual_bounds"], {"thermal", "interface", "mechanical"},
                     "RESIDUAL_BOUND_FIELDS")
    thermal_radius = _nonnegative(bounds["thermal"], "RESIDUAL_BOUND")
    interface_radius = _nonnegative(bounds["interface"], "RESIDUAL_BOUND")
    mechanical_radius = _nonnegative(bounds["mechanical"], "RESIDUAL_BOUND")
    for actual, declared in zip(residual_squared, [thermal_radius, interface_radius, mechanical_radius]):
        require(actual <= declared ** 2, "RESIDUAL_WITNESS")

    thermal_gain = budget.fraction(feedback_norm / thermal_stability)
    mechanical_gain = budget.fraction(load_norm * transfer_norm / mechanical_stability)
    coupling_gain = budget.fraction(thermal_gain * mechanical_gain)
    require(coupling_gain < 1, "COUPLING_NOT_CONTRACTIVE")
    margin = budget.fraction(1 - coupling_gain)
    thermal_base = budget.fraction(thermal_radius / thermal_stability)
    mechanical_base = budget.fraction((mechanical_radius + load_norm * interface_radius) /
                                      mechanical_stability)
    temperature_error = budget.fraction((thermal_base + thermal_gain * mechanical_base) / margin)
    displacement_error = budget.fraction((mechanical_base + mechanical_gain * thermal_base) / margin)
    interface_error = budget.fraction(interface_radius + transfer_norm * temperature_error)
    result = ThermoelasticResult(
        *residual_squared, temperature_error, interface_error, displacement_error,
        _enclosures(temperature, temperature_error),
        _enclosures(interface, interface_error),
        _enclosures(displacement, displacement_error),
    )
    return TwoWayThermoelasticResult(result, thermal_gain, mechanical_gain, coupling_gain)
