"""Bounded physical declarations and supplied-point verification.

This module validates time and spatial derivative dimensions for source models.
The physical_polynomial route separately checks fields on complete boxes.
The point verifier checks declarations against values supplied by a caller. It does
not integrate ODEs, interpolate trajectories, solve PDEs, establish existence or
uniqueness, or qualify a model for a physical use.  ODE-like residuals consume
caller-supplied derivative samples; a derivative value is evidence to check, not
something this module computes or certifies independently.

All arithmetic uses :class:`fractions.Fraction`.  Dimensions use the shared
seven-axis SI convention ``(length, mass, time, current, temperature, amount,
luminous intensity)``.  A successful result covers only the supplied candidate
at the supplied points.  An unsuccessful result is an infeasible *candidate*,
never a proof that the declared model has no solution.
"""
from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from operator import eq, ge, gt, le, lt
import re
from types import MappingProxyType
from typing import Any

from scicert.core.codec import canonical, digest, raw_digest
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .runtime import Quantity


MODEL_FORMAT = "scicert-language-physical-model/1"
CANDIDATE_FORMAT = "scicert-language-physical-candidate/1"
VERIFICATION_FORMAT = "scicert-language-physical-verification/1"
DIMENSIONLESS = (0, 0, 0, 0, 0, 0, 0)
TIME = (0, 0, 1, 0, 0, 0, 0)
LENGTH = (1, 0, 0, 0, 0, 0, 0)
VOLUME = (3, 0, 0, 0, 0, 0, 0)
VOLUME_RATE = (3, 0, -1, 0, 0, 0, 0)
CONCENTRATION = (-3, 0, 0, 0, 0, 1, 0)
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9:.-]*\Z")
PREDICATE_RELATIONS = MappingProxyType({"==": eq, "<=": le, ">=": ge, "<": lt, ">": gt})
_SUPPORTED_EXPRESSIONS = None  # Initialized after the expression declarations.


AUTHORITY = {
    "scope": "supplied-candidate-at-supplied-points-only",
    "exact_rational_arithmetic": True,
    "all_possible_candidates_checked": False,
    "universal_infeasibility_established": False,
    "continuous_trajectory_established": False,
    "between_sample_behavior_established": False,
    "supplied_derivatives_independently_established": False,
    "ode_existence_or_uniqueness_established": False,
    "pde_solution_or_solver_established": False,
    "integration_or_interpolation_performed": False,
    "native_proof_established": False,
    "physical_qualification_established": False,
    "empirical_qualification_established": False,
}


@dataclass(frozen=True)
class VerificationLimits:
    """Small, explicit bounds for declarations, evaluation and receipt size."""

    max_source_bytes: int = 65_536
    max_identifier_chars: int = 128
    max_states: int = 32
    max_parameters: int = 64
    max_domains: int = 8
    max_residuals: int = 64
    max_constraints: int = 128
    max_couplings: int = 32
    max_expression_nodes: int = 256
    max_expression_depth: int = 32
    max_samples: int = 512
    max_evaluations: int = 8_192
    max_rational_bits: int = 1_024
    max_power: int = 16

    def __post_init__(self):
        for name in self.__dataclass_fields__:
            value = getattr(self, name)
            if type(value) is not int or value <= 0:
                raise ValueError(f"{name} must be a positive integer")


DEFAULT_LIMITS = VerificationLimits()


def _require(condition: bool, code: str, message: str) -> None:
    if not condition:
        raise LanguageError(code, message)


def _canonical(value: Any) -> bytes:
    try:
        return canonical(value)
    except VerificationError as error:
        raise LanguageError("PHYSICAL_ARTIFACT", f"Invalid canonical physical artifact: {error}") from error


def _identifier(value: Any, label: str, limits: VerificationLimits) -> str:
    _require(type(value) is str and 0 < len(value) <= limits.max_identifier_chars
             and _IDENTIFIER.fullmatch(value) is not None,
             "PHYSICAL_IDENTIFIER", f"{label} must be a bounded ASCII identifier")
    return value


def _dimension(value: Any, label: str = "dimension") -> tuple[int, ...]:
    _require(type(value) is tuple and len(value) == 7
             and all(type(axis) is int and -127 <= axis <= 127 for axis in value),
             "PHYSICAL_DIMENSION", f"{label} must be a bounded seven-axis integer tuple")
    return value


def _add_dimensions(left: tuple[int, ...], right: tuple[int, ...], sign: int = 1) -> tuple[int, ...]:
    result = tuple(a + sign * b for a, b in zip(left, right))
    return _dimension(result, "derived dimension")


def _scale_dimension(value: tuple[int, ...], factor: int) -> tuple[int, ...]:
    return _dimension(tuple(axis * factor for axis in value), "derived dimension")


def _exact(value: Any, label: str, limits: VerificationLimits) -> Fraction:
    _require(type(value) in (Fraction, int), "PHYSICAL_EXACT_NUMBER",
             f"{label} requires an exact Fraction or integer; floats and booleans are not admitted")
    result = Fraction(value)
    _check_bits(result, limits, label)
    return result


def _check_bits(value: Fraction, limits: VerificationLimits, label: str) -> Fraction:
    width = max(abs(value.numerator).bit_length(), value.denominator.bit_length())
    _require(width <= limits.max_rational_bits, "PHYSICAL_RESOURCE_LIMIT",
             f"{label} exceeds the exact-rational bit budget")
    return value


def _quantity(value: Any, dimension: tuple[int, ...] | None = None) -> Quantity:
    """Construct an exact quantity without implicit unit or float conversion."""
    if type(value) is Quantity:
        result = value
    else:
        _require(dimension is not None, "PHYSICAL_DIMENSION", "An explicit dimension is required")
        result = Quantity(Fraction(value), _dimension(dimension)) if type(value) in (Fraction, int) else None
        _require(result is not None, "PHYSICAL_EXACT_NUMBER", "Quantity values must be exact")
    if dimension is not None:
        _require(result.dimension == _dimension(dimension), "PHYSICAL_DIMENSION_MISMATCH",
                 "Quantity dimension differs from its declaration")
    return result


def scalar(value: Fraction | int) -> Quantity:
    """An exact dimensionless constant."""
    return _quantity(value, DIMENSIONLESS)


def _source(value: bytes | str, limits: VerificationLimits) -> bytes:
    raw = value.encode("utf-8") if type(value) is str else value
    _require(type(raw) is bytes and len(raw) <= limits.max_source_bytes,
             "PHYSICAL_SOURCE", "Source must be bounded UTF-8 text or original bytes")
    return raw


def _mapping(value: Any, label: str) -> Mapping[str, Any]:
    _require(type(value) in (dict, MappingProxyType) or isinstance(value, Mapping),
             "PHYSICAL_FIELDS", f"{label} must be a string-keyed mapping")
    _require(all(type(key) is str for key in value), "PHYSICAL_FIELDS",
             f"{label} must have string keys")
    return MappingProxyType(dict(value))


def _q(value: Quantity) -> dict[str, Any]:
    return {"value": f"{value.reference_value.numerator}/{value.reference_value.denominator}",
            "dimension": list(value.dimension)}


def _fq(value: Fraction) -> str:
    return f"{value.numerator}/{value.denominator}"


class Expression:
    """Base for the closed exact expression tree; no host callables are admitted."""

    def __add__(self, other):
        return Add(self, _expression(other))

    def __radd__(self, other):
        return Add(_expression(other), self)

    def __sub__(self, other):
        return Subtract(self, _expression(other))

    def __rsub__(self, other):
        return Subtract(_expression(other), self)

    def __mul__(self, other):
        return Multiply(self, _expression(other))

    def __rmul__(self, other):
        return Multiply(_expression(other), self)

    def __truediv__(self, other):
        return Divide(self, _expression(other))

    def __rtruediv__(self, other):
        return Divide(_expression(other), self)

    def __pow__(self, exponent):
        return Power(self, exponent)

    def __neg__(self):
        return Negate(self)


@dataclass(frozen=True)
class Constant(Expression):
    value: Quantity


@dataclass(frozen=True)
class Reference(Expression):
    name: str


@dataclass(frozen=True)
class Derivative(Expression):
    state: str
    variable: str
    order: int = 1


@dataclass(frozen=True)
class Add(Expression):
    left: Expression
    right: Expression


@dataclass(frozen=True)
class Subtract(Expression):
    left: Expression
    right: Expression


@dataclass(frozen=True)
class Multiply(Expression):
    left: Expression
    right: Expression


@dataclass(frozen=True)
class Divide(Expression):
    numerator: Expression
    denominator: Expression


@dataclass(frozen=True)
class Negate(Expression):
    value: Expression


@dataclass(frozen=True)
class Power(Expression):
    base: Expression
    exponent: int


_SUPPORTED_EXPRESSIONS = frozenset({
    Constant, Reference, Derivative, Add, Subtract, Multiply, Divide, Negate, Power,
})


def _expression(value: Any) -> Expression:
    if type(value) in _SUPPORTED_EXPRESSIONS:
        return value
    if type(value) is Quantity:
        return Constant(value)
    if type(value) in (Fraction, int):
        return Constant(scalar(value))
    raise LanguageError("PHYSICAL_UNSUPPORTED_EXPRESSION",
                        "Only admitted expression nodes and exact dimensionless numbers can be combined")


def constant(value: Quantity | Fraction | int, dimension: tuple[int, ...] = DIMENSIONLESS) -> Constant:
    return Constant(_quantity(value, dimension))


def ref(name: str) -> Reference:
    return Reference(name)


def derivative(state: str, variable: str = "t", order: int = 1) -> Derivative:
    return Derivative(state, variable, order)


@dataclass(frozen=True)
class StateField:
    name: str
    dimension: tuple[int, ...]


@dataclass(frozen=True)
class ParameterField:
    name: str
    dimension: tuple[int, ...]
    value: Quantity


@dataclass(frozen=True)
class StochasticRate:
    name: str
    dimension: tuple[int, ...]
    law_sha256: str


@dataclass(frozen=True)
class Domain:
    name: str
    variable: str
    dimension: tuple[int, ...]
    lower: Quantity
    upper: Quantity


@dataclass(frozen=True)
class ResidualDeclaration:
    name: str
    family: str
    expression: Expression


@dataclass(frozen=True)
class DomainPredicate:
    """Compare a dimensioned left-minus-right expression to zero."""

    name: str
    relation: str
    difference: Expression


@dataclass(frozen=True)
class InitialConstraint:
    name: str
    expression: Expression
    at: Mapping[str, Quantity]
    tolerance: Quantity | None = None

    def __post_init__(self):
        object.__setattr__(self, "at", _mapping(self.at, "constraint coordinates"))


@dataclass(frozen=True)
class BoundaryConstraint:
    name: str
    expression: Expression
    at: Mapping[str, Quantity]
    tolerance: Quantity | None = None

    def __post_init__(self):
        object.__setattr__(self, "at", _mapping(self.at, "constraint coordinates"))


@dataclass(frozen=True)
class EventConstraint:
    name: str
    expression: Expression
    at: Mapping[str, Quantity]
    tolerance: Quantity | None = None

    def __post_init__(self):
        object.__setattr__(self, "at", _mapping(self.at, "constraint coordinates"))


@dataclass(frozen=True)
class CouplingInterface:
    """Two directed flux values using one shared positive conservation convention.

    ``forward`` is source-to-target and ``reverse`` is target-to-source.  Exact
    conservation therefore requires their sum to be zero (within an explicitly
    dimensioned tolerance), not their difference.

    When a time or schedule and both flux fields are declared, each model must
    also match its signed value to the named field at every declared time.
    """

    name: str
    source_model: str
    target_model: str
    dimension: tuple[int, ...]
    tolerance: Quantity | None = None
    exchange_time: Quantity | None = None
    source_flux: str | None = None
    target_flux: str | None = None
    exchange_schedule: tuple[Quantity, ...] = ()

    @property
    def sample_times(self) -> tuple[Quantity, ...]:
        return (self.exchange_time,) if self.exchange_time is not None else self.exchange_schedule


@dataclass(frozen=True)
class ShallowWaterGrid:
    mesh_sha256: str
    signal_speed: Quantity


@dataclass(frozen=True)
class PhysicalModel:
    model_id: str
    source: bytes | str
    states: tuple[StateField, ...]
    parameters: tuple[ParameterField, ...]
    domains: tuple[Domain, ...]
    residuals: tuple[ResidualDeclaration, ...]
    constraints: tuple[InitialConstraint | BoundaryConstraint | EventConstraint, ...] = ()
    couplings: tuple[CouplingInterface, ...] = ()
    time_variable: str | None = None
    predicates: tuple[DomainPredicate, ...] = ()
    stochastic_rate: StochasticRate | None = None
    upwind_mesh_sha256: str | None = None
    shallow_water_grid: ShallowWaterGrid | None = None

    @property
    def source_sha256(self) -> str:
        return raw_digest(_source(self.source, DEFAULT_LIMITS))

    @property
    def digest(self) -> str:
        return model_digest(self)

    def verify(self, candidate: CandidateSolution, *, limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, Any]:
        return verify_candidate(self, candidate, limits=limits)


@dataclass(frozen=True)
class CandidatePoint:
    coordinates: Mapping[str, Quantity]
    states: Mapping[str, Quantity]
    derivatives: Mapping[str, Quantity]

    def __post_init__(self):
        object.__setattr__(self, "coordinates", _mapping(self.coordinates, "point coordinates"))
        object.__setattr__(self, "states", _mapping(self.states, "point states"))
        object.__setattr__(self, "derivatives", _mapping(self.derivatives, "point derivatives"))


@dataclass(frozen=True)
class CouplingValue:
    interface: str
    forward: Quantity
    reverse: Quantity
    time: Quantity | None = None


@dataclass(frozen=True)
class CandidateSolution:
    candidate_id: str
    model_id: str
    model_digest: str
    model_source_sha256: str
    source: bytes | str
    points: tuple[CandidatePoint, ...]
    couplings: tuple[CouplingValue, ...] = ()

    @property
    def source_sha256(self) -> str:
        return raw_digest(_source(self.source, DEFAULT_LIMITS))

    @property
    def digest(self) -> str:
        return candidate_digest(self)


@dataclass(frozen=True)
class _ExpressionInfo:
    dimension: tuple[int, ...]
    derivative: bool
    derivative_states: frozenset[str]
    derivative_axes: frozenset[str] = frozenset()


def _export_expression(expression: Expression) -> dict[str, Any]:
    kind = type(expression)
    if kind is Constant:
        return {"kind": "constant", "value": _q(expression.value)}
    if kind is Reference:
        return {"kind": "reference", "name": expression.name}
    if kind is Derivative:
        return {"kind": "derivative", "state": expression.state,
                "variable": expression.variable, "order": expression.order}
    if kind is Add:
        return {"kind": "add", "left": _export_expression(expression.left),
                "right": _export_expression(expression.right)}
    if kind is Subtract:
        return {"kind": "subtract", "left": _export_expression(expression.left),
                "right": _export_expression(expression.right)}
    if kind is Multiply:
        return {"kind": "multiply", "left": _export_expression(expression.left),
                "right": _export_expression(expression.right)}
    if kind is Divide:
        return {"kind": "divide", "numerator": _export_expression(expression.numerator),
                "denominator": _export_expression(expression.denominator)}
    if kind is Negate:
        return {"kind": "negate", "value": _export_expression(expression.value)}
    if kind is Power:
        return {"kind": "power", "base": _export_expression(expression.base),
                "exponent": expression.exponent}
    raise LanguageError("PHYSICAL_UNSUPPORTED_EXPRESSION", "Unknown expression node")


def _expression_info(expression: Expression, model: PhysicalModel,
                     limits: VerificationLimits) -> _ExpressionInfo:
    states = {item.name: item for item in model.states}
    parameters = {item.name: item for item in model.parameters}
    domains = {item.variable: item for item in model.domains}
    stack = [(expression, 0)]
    nodes = 0
    derivative_states: set[str] = set()
    derivative_axes: set[str] = set()
    has_derivative = False

    # Validation is iterative so hostile nesting cannot consume Python stack.
    while stack:
        current, depth = stack.pop()
        nodes += 1
        _require(nodes <= limits.max_expression_nodes and depth <= limits.max_expression_depth,
                 "PHYSICAL_RESOURCE_LIMIT", "Expression exceeds its node or depth budget")
        kind = type(current)
        _require(kind in _SUPPORTED_EXPRESSIONS, "PHYSICAL_UNSUPPORTED_EXPRESSION",
                 "Expression contains an unsupported host object")
        if kind is Constant:
            _require(type(current.value) is Quantity, "PHYSICAL_EXACT_NUMBER",
                     "A constant must contain a Quantity")
            _exact(current.value.reference_value, "constant", limits)
            _dimension(current.value.dimension)
        elif kind is Reference:
            _identifier(current.name, "reference", limits)
        elif kind is Derivative:
            _identifier(current.state, "differentiated state", limits)
            _identifier(current.variable, "differentiation axis", limits)
            spatial = current.variable in domains and current.variable != model.time_variable
            _require(type(current.order) is int and (current.order == 1 or (spatial and current.order == 2)),
                     "PHYSICAL_UNSUPPORTED_DERIVATIVE", "Use first-order time or first/second-order spatial derivatives")
            _require(current.state in states, "PHYSICAL_UNKNOWN_REFERENCE",
                     f"Derivative names unknown state {current.state}")
            _require(current.variable in domains and (not spatial or domains[current.variable].dimension == LENGTH),
                     "PHYSICAL_UNSUPPORTED_DERIVATIVE",
                     "A partial derivative requires a declared spatial length axis or the model time")
            derivative_states.add(current.state)
            derivative_axes.add(current.variable)
            has_derivative = True
        elif kind is Power:
            _require(type(current.exponent) is int and abs(current.exponent) <= limits.max_power,
                     "PHYSICAL_UNSUPPORTED_EQUATION", "Power exponent is not an admitted bounded integer")
            stack.append((current.base, depth + 1))
        elif kind is Negate:
            stack.append((current.value, depth + 1))
        elif kind is Divide:
            stack.extend(((current.numerator, depth + 1), (current.denominator, depth + 1)))
        else:
            stack.extend(((current.left, depth + 1), (current.right, depth + 1)))

    # A second bounded recursion computes dimensions; depth was checked above.
    def infer(current: Expression) -> tuple[int, ...]:
        kind = type(current)
        if kind is Constant:
            return current.value.dimension
        if kind is Reference:
            if current.name in states:
                return states[current.name].dimension
            if current.name in parameters:
                return parameters[current.name].dimension
            if current.name in domains:
                return domains[current.name].dimension
            if model.stochastic_rate is not None and current.name == model.stochastic_rate.name:
                return model.stochastic_rate.dimension
            raise LanguageError("PHYSICAL_UNKNOWN_REFERENCE", f"Unknown field {current.name}")
        if kind is Derivative:
            return _add_dimensions(states[current.state].dimension,
                                   _scale_dimension(domains[current.variable].dimension, current.order), -1)
        if kind is Negate:
            return infer(current.value)
        if kind is Power:
            return _scale_dimension(infer(current.base), current.exponent)
        if kind in (Add, Subtract):
            left, right = infer(current.left), infer(current.right)
            _require(left == right, "PHYSICAL_DIMENSION_MISMATCH",
                     "Addition and subtraction require identical dimensions")
            return left
        if kind is Multiply:
            return _add_dimensions(infer(current.left), infer(current.right))
        if kind is Divide:
            return _add_dimensions(infer(current.numerator), infer(current.denominator), -1)
        raise LanguageError("PHYSICAL_UNSUPPORTED_EXPRESSION", "Unknown expression node")

    return _ExpressionInfo(infer(expression), has_derivative, frozenset(derivative_states), frozenset(derivative_axes))


def _constraint_kind(constraint: Any) -> str:
    if type(constraint) is InitialConstraint:
        return "initial"
    if type(constraint) is BoundaryConstraint:
        return "boundary"
    if type(constraint) is EventConstraint:
        return "event"
    raise LanguageError("PHYSICAL_UNSUPPORTED_CONSTRAINT", "Unknown constraint declaration")


def _model_wire(model: PhysicalModel, limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, Any]:
    constraints = []
    for item in model.constraints:
        kind = _constraint_kind(item)
        constraints.append({
            "name": item.name, "kind": kind, "expression": _export_expression(item.expression),
            "at": {key: _q(value) for key, value in sorted(item.at.items())},
            "tolerance": None if item.tolerance is None else _q(item.tolerance),
        })
    return {
        "format": MODEL_FORMAT,
        "model_id": model.model_id,
        "source_sha256": raw_digest(_source(model.source, limits)),
        "states": [{"name": item.name, "dimension": list(item.dimension)} for item in model.states],
        "parameters": [{"name": item.name, "dimension": list(item.dimension), "value": _q(item.value)}
                       for item in model.parameters],
        **({"stochastic_rate": {"field": model.stochastic_rate.name,
                               "dimension": list(model.stochastic_rate.dimension),
                               "law_sha256": model.stochastic_rate.law_sha256}}
           if model.stochastic_rate is not None else {}),
        **({"upwind_mesh_sha256": model.upwind_mesh_sha256} if model.upwind_mesh_sha256 is not None else {}),
        **({"shallow_water_grid": {"mesh_sha256": model.shallow_water_grid.mesh_sha256,
                                  "signal_speed": _q(model.shallow_water_grid.signal_speed)}}
           if model.shallow_water_grid is not None else {}),
        "domains": [{"name": item.name, "variable": item.variable, "dimension": list(item.dimension),
                     "lower": _q(item.lower), "upper": _q(item.upper)} for item in model.domains],
        "residuals": [{"name": item.name, "family": item.family,
                       "expression": _export_expression(item.expression)} for item in model.residuals],
        **({"predicates": [{"name": item.name, "relation": item.relation,
                           "difference": _export_expression(item.difference)}
                          for item in model.predicates]} if model.predicates else {}),
        "constraints": constraints,
        "couplings": [{"name": item.name, "source_model": item.source_model,
                       "target_model": item.target_model, "dimension": list(item.dimension),
                       "tolerance": None if item.tolerance is None else _q(item.tolerance),
                       **({"source_flux": item.source_flux, "target_flux": item.target_flux}
                          if item.sample_times else {}),
                       **({"exchange_time": _q(item.exchange_time)} if item.exchange_time is not None else {}),
                       **({"exchange_schedule": [_q(time) for time in item.exchange_schedule]}
                          if item.exchange_schedule else {})}
                      for item in model.couplings],
        "time_variable": model.time_variable,
    }


def model_digest(model: PhysicalModel) -> str:
    """Content identity of the complete typed declaration and source digest."""
    _require(type(model) is PhysicalModel, "PHYSICAL_MODEL_TYPE", "Expected a PhysicalModel")
    validate_model(model)
    return digest(_model_wire(model))


def _candidate_wire(candidate: CandidateSolution,
                    limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, Any]:
    return {
        "format": CANDIDATE_FORMAT,
        "candidate_id": candidate.candidate_id,
        "model_id": candidate.model_id,
        "model_digest": candidate.model_digest,
        "model_source_sha256": candidate.model_source_sha256,
        "source_sha256": raw_digest(_source(candidate.source, limits)),
        "points": [{
            "coordinates": {key: _q(value) for key, value in sorted(point.coordinates.items())},
            "states": {key: _q(value) for key, value in sorted(point.states.items())},
            "derivatives": {key: _q(value) for key, value in sorted(point.derivatives.items())},
        } for point in candidate.points],
        "couplings": [{"interface": item.interface, "forward": _q(item.forward), "reverse": _q(item.reverse),
                       **({"time": _q(item.time)} if item.time is not None else {})}
                      for item in candidate.couplings],
    }


def candidate_digest(candidate: CandidateSolution) -> str:
    _require(type(candidate) is CandidateSolution, "PHYSICAL_CANDIDATE_TYPE", "Expected a CandidateSolution")
    return digest(_candidate_wire(candidate))


def validate_model(model: PhysicalModel, *, limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, _ExpressionInfo]:
    """Validate closed declarations and return inferred residual dimensions."""
    _require(type(model) is PhysicalModel, "PHYSICAL_MODEL_TYPE", "Expected a PhysicalModel")
    _require(type(limits) is VerificationLimits, "PHYSICAL_LIMITS", "Invalid verification limits")
    _identifier(model.model_id, "model id", limits)
    _source(model.source, limits)
    _require(type(model.states) is tuple and type(model.parameters) is tuple
             and type(model.domains) is tuple and type(model.residuals) is tuple
             and type(model.constraints) is tuple and type(model.couplings) is tuple
             and type(model.predicates) is tuple,
             "PHYSICAL_DECLARATION_FIELDS", "Declaration collections must be tuples")
    _require(0 < len(model.states) <= limits.max_states
             and len(model.parameters) <= limits.max_parameters
             and len(model.domains) <= limits.max_domains
             and 0 < len(model.residuals) <= limits.max_residuals
             and len(model.constraints) + len(model.predicates) <= limits.max_constraints
             and len(model.couplings) <= limits.max_couplings,
             "PHYSICAL_RESOURCE_LIMIT", "Declaration collection exceeds its admitted bound")
    _require(bool(model.domains) or (
        model.time_variable is None and not model.constraints and not model.couplings
        and model.stochastic_rate is None and model.upwind_mesh_sha256 is None and model.shallow_water_grid is None
    ), "PHYSICAL_STATIC_DOMAIN", "A clockless algebraic model has no time, coordinates, sampled inputs, or exchanges")

    names: set[str] = set()
    for item in model.states:
        _require(type(item) is StateField, "PHYSICAL_DECLARATION_FIELDS", "Invalid state field")
        _identifier(item.name, "state name", limits)
        _require(item.name not in names, "PHYSICAL_DUPLICATE_FIELD", f"Duplicate field {item.name}")
        names.add(item.name)
        _dimension(item.dimension)
    for item in model.parameters:
        _require(type(item) is ParameterField, "PHYSICAL_DECLARATION_FIELDS", "Invalid parameter field")
        _identifier(item.name, "parameter name", limits)
        _require(item.name not in names, "PHYSICAL_DUPLICATE_FIELD", f"Duplicate field {item.name}")
        names.add(item.name)
        _dimension(item.dimension)
        _require(type(item.value) is Quantity and item.value.dimension == item.dimension,
                 "PHYSICAL_DIMENSION_MISMATCH", f"Parameter {item.name} has the wrong dimension")
        _exact(item.value.reference_value, f"parameter {item.name}", limits)

    if model.stochastic_rate is not None:
        rate = model.stochastic_rate
        _require(type(rate) is StochasticRate, "PHYSICAL_STOCHASTIC_RATE", "Invalid stochastic rate declaration")
        _identifier(rate.name, "stochastic rate input", limits)
        _require(rate.name not in names and rate.dimension == VOLUME_RATE and type(rate.law_sha256) is str
                 and re.fullmatch(r"sha256:[0-9a-f]{64}", rate.law_sha256) is not None,
                 "PHYSICAL_STOCHASTIC_RATE", "Use a separate volume rate field with a pinned finite law")
        names.add(rate.name)

    domain_by_variable = {}
    for item in model.domains:
        _require(type(item) is Domain, "PHYSICAL_DECLARATION_FIELDS", "Invalid domain")
        _identifier(item.name, "domain name", limits)
        _identifier(item.variable, "domain variable", limits)
        _require(item.variable not in names, "PHYSICAL_DUPLICATE_FIELD", f"Duplicate field {item.variable}")
        names.add(item.variable)
        domain_by_variable[item.variable] = item
        _dimension(item.dimension)
        _require(type(item.lower) is Quantity and type(item.upper) is Quantity
                 and item.lower.dimension == item.dimension and item.upper.dimension == item.dimension,
                 "PHYSICAL_DIMENSION_MISMATCH", f"Domain {item.name} endpoint dimension mismatch")
        lower = _exact(item.lower.reference_value, "domain lower endpoint", limits)
        upper = _exact(item.upper.reference_value, "domain upper endpoint", limits)
        _require(lower < upper, "PHYSICAL_DOMAIN", "Domain lower endpoint must be strictly below its upper endpoint")
    _require(model.time_variable is None or model.time_variable in domain_by_variable,
             "PHYSICAL_TIME_DOMAIN", "The time variable must identify a declared domain")

    infos: dict[str, _ExpressionInfo] = {}
    required_derivatives: set[str] = set()
    declaration_names: set[str] = set()
    state_names = {item.name for item in model.states}
    constitutive_fields: set[str] = set()
    for residual in model.residuals:
        _require(type(residual) is ResidualDeclaration, "PHYSICAL_DECLARATION_FIELDS", "Invalid residual")
        _identifier(residual.name, "residual name", limits)
        _require(residual.name not in declaration_names, "PHYSICAL_DUPLICATE_DECLARATION",
                 f"Duplicate declaration {residual.name}")
        declaration_names.add(residual.name)
        info = _expression_info(residual.expression, model, limits)
        expected_family = ("pde" if info.derivative_axes - {model.time_variable} else
                           "ode" if info.derivative else "algebraic")
        if residual.family == "constitutive":
            expr = residual.expression
            _require(expected_family == "algebraic" and type(expr) is Subtract and type(expr.left) is Reference
                     and expr.left.name in state_names and expr.left.name not in constitutive_fields,
                     "PHYSICAL_CONSTITUTIVE_LAW", "Specify one derivative-free law per produced state field")
            constitutive_fields.add(expr.left.name)
        else:
            _require(residual.family == expected_family, "PHYSICAL_UNSUPPORTED_EQUATION",
                     "Residual family must agree with its differentiation axes")
        required_derivatives.update(info.derivative_states)
        infos[residual.name] = info

    if model.predicates:
        from .physical_affine import linearize

        fixed = {item.name: item.value.reference_value for item in model.parameters}
        variables = tuple(item.name for item in model.states) + tuple(domain_by_variable)
        for predicate in model.predicates:
            _require(type(predicate) is DomainPredicate and type(predicate.relation) is str
                     and predicate.relation in PREDICATE_RELATIONS,
                     "PHYSICAL_UNSUPPORTED_PREDICATE", "Use a scalar affine comparison")
            _identifier(predicate.name, "predicate name", limits)
            _require(predicate.name not in declaration_names and predicate.name not in names
                     and predicate.name != "__required_derivatives__",
                     "PHYSICAL_DUPLICATE_DECLARATION", f"Duplicate or reserved declaration {predicate.name}")
            declaration_names.add(predicate.name)
            info = _expression_info(predicate.difference, model, limits)
            _require(not info.derivative, "PHYSICAL_UNSUPPORTED_PREDICATE",
                     "An affine domain predicate cannot depend on derivatives")
            linearize(predicate.difference, fixed, variables, limits)
            infos[predicate.name] = info

    for constraint in model.constraints:
        kind = _constraint_kind(constraint)
        _identifier(constraint.name, "constraint name", limits)
        _require(constraint.name not in declaration_names, "PHYSICAL_DUPLICATE_DECLARATION",
                 f"Duplicate declaration {constraint.name}")
        declaration_names.add(constraint.name)
        info = _expression_info(constraint.expression, model, limits)
        _require(not info.derivative or kind == "boundary" and model.time_variable not in info.derivative_axes,
                 "PHYSICAL_UNSUPPORTED_DERIVATIVE", "Only spatial boundary constraints admit derivatives")
        infos[constraint.name] = info
        _require(bool(constraint.at) and set(constraint.at) <= set(domain_by_variable) and
                 (kind != "event" or set(constraint.at) == set(domain_by_variable)),
                 "PHYSICAL_CONSTRAINT_POINT", f"{constraint.name} must select declared coordinates")
        for variable, value in constraint.at.items():
            domain = domain_by_variable[variable]
            _require(type(value) is Quantity and value.dimension == domain.dimension,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Constraint {constraint.name} coordinate dimension mismatch")
            exact = _exact(value.reference_value, "constraint coordinate", limits)
            _require(domain.lower.reference_value <= exact <= domain.upper.reference_value,
                     "PHYSICAL_DOMAIN", f"Constraint {constraint.name} lies outside its domain")
        if kind == "initial":
            _require(model.time_variable in constraint.at
                     and constraint.at[model.time_variable].reference_value
                     == domain_by_variable[model.time_variable].lower.reference_value,
                     "PHYSICAL_INITIAL_CONSTRAINT", "An initial constraint must select the time-domain lower endpoint")
        elif kind == "boundary":
            _require(any(value.reference_value in (domain_by_variable[var].lower.reference_value,
                                                   domain_by_variable[var].upper.reference_value)
                         for var, value in constraint.at.items()),
                     "PHYSICAL_BOUNDARY_CONSTRAINT", "A boundary constraint must select a domain endpoint")
        if constraint.tolerance is not None:
            _require(type(constraint.tolerance) is Quantity
                     and constraint.tolerance.dimension == info.dimension,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Constraint {constraint.name} tolerance dimension mismatch")
            _require(_exact(constraint.tolerance.reference_value, "constraint tolerance", limits) >= 0,
                     "PHYSICAL_TOLERANCE", "Constraint tolerance cannot be negative")

    for coupling in model.couplings:
        _require(type(coupling) is CouplingInterface, "PHYSICAL_DECLARATION_FIELDS", "Invalid coupling")
        _identifier(coupling.name, "coupling name", limits)
        _require(coupling.name not in declaration_names, "PHYSICAL_DUPLICATE_DECLARATION",
                 f"Duplicate declaration {coupling.name}")
        declaration_names.add(coupling.name)
        _identifier(coupling.source_model, "coupling source model", limits)
        _identifier(coupling.target_model, "coupling target model", limits)
        _require(coupling.source_model != coupling.target_model
                 and model.model_id in (coupling.source_model, coupling.target_model),
                 "PHYSICAL_COUPLING_IDENTITY", "A coupling must connect this model to one distinct remote model")
        _dimension(coupling.dimension)
        _require(type(coupling.exchange_schedule) is tuple
                 and (not coupling.exchange_schedule or coupling.exchange_time is None),
                 "PHYSICAL_COUPLING_TIME", "Declare one exchange time or an exchange schedule")
        if coupling.sample_times or coupling.source_flux is not None or coupling.target_flux is not None:
            clock = domain_by_variable.get(model.time_variable)
            _require(len(domain_by_variable) == 1 and clock is not None and clock.dimension == TIME
                     and 0 < len(coupling.sample_times) <= limits.max_samples,
                     "PHYSICAL_COUPLING_TIME", "A timed coupling requires one time domain and bounded exchange times")
            previous = None
            for time in coupling.sample_times:
                _require(type(time) is Quantity and time.dimension == TIME,
                         "PHYSICAL_COUPLING_TIME", "Exchange times must have a time dimension")
                when = _exact(time.reference_value, "coupling time", limits)
                _require(clock.lower.reference_value <= when <= clock.upper.reference_value
                         and (previous is None or previous < when),
                         "PHYSICAL_COUPLING_TIME", "Exchange times must increase inside the declared clock domain")
                previous = when
            _identifier(coupling.source_flux, "source flux field", limits)
            _identifier(coupling.target_flux, "target flux field", limits)
            local = coupling.source_flux if model.model_id == coupling.source_model else coupling.target_flux
            flux_fields = {field.name: field.dimension for field in (*model.states, *model.parameters)}
            _require(flux_fields.get(local) == coupling.dimension, "PHYSICAL_COUPLING_FLUX_FIELD",
                     "The local exchange field must have the declared flux dimension")
        if coupling.tolerance is not None:
            _require(type(coupling.tolerance) is Quantity
                     and coupling.tolerance.dimension == coupling.dimension,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Coupling {coupling.name} tolerance dimension mismatch")
            _require(_exact(coupling.tolerance.reference_value, "coupling tolerance", limits) >= 0,
                     "PHYSICAL_TOLERANCE", "Coupling tolerance cannot be negative")

    if model.stochastic_rate is not None:
        _stochastic_storage_inputs(model)
    if model.upwind_mesh_sha256 is not None:
        _require(type(model.upwind_mesh_sha256) is str
                 and re.fullmatch(r"sha256:[0-9a-f]{64}", model.upwind_mesh_sha256) is not None,
                 "PHYSICAL_FINITE_VOLUME_MESH", "Upwind transport requires a pinned original mesh")
        from .physical_finite_volume import source_spec

        source_spec(model)
    if model.shallow_water_grid is not None:
        if {item.name for item in model.parameters} == {"gravity", "rainfall_rate", "bed_slope", "channel_width", "manning_cubed"}:
            from .physical_manning_shallow_water import source_spec
        elif {item.name for item in model.parameters} == {"gravity", "rainfall_rate", "bed_slope"}:
            from .physical_rainfall_shallow_water import source_spec
        else:
            from .physical_shallow_water import source_spec
        source_spec(model)

    evaluations = len(model.residuals) + len(model.predicates) + len(model.constraints) + _coupling_evaluations(model)
    _require(evaluations <= limits.max_evaluations, "PHYSICAL_RESOURCE_LIMIT", "Too many declaration evaluations")
    # Retain the complete requirement set on the validated model for verification.
    infos["__required_derivatives__"] = _ExpressionInfo(DIMENSIONLESS, False, frozenset(required_derivatives))
    return infos


def _stochastic_storage_inputs(model: PhysicalModel) -> dict[str, Any]:
    """Project the exact admitted two-store declarations onto the finite-law solver."""
    code = "PHYSICAL_STOCHASTIC_MODEL"
    stores = {"surface", "groundwater"}
    _require(model.stochastic_rate is not None
             and {field.name: field.dimension for field in model.states} == dict.fromkeys(stores, VOLUME)
             and len(model.domains) == 1 and model.time_variable == "t" and model.domains[0].dimension == TIME
             and not (model.parameters or model.couplings or model.predicates), code,
             "Finite-law storage requires two volume stores, one clock, and one random exchange rate")
    rate = ref(model.stochastic_rate.name)
    expected = {
        Subtract(derivative("surface"), Negate(rate)),
        Subtract(derivative("groundwater"), rate),
    }
    _require(len(model.residuals) == 2 and {item.expression for item in model.residuals} == expected, code,
             "Both storage equations must conserve the same signed exchange rate")
    initial = {}
    for item in model.constraints:
        expr = item.expression
        _require(type(item) is InitialConstraint and item.tolerance is None
                 and type(expr) is Subtract and type(expr.left) is Reference
                 and expr.left.name in stores - initial.keys() and type(expr.right) is Constant
                 and expr.right.value.dimension == VOLUME and expr.right.value.reference_value >= 0, code,
                 "Supply one nonnegative literal opening volume per store")
        initial[expr.left.name] = _fq(expr.right.value.reference_value)
    _require(initial.keys() == stores, code, "Both opening volumes must be declared")
    clock = model.domains[0]
    return {"closed_interval_s": [_fq(clock.lower.reference_value), _fq(clock.upper.reference_value)],
            "initial_volume_m3": initial}


def _coupling_evaluations(model: PhysicalModel) -> int:
    return sum(2 * len(port.sample_times) if port.sample_times else 1 for port in model.couplings)


def bind_candidate(model: PhysicalModel, *, candidate_id: str, source: bytes | str,
                   points: tuple[CandidatePoint, ...], couplings: tuple[CouplingValue, ...] = (),
                   limits: VerificationLimits = DEFAULT_LIMITS) -> CandidateSolution:
    """Bind a supplied candidate to the exact current declaration and source."""
    return CandidateSolution(candidate_id, model.model_id, model_digest(model), model.source_sha256,
                             source, points, couplings)


def _validate_candidate(model: PhysicalModel, candidate: CandidateSolution,
                        infos: dict[str, _ExpressionInfo], limits: VerificationLimits) -> None:
    _require(type(candidate) is CandidateSolution, "PHYSICAL_CANDIDATE_TYPE", "Expected a CandidateSolution")
    _identifier(candidate.candidate_id, "candidate id", limits)
    _source(candidate.source, limits)
    _require(candidate.model_id == model.model_id
             and candidate.model_digest == model_digest(model)
             and candidate.model_source_sha256 == model.source_sha256,
             "PHYSICAL_MODEL_BINDING", "Candidate is stale or bound to a different model/source identity")
    _require(type(candidate.points) is tuple and 0 < len(candidate.points) <= limits.max_samples,
             "PHYSICAL_RESOURCE_LIMIT", "Candidate must contain a bounded nonempty point tuple")
    expected_couplings = {(port.name, time.reference_value if time is not None else None)
                          for port in model.couplings for time in port.exchange_schedule or (None,)}
    _require(type(candidate.couplings) is tuple and len(candidate.couplings) == len(expected_couplings),
             "PHYSICAL_COUPLING_VALUES", "Candidate must supply each declared exchange exactly once")
    evaluations = ((len(model.residuals) + len(model.predicates)) * len(candidate.points)
                   + len(model.constraints) + _coupling_evaluations(model))
    _require(evaluations <= limits.max_evaluations, "PHYSICAL_RESOURCE_LIMIT",
             "Candidate evaluation count exceeds its budget")

    state_fields = {item.name: item for item in model.states}
    domains = {item.variable: item for item in model.domains}
    required_derivatives = infos["__required_derivatives__"].derivative_states
    seen_points = set()
    for point in candidate.points:
        _require(type(point) is CandidatePoint, "PHYSICAL_CANDIDATE_FIELDS", "Invalid candidate point")
        _require(set(point.coordinates) == set(domains) and set(point.states) == set(state_fields)
                 and set(point.derivatives) == required_derivatives,
                 "PHYSICAL_CANDIDATE_FIELDS",
                 "Every point must supply exactly the declared coordinates, states and required time derivatives")
        coordinate_key = []
        for variable, domain in domains.items():
            value = point.coordinates[variable]
            _require(type(value) is Quantity and value.dimension == domain.dimension,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Candidate coordinate {variable} has the wrong dimension")
            exact = _exact(value.reference_value, "candidate coordinate", limits)
            _require(domain.lower.reference_value <= exact <= domain.upper.reference_value,
                     "PHYSICAL_DOMAIN", "Candidate coordinate lies outside its declared domain")
            coordinate_key.append((variable, exact))
        coordinate_key = tuple(coordinate_key)
        _require(coordinate_key not in seen_points, "PHYSICAL_DUPLICATE_POINT",
                 "Candidate coordinates must be unique")
        seen_points.add(coordinate_key)
        for name, field in state_fields.items():
            value = point.states[name]
            _require(type(value) is Quantity and value.dimension == field.dimension,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Candidate state {name} has the wrong dimension")
            _exact(value.reference_value, f"candidate state {name}", limits)
        for name in required_derivatives:
            value = point.derivatives[name]
            expected = _add_dimensions(state_fields[name].dimension,
                                       domains[model.time_variable].dimension, -1)
            _require(type(value) is Quantity and value.dimension == expected,
                     "PHYSICAL_DIMENSION_MISMATCH", f"Candidate derivative {name} has the wrong dimension")
            _exact(value.reference_value, f"candidate derivative {name}", limits)

    seen_couplings = set()
    for value in candidate.couplings:
        _require(type(value) is CouplingValue, "PHYSICAL_COUPLING_VALUES", "Invalid coupling value")
        _identifier(value.interface, "coupling interface", limits)
        time = None
        if value.time is not None:
            _require(type(value.time) is Quantity and value.time.dimension == TIME,
                     "PHYSICAL_COUPLING_TIME", "A coupling sample time must have a time dimension")
            time = _exact(value.time.reference_value, "coupling sample time", limits)
        key = (value.interface, time)
        _require(key not in seen_couplings, "PHYSICAL_COUPLING_VALUES", "Duplicate coupling value")
        seen_couplings.add(key)
    _require(seen_couplings == expected_couplings,
             "PHYSICAL_COUPLING_VALUES", "Coupling values do not match the declared interfaces")


def _evaluate(expression: Expression, point: CandidatePoint, model: PhysicalModel,
              limits: VerificationLimits) -> Quantity:
    parameters = {item.name: item.value for item in model.parameters}

    def evaluate(current: Expression) -> Quantity:
        kind = type(current)
        if kind is Constant:
            return current.value
        if kind is Reference:
            if current.name in point.states:
                return point.states[current.name]
            if current.name in parameters:
                return parameters[current.name]
            return point.coordinates[current.name]
        if kind is Derivative:
            return point.derivatives[current.state]
        if kind is Negate:
            inner = evaluate(current.value)
            return Quantity(_check_bits(-inner.reference_value, limits, "negation"), inner.dimension)
        if kind in (Add, Subtract):
            left, right = evaluate(current.left), evaluate(current.right)
            _require(left.dimension == right.dimension, "PHYSICAL_DIMENSION_MISMATCH",
                     "Runtime addition dimension mismatch")
            exact = left.reference_value + right.reference_value if kind is Add else left.reference_value - right.reference_value
            return Quantity(_check_bits(exact, limits, "addition"), left.dimension)
        if kind is Multiply:
            left, right = evaluate(current.left), evaluate(current.right)
            exact = _check_bits(left.reference_value * right.reference_value, limits, "multiplication")
            return Quantity(exact, _add_dimensions(left.dimension, right.dimension))
        if kind is Divide:
            numerator, denominator = evaluate(current.numerator), evaluate(current.denominator)
            _require(denominator.reference_value != 0, "PHYSICAL_ZERO_DIVISION",
                     "A residual denominator is zero at a supplied point")
            exact = _check_bits(numerator.reference_value / denominator.reference_value, limits, "division")
            return Quantity(exact, _add_dimensions(numerator.dimension, denominator.dimension, -1))
        if kind is Power:
            base = evaluate(current.base)
            _require(current.exponent >= 0 or base.reference_value != 0,
                     "PHYSICAL_ZERO_DIVISION", "Zero cannot be raised to a negative power")
            exact = _check_bits(base.reference_value ** current.exponent, limits, "power")
            return Quantity(exact, _scale_dimension(base.dimension, current.exponent))
        raise LanguageError("PHYSICAL_UNSUPPORTED_EXPRESSION", "Unknown expression node")

    result = evaluate(expression)
    _exact(result.reference_value, "evaluated residual", limits)
    return result


def _point_wire(point: CandidatePoint | None) -> dict[str, Any] | None:
    if point is None:
        return None
    return {key: _q(value) for key, value in sorted(point.coordinates.items())}


def _receipt(kind: str, payload: dict[str, Any]) -> dict[str, Any]:
    body = {"format": f"scicert-language-physical-{kind}-receipt/1", **payload}
    return {**body, "receipt_sha256": raw_digest(_canonical(body))}


def _result_record(kind: str, name: str, point: CandidatePoint | None,
                   value: Quantity | None, tolerance: Quantity, *,
                   code: str | None = None, exchange_time: Quantity | None = None
                   ) -> tuple[dict[str, Any], dict[str, Any] | None]:
    satisfied = value is not None and abs(value.reference_value) <= tolerance.reference_value
    payload = {
        "kind": kind, "name": name, "point": _point_wire(point),
        "residual": None if value is None else _q(value),
        "tolerance": _q(tolerance), "satisfied": satisfied,
        **({"exchange_time": _q(exchange_time)} if exchange_time is not None else {}),
    }
    record = _receipt("residual", payload)
    if satisfied:
        return record, None
    violation = _receipt("violation", {
        "code": "CONSTRAINT_POINT_NOT_SUPPLIED" if value is None else (code or "NONZERO_RESIDUAL"),
        "kind": kind, "name": name, "point": _point_wire(point),
        "observed": None if value is None else _q(value),
        "tolerance": _q(tolerance),
        "candidate_scope_only": True,
        **({"exchange_time": _q(exchange_time)} if exchange_time is not None else {}),
    })
    return record, violation


def verify_candidate(model: PhysicalModel, candidate: CandidateSolution, *,
                     limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, Any]:
    """Check one supplied candidate; never search for or construct a solution."""
    infos = validate_model(model, limits=limits)
    _require(model.stochastic_rate is None, "PHYSICAL_STOCHASTIC_REQUEST_REQUIRED",
             "Finite-law storage requires the independently selected stochastic request and originals")
    _require(not any(i.derivative_axes - {model.time_variable} for i in infos.values()) and
             all(len(c.at) == len(model.domains) for c in model.constraints), "PHYSICAL_UNSUPPORTED_POINT_MODEL",
             "Spatial derivatives and whole faces require a field candidate over the domain")
    _validate_candidate(model, candidate, infos, limits)
    records: list[dict[str, Any]] = []
    violations: list[dict[str, Any]] = []

    def add(kind: str, name: str, point: CandidatePoint | None,
            value: Quantity | None, tolerance: Quantity, code: str | None = None, *,
            exchange_time: Quantity | None = None):
        record, violation = _result_record(kind, name, point, value, tolerance, code=code,
                                           exchange_time=exchange_time)
        records.append(record)
        if violation is not None:
            violations.append(violation)

    residuals = {item.name: item for item in model.residuals}
    predicate_records = []
    inapplicable_points = set()
    for point in candidate.points:
        for predicate in model.predicates:
            value = _evaluate(predicate.difference, point, model, limits)
            satisfied = PREDICATE_RELATIONS[predicate.relation](value.reference_value, 0)
            body = {"kind": "predicate", "name": predicate.name, "point": _point_wire(point),
                    "difference": _q(value), "relation": predicate.relation, "satisfied": satisfied}
            predicate_records.append(_receipt("predicate", body))
            if not satisfied:
                inapplicable_points.add(id(point))
                violations.append(_receipt("violation", {
                    **body, "code": "PHYSICAL_PREDICATE_NOT_SATISFIED", "candidate_scope_only": True,
                }))
        if id(point) in inapplicable_points:
            continue
        for name, residual in residuals.items():
            value = _evaluate(residual.expression, point, model, limits)
            zero = Quantity(Fraction(0), infos[name].dimension)
            code = "CONSTITUTIVE_LAW_NOT_SATISFIED" if residual.family == "constitutive" else None
            add(residual.family, name, point, value, zero, code=code)

    for constraint in model.constraints:
        kind = _constraint_kind(constraint)
        matching = [point for point in candidate.points
                    if all(point.coordinates[var].reference_value == value.reference_value
                           for var, value in constraint.at.items())]
        point = matching[0] if matching else None
        if point is not None and id(point) in inapplicable_points:
            continue
        value = None if point is None else _evaluate(constraint.expression, point, model, limits)
        tolerance = (Quantity(Fraction(0), infos[constraint.name].dimension)
                     if constraint.tolerance is None else constraint.tolerance)
        add(kind, constraint.name, point, value, tolerance,
            code=f"{kind.upper()}_CONSTRAINT_NOT_SATISFIED")

    declared_couplings = {item.name: item for item in model.couplings}
    points_at_time = {point.coordinates[model.time_variable].reference_value: point for point in candidate.points
                      if model.time_variable in point.coordinates}
    for supplied in candidate.couplings:
        interface = declared_couplings[supplied.interface]
        _require(type(supplied.forward) is Quantity and type(supplied.reverse) is Quantity
                 and supplied.forward.dimension == interface.dimension
                 and supplied.reverse.dimension == interface.dimension,
                 "PHYSICAL_DIMENSION_MISMATCH", f"Coupling {supplied.interface} value dimension mismatch")
        forward = _exact(supplied.forward.reference_value, "forward coupling value", limits)
        reverse = _exact(supplied.reverse.reference_value, "reverse coupling value", limits)
        value = Quantity(_check_bits(forward + reverse, limits, "coupling balance"), interface.dimension)
        tolerance = (Quantity(Fraction(0), interface.dimension)
                     if interface.tolerance is None else interface.tolerance)
        add("coupling", interface.name, None, value, tolerance, code="COUPLING_NOT_CONSERVATIVE",
            exchange_time=supplied.time)
        time = supplied.time if supplied.time is not None else interface.exchange_time
        if time is not None:
            point = points_at_time.get(time.reference_value)
            if point is not None and id(point) in inapplicable_points:
                continue
            outgoing = interface.source_model == model.model_id
            field = interface.source_flux if outgoing else interface.target_flux
            supplied_value = forward if outgoing else reverse
            difference = None
            if point is not None:
                expected = _evaluate(ref(field), point, model, limits).reference_value
                difference = Quantity(_check_bits(supplied_value - expected, limits, "local coupling field"),
                                      interface.dimension)
            add("coupling_sample", interface.name, point, difference, Quantity(Fraction(0), interface.dimension),
                code="COUPLING_LOCAL_FLUX_MISMATCH", exchange_time=supplied.time)

    status = "CANDIDATE_VERIFIED" if not violations else "INFEASIBLE_CANDIDATE"
    body = {
        "format": VERIFICATION_FORMAT,
        "status": status,
        "candidate_verified": not violations,
        "model": {"model_id": model.model_id, "digest": model_digest(model),
                  "source_sha256": model.source_sha256},
        "candidate": {"candidate_id": candidate.candidate_id, "digest": candidate_digest(candidate),
                      "source_sha256": candidate.source_sha256},
        "residuals": records,
        **({"predicates": predicate_records, "inapplicable_points": len(inapplicable_points)}
           if model.predicates else {}),
        "violations": violations,
        "checks": {"points": len(candidate.points), "residual_receipts": len(records),
                   "violation_receipts": len(violations)},
        "authority": dict(AUTHORITY),
    }
    return {**body, "verification_sha256": raw_digest(_canonical(body))}


def replay_verification(model: PhysicalModel, candidate: CandidateSolution,
                        receipt: dict[str, Any], *, limits: VerificationLimits = DEFAULT_LIMITS) -> dict[str, Any]:
    """Recompute everything; stored status and authority have no replay authority."""
    _require(type(receipt) is dict, "PHYSICAL_RECEIPT", "Verification receipt must be an object")
    _canonical(receipt)  # Bounded JSON ingress before comparing semantic content.
    fresh = verify_candidate(model, candidate, limits=limits)
    _require(_canonical(receipt) == _canonical(fresh), "PHYSICAL_RECEIPT_MISMATCH",
             "Stored verification differs from fresh candidate verification")
    return fresh


# Explicit synonyms make the supplied-only scope discoverable at call sites.
verify_supplied_solution = verify_candidate
replay_supplied_verification = replay_verification


def diffusion_decay_example() -> tuple[PhysicalModel, CandidateSolution]:
    """A two-cell semi-discrete diffusion/decay ODE with exact supplied samples.

    The candidate is deliberately small and hand-supplied.  It is not integrated
    by this function, and the final-point values are not asserted to be an
    analytic solution between the samples.
    """
    rate_dimension = (0, 0, -1, 0, 0, 0, 0)
    diffusivity_dimension = (2, 0, -1, 0, 0, 0, 0)
    flux_dimension = _add_dimensions(CONCENTRATION, TIME, -1)
    model = PhysicalModel(
        model_id="model:two-cell-diffusion-decay",
        source=b"bounded two-cell diffusion/decay declaration fixture/v1",
        states=(StateField("c1", CONCENTRATION), StateField("c2", CONCENTRATION)),
        parameters=(
            ParameterField("D", diffusivity_dimension, _quantity(Fraction(1), diffusivity_dimension)),
            ParameterField("h", LENGTH, _quantity(Fraction(1), LENGTH)),
            ParameterField("decay", rate_dimension, _quantity(Fraction(1, 2), rate_dimension)),
        ),
        domains=(Domain("time", "t", TIME, _quantity(0, TIME), _quantity(Fraction(1, 2), TIME)),),
        residuals=(
            ResidualDeclaration("cell-1-balance", "ode",
                derivative("c1") - ref("D") / ref("h") ** 2 * (ref("c2") - ref("c1"))
                + ref("decay") * ref("c1")),
            ResidualDeclaration("cell-2-balance", "ode",
                derivative("c2") - ref("D") / ref("h") ** 2 * (ref("c1") - ref("c2"))
                + ref("decay") * ref("c2")),
        ),
        constraints=(
            InitialConstraint("initial-c1", ref("c1") - constant(1, CONCENTRATION), {"t": _quantity(0, TIME)}),
            InitialConstraint("initial-c2", ref("c2"), {"t": _quantity(0, TIME)}),
            EventConstraint("event-total", ref("c1") + ref("c2") - constant(Fraction(3, 4), CONCENTRATION),
                            {"t": _quantity(Fraction(1, 2), TIME)}),
        ),
        couplings=(CouplingInterface("cell-to-sink", "model:two-cell-diffusion-decay", "model:sink",
                                     flux_dimension),),
        time_variable="t",
    )
    points = (
        CandidatePoint(
            coordinates={"t": _quantity(0, TIME)},
            states={"c1": _quantity(1, CONCENTRATION), "c2": _quantity(0, CONCENTRATION)},
            derivatives={"c1": _quantity(Fraction(-3, 2), flux_dimension),
                         "c2": _quantity(1, flux_dimension)},
        ),
        CandidatePoint(
            coordinates={"t": _quantity(Fraction(1, 2), TIME)},
            states={"c1": _quantity(Fraction(1, 4), CONCENTRATION),
                    "c2": _quantity(Fraction(1, 2), CONCENTRATION)},
            derivatives={"c1": _quantity(Fraction(1, 8), flux_dimension),
                         "c2": _quantity(Fraction(-1, 2), flux_dimension)},
        ),
    )
    coupling = CouplingValue("cell-to-sink", _quantity(Fraction(1, 4), flux_dimension),
                             _quantity(Fraction(-1, 4), flux_dimension))
    return model, bind_candidate(model, candidate_id="candidate:two-cell-exact-samples",
                                 source=b"hand-supplied exact two-cell samples/v1",
                                 points=points, couplings=(coupling,))


__all__ = [
    "AUTHORITY", "CANDIDATE_FORMAT", "CONCENTRATION", "CandidatePoint", "CandidateSolution",
    "CouplingInterface", "CouplingValue", "DEFAULT_LIMITS", "DIMENSIONLESS", "Domain",
    "DomainPredicate", "EventConstraint", "Expression", "BoundaryConstraint", "Constant", "Reference", "Derivative",
    "Add", "Subtract", "Multiply", "Divide", "Negate", "Power", "InitialConstraint", "LENGTH",
    "MODEL_FORMAT", "ParameterField", "PhysicalModel", "ResidualDeclaration", "StateField", "StochasticRate", "TIME",
    "VERIFICATION_FORMAT", "VerificationLimits", "bind_candidate", "candidate_digest", "constant",
    "derivative", "diffusion_decay_example", "model_digest", "ref", "replay_supplied_verification",
    "replay_verification", "scalar", "validate_model", "verify_candidate", "verify_supplied_solution",
]
