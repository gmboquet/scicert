"""Exact polynomial candidate identities on time intervals and Cartesian space/time boxes."""
from fractions import Fraction
import re

from scicert.core.codec import raw_digest
from scicert.numerics import navier_stokes_stefan_certificates as poly
from scicert.numerics.rational import format_q

from . import physical_models as pm
from .ast import LanguageError
from .physical_source import _candidate_attachment, _decode_coupling_samples, _need, _quantity


REQUEST_FORMAT = "scicert-physical-polynomial-request/1"
CANDIDATE_FORMAT = "scicert-physical-polynomial-trajectory/1"
FIELD_REQUEST_FORMAT = "scicert-physical-polynomial-field-request/1"
FIELD_CANDIDATE_FORMAT = "scicert-physical-polynomial-field/1"
_MAX_DEGREE = 32
_MAX_BITS = 1024
_CONSTANT = (0, 0, 0, 0)
_ONE = (Fraction(1),) * 4
_MAX_FIELD_TERMS = 256
_MAX_MONOMIAL_OPERATIONS = 1_000_000


def _bounded(p):
    _need(len(p) <= _MAX_FIELD_TERMS and all(sum(exp) <= _MAX_DEGREE and max(q.numerator.bit_length(), q.denominator.bit_length()) <= _MAX_BITS
              for exp, q in p.items()), "PHYSICAL_POLYNOMIAL_LIMIT", "Polynomial degree or rational width exceeds the budget")
    return p


def _product(left, right, work):
    work[0] -= len(left) * len(right)
    _need(work[0] >= 0, "PHYSICAL_POLYNOMIAL_LIMIT", "Polynomial product exceeds the monomial operation budget")
    return _bounded(poly._multiply(left, right))


def _substitute(expr, values, derivatives, work):
    def sub(child):
        return _substitute(child, values, derivatives, work)

    if type(expr) is pm.Constant:
        return poly._constant(expr.value.value)
    if type(expr) is pm.Reference:
        return values[expr.name]
    if type(expr) is pm.Derivative:
        return derivatives(expr)
    if type(expr) is pm.Negate:
        return poly._negate(sub(expr.value))
    if type(expr) in (pm.Add, pm.Subtract):
        operation = poly._add if type(expr) is pm.Add else poly._subtract
        return _bounded(operation(sub(expr.left), sub(expr.right)))
    if type(expr) is pm.Multiply:
        return _product(sub(expr.left), sub(expr.right), work)
    if type(expr) is pm.Divide:
        denominator = sub(expr.denominator)
        _need(set(denominator) == {_CONSTANT}, "PHYSICAL_UNSUPPORTED_POLYNOMIAL_DIVISION",
              "Division requires a nonzero constant denominator after substitution")
        return _bounded(poly._scale(sub(expr.numerator), 1 / denominator[_CONSTANT]))
    if type(expr) is pm.Power:
        _need(expr.exponent >= 0, "PHYSICAL_UNSUPPORTED_POLYNOMIAL_POWER", "Use a nonnegative integer power")
        base = sub(expr.base)
        p = poly._constant(1)
        for _ in range(expr.exponent):
            p = _product(p, base, work)
        return p
    raise LanguageError("PHYSICAL_UNSUPPORTED_POLYNOMIAL", "Expression has no polynomial denotation in this profile")


def _coefficients(p):
    return [{"power": key[3], "value": format_q(q)} for key, q in sorted(p.items())]


def _at_time(polynomial, time, start):
    return _on_face(polynomial, 3, time - start)


def _verify_exchanges(model, packet, values, start):
    ports = {interface.name: interface for interface in model.couplings}
    samples, supplied = _decode_coupling_samples(ports, packet["couplings"])
    checks = []
    limits = pm.DEFAULT_LIMITS
    for sample in samples:
        interface = ports[sample.interface]
        exchange_time = sample.time if sample.time is not None else interface.exchange_time
        time = exchange_time.reference_value
        outgoing = model.model_id == interface.source_model
        field = interface.source_flux if outgoing else interface.target_flux
        _need(sample.forward.dimension == interface.dimension and sample.reverse.dimension == interface.dimension,
              "PHYSICAL_DIMENSION_MISMATCH", f"Coupling {interface.name} value dimension mismatch")
        forward = pm._check_bits(sample.forward.reference_value, limits, "forward coupling value")
        reverse = pm._check_bits(sample.reverse.reference_value, limits, "reverse coupling value")
        balance = pm._check_bits(forward + reverse, limits, "coupling balance")
        expected = _at_time(values[field], time, start).get(_CONSTANT, Fraction(0))
        local = forward if outgoing else reverse
        difference = pm._check_bits(local - expected, limits, "local coupling field")
        tolerance = interface.tolerance.reference_value if interface.tolerance is not None else Fraction(0)
        checks.append({
            "name": interface.name, "time_s": format_q(time), "dimension_si": list(interface.dimension),
            "balance_residual_si": format_q(balance), "balance_tolerance_si": format_q(tolerance),
            "local_flux_residual_si": format_q(difference),
            "satisfied": abs(balance) <= tolerance and difference == 0,
        })
    return checks, supplied


def verify(model, attachments, request, target):
    """Check exact interval equations and each separately declared event or exchange."""
    infos = pm.validate_model(model)
    _need(model.time_variable == "t" and len(model.domains) == 1 and not model.predicates
          and all(type(c) in (pm.InitialConstraint, pm.EventConstraint) and c.tolerance is None
                  for c in model.constraints)
          and all(port.sample_times for port in model.couplings),
          "PHYSICAL_UNSUPPORTED_POLYNOMIAL_MODEL",
          "Requires one time domain, exact initial or event constraints, and timed interfaces")
    domain = model.domains[0]
    interval = [format_q(domain.lower.value), format_q(domain.upper.value)]
    _need(set(target) == {"format", "model", "model_source_sha256", "closed_interval_s"} and
          target["model"] == model.model_id and target["model_source_sha256"] == model.source_sha256
          and target["closed_interval_s"] == interval,
          "PHYSICAL_POLYNOMIAL_REQUEST", "Request must pin the source, model and its complete closed interval")
    raw, packet = _candidate_attachment(attachments, model.model_id, CANDIDATE_FORMAT)
    packet_fields = {"format", "model", "model_source_sha256", "candidate_id", "closed_interval_s",
                     "time_origin_s", "states"}
    if model.couplings:
        packet_fields.add("couplings")
    _need(set(packet) == packet_fields and packet["model_source_sha256"] == model.source_sha256
          and packet["closed_interval_s"] == interval and packet["time_origin_s"] == interval[0]
          and type(packet["candidate_id"]) is str and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.-]{0,127}", packet["candidate_id"]),
          "PHYSICAL_POLYNOMIAL_CANDIDATE", "Candidate must identify the model, full interval and its lower-endpoint datum")
    fields = {field.name: field for field in model.states}
    _need(type(packet["states"]) is dict and set(packet["states"]) == set(fields), "PHYSICAL_POLYNOMIAL_FIELDS",
          "Supply exactly the polynomial for each state")
    values = {"t": poly._add(poly._variable(3), poly._constant(domain.lower.value))}
    values.update({p.name: poly._constant(p.value.value) for p in model.parameters})
    derivatives = {}
    for name, field in fields.items():
        coefficients = packet["states"][name]
        _need(type(coefficients) is list and 1 <= len(coefficients) <= _MAX_DEGREE + 1,
              "PHYSICAL_POLYNOMIAL_DEGREE", "Use a bounded nonempty list of coefficients in ascending power order")
        terms = {}
        for k, entry in enumerate(coefficients):
            q = _quantity(entry)
            dimension = tuple(axis - k*time_axis for axis, time_axis in zip(field.dimension, pm.TIME, strict=True))
            _need(q.dimension == dimension, "PHYSICAL_POLYNOMIAL_COEFFICIENT_UNIT",
                  f"Coefficient {k} of {name} must have its state unit divided by time to that power")
            if q.value:
                terms[(0, 0, 0, k)] = q.value
        values[name] = _bounded(terms)
        derivatives[name] = _bounded(poly._derivative(terms, 3, _ONE))

    checks = []
    work = [_MAX_MONOMIAL_OPERATIONS]
    for declaration in (*model.residuals, *model.constraints):
        expression = _substitute(declaration.expression, values, lambda expr: derivatives[expr.state], work)
        coordinates = {}
        if type(declaration) is pm.ResidualDeclaration:
            family, scope = declaration.family, "whole closed interval"
        else:
            family = pm._constraint_kind(declaration)
            time = declaration.at["t"].reference_value
            expression = _at_time(expression, time, domain.lower.reference_value)
            scope = "time-domain start" if family == "initial" else "declared event time"
            if family == "event":
                coordinates["time_s"] = format_q(time)
        checks.append({
            "name": declaration.name, "family": family, "scope": scope, **coordinates,
            "residual_dimension_si": list(infos[declaration.name].dimension),
            "residual_coefficients": _coefficients(expression), "satisfied": not expression,
        })
    valid = all(item["satisfied"] for item in checks)
    exchange_evidence = {}
    if model.couplings:
        exchange_checks, supplied = _verify_exchanges(model, packet, values, domain.lower.reference_value)
        exchange_evidence = {
            "coupling_checks": exchange_checks,
            "supplied_couplings": supplied,
            "coupling_scope": "exact signed flux checks at declared exchange times",
        }
        valid = valid and all(item["satisfied"] for item in exchange_checks)
    return {
        "status": "LOCAL_DECISION_VERIFIED" if valid else "REJECTED",
        "verification_scope": "exact polynomial candidate on the complete declared real time interval",
        "request_sha256": raw_digest(request), "model_source_sha256": model.source_sha256,
        "model_digest": pm.model_digest(model), "candidate_sha256": raw_digest(raw),
        "candidate_id": packet["candidate_id"], "closed_interval_s": interval, "time_origin_s": interval[0],
        "coefficient_basis": "ascending powers of elapsed SI seconds from time_origin_s",
        "state_time_derivatives_si": {name: _coefficients(p) for name, p in derivatives.items()},
        "checks": checks, **exchange_evidence,
        "candidate_satisfies_equations_on_interval": valid,
        "derivatives_computed_from_candidate": True, "native_proof_established": False,
        "uniqueness_established": False, "empirical_qualification_established": False,
        "physical_qualification_established": False,
    }


def _field_terms(rows, state, domains, indices):
    _need(type(rows) is list and len(rows) <= _MAX_FIELD_TERMS, "PHYSICAL_POLYNOMIAL_LIMIT",
          "A field may supply at most 256 sparse monomials; the empty list denotes zero")
    terms, seen = {}, set()
    for row in rows:
        _need(type(row) is dict and set(row) == {"powers", "coefficient"}, "PHYSICAL_POLYNOMIAL_TERM",
              "Each monomial needs ordered axis powers and a dimensioned coefficient")
        powers = row["powers"]
        _need(type(powers) is list and len(powers) == len(domains) and
              all(type(k) is int and 0 <= k <= _MAX_DEGREE for k in powers) and sum(powers) <= _MAX_DEGREE,
              "PHYSICAL_POLYNOMIAL_DEGREE", "Powers must be bounded nonnegative integers, one per axis")
        key = [0] * 4
        dimension = state.dimension
        for k, domain in zip(powers, domains, strict=True):
            key[indices[domain.variable]] = k
            dimension = tuple(s - k*d for s,d in zip(dimension, domain.dimension, strict=True))
        exponent = tuple(key)
        _need(exponent not in seen, "PHYSICAL_POLYNOMIAL_TERM", "Duplicate exponent vector")
        seen.add(exponent)
        coefficient = _quantity(row["coefficient"])
        _need(coefficient.dimension == dimension, "PHYSICAL_POLYNOMIAL_COEFFICIENT_UNIT",
              f"Coefficient of {state.name} at {powers} has inconsistent units")
        if coefficient.value:
            terms[exponent] = coefficient.value
    return _bounded(terms)


def _on_face(p, index, offset):
    """Substitute one fixed SI offset. All free axes remain indeterminates."""
    face = {}
    for powers, coefficient in p.items():
        k = powers[index]
        if k and not offset:
            continue
        exponents = list(powers)
        exponents[index] = 0
        key = tuple(exponents)
        value = coefficient * offset**k
        face[key] = face.get(key, 0) + value
    return _bounded({e:q for e,q in face.items() if q})


def verify_field(model, attachments, request, target):
    """Check polynomial equalities for every real point in the declared Cartesian box.

    Monomials use SI coordinate differences from each lower endpoint. Coefficients
    have units [state] / product([axis]^power). Initial and boundary equations
    restrict only their specified coordinates. A zero coefficient dictionary is
    equivalent to polynomial identity on all remaining nondegenerate intervals.
    """
    infos = pm.validate_model(model)
    indices = {name: i for i, name in enumerate(("x", "y", "z", "t"))}
    axes = [d.variable for d in model.domains]
    _need(bool(set(axes) - {"t"}) and set(axes) <= set(indices) and not model.couplings and not model.predicates and
          all(c.tolerance is None and type(c) in (pm.InitialConstraint, pm.BoundaryConstraint) for c in model.constraints),
          "PHYSICAL_UNSUPPORTED_POLYNOMIAL_MODEL", "Expected a Cartesian box with exact initial or boundary equalities")
    box = {d.variable: [format_q(d.lower.value), format_q(d.upper.value)] for d in model.domains}
    basis = {"model": model.model_id, "model_source_sha256": model.source_sha256, "axes": axes, "closed_box_si": box}
    _need(target == {"format": FIELD_REQUEST_FORMAT, **basis}, "PHYSICAL_POLYNOMIAL_REQUEST",
          "The request must name the exact source, axis order and complete SI box")
    raw, packet = _candidate_attachment(attachments, model.model_id, FIELD_CANDIDATE_FORMAT)
    _need(set(packet) == {"format","candidate_id","states",*basis}
          and all(packet[k] == v for k,v in basis.items()) and type(packet["candidate_id"]) is str
          and re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.-]{0,127}", packet["candidate_id"]),
          "PHYSICAL_POLYNOMIAL_CANDIDATE", "The polynomial field must name the same source, axes and box")
    _need(type(packet["states"]) is dict and set(packet["states"]) == {s.name for s in model.states},
          "PHYSICAL_POLYNOMIAL_FIELDS", "Supply every declared state field")
    domains = {d.variable: d for d in model.domains}
    values = {d.variable: poly._add(poly._constant(d.lower.value), poly._variable(indices[d.variable]))
              for d in model.domains}
    values.update({p.name: poly._constant(p.value.value) for p in model.parameters})
    values.update({s.name: _field_terms(packet["states"][s.name], s, model.domains, indices) for s in model.states})
    derivatives = {}

    def derivative(expr):
        if expr not in derivatives:
            result = values[expr.state]
            for _ in range(expr.order):
                result = _bounded(poly._derivative(result, indices[expr.variable], _ONE))
            derivatives[expr] = result
        return derivatives[expr]

    checks, work = [], [_MAX_MONOMIAL_OPERATIONS]
    for declaration in (*model.residuals, *model.constraints):
        residual = _substitute(declaration.expression, values, derivative, work)
        fixed = {} if type(declaration) is pm.ResidualDeclaration else declaration.at
        for axis, point in fixed.items():
            residual = _on_face(residual, indices[axis], point.value - domains[axis].lower.value)
        checks.append({
            "name": declaration.name,
            "family": declaration.family if type(declaration) is pm.ResidualDeclaration else pm._constraint_kind(declaration),
            "fixed_coordinates_si": {axis:format_q(q.value) for axis,q in fixed.items()},
            "free_axes": [axis for axis in axes if axis not in fixed],
            "residual_dimension_si": list(infos[declaration.name].dimension),
            "residual_coefficients": [{"powers":[key[indices[axis]] for axis in axes], "value":format_q(value)}
                                      for key,value in sorted(residual.items())],
            "satisfied": not residual,
        })
    passed = all(check["satisfied"] for check in checks)
    return {
        "status": "LOCAL_DECISION_VERIFIED" if passed else "REJECTED",
        "verification_scope": "exact polynomial fields over the complete declared Cartesian box and its specified faces",
        "request_sha256": raw_digest(request), "model_source_sha256": model.source_sha256,
        "model_digest": pm.model_digest(model), "candidate_sha256": raw_digest(raw), "candidate_id": packet["candidate_id"],
        "axes": axes, "closed_box_si": box, "coefficient_basis": "powers of SI offsets from each lower endpoint",
        "checks": checks, "candidate_satisfies_equations_on_box": passed, "derivatives_computed_from_candidate": True,
        "native_proof_established": False, "uniqueness_established": False, "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
