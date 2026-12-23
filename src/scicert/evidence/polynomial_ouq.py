"""Check primal and dual witnesses for continuous polynomial moment problems."""
from collections.abc import Mapping
from fractions import Fraction
from itertools import product
from math import prod
import re

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type, q
from ..core.store import StoredAttachments
from ..numerics.polynomial_bounds import bernstein_bounds
from ..numerics.rational import format_q


FORMAT = "scicert-polynomial-ouq-certificate/1"
MODEL = "scicert-polynomial-ouq-model/1"
REQUEST = "scicert-polynomial-ouq-request/1"
PROFILE = "polynomial-moment-ouq/v1"
MAX_DIMENSION = 3
MAX_DEGREE = 4
MAX_MOMENTS = 16
MAX_ATOMS = 128
MAX_CELLS = 512
ZERO = Fraction()


def _fields(value, names, code):
    require(type(value) is dict and set(value) == set(names), code)


def _vector(value, dimension, code, budget):
    require(type(value) is list and len(value) == dimension, code)
    return tuple(q(entry, budget) for entry in value)


def _interval(value, code, budget):
    lower, upper = _vector(value, 2, code, budget)
    require(lower <= upper, code)
    return lower, upper


def _polynomial(value, dimension, budget):
    require(type(value) is list and len(value) <= 35, "OUQ_POLYNOMIAL")
    terms = {}
    for term in value:
        _fields(term, ("powers", "coefficient"), "OUQ_POLYNOMIAL_TERM")
        powers = term["powers"]
        require(type(powers) is list and len(powers) == dimension
                and all(type(p) is int and 0 <= p <= MAX_DEGREE for p in powers)
                and sum(powers) <= MAX_DEGREE, "OUQ_POLYNOMIAL_DEGREE")
        key = tuple(powers)
        require(key not in terms, "OUQ_DUPLICATE_MONOMIAL")
        terms[key] = q(term["coefficient"], budget)
    return {power: coefficient for power, coefficient in terms.items() if coefficient}


def _evaluate(terms, point, budget):
    result = ZERO
    for powers, coefficient in terms.items():
        for value, degree in zip(point, powers, strict=True):
            if degree:
                coefficient = budget.fraction(coefficient * value ** degree)
        result = budget.fraction(result + coefficient)
    return result


def _model(raw, budget):
    model = decode(raw, budget.limits)
    _fields(model, ("format", "domain", "objective_type", "objective", "moments"), "OUQ_MODEL_FIELDS")
    require(model["format"] == MODEL, "OUQ_MODEL_FORMAT")
    raw_domain = model["domain"]
    require(type(raw_domain) is list and 1 <= len(raw_domain) <= MAX_DIMENSION, "OUQ_DOMAIN")
    domain = [_interval(axis, "OUQ_DOMAIN", budget) for axis in raw_domain]
    require(all(lo < hi for lo, hi in domain), "OUQ_DOMAIN")
    dimension = len(domain)
    objective = _polynomial(model["objective"], dimension, budget)
    raw_moments = model["moments"]
    require(type(raw_moments) is list and 1 <= len(raw_moments) <= MAX_MOMENTS, "OUQ_MOMENTS")
    moments, bands = [], []
    for moment in raw_moments:
        _fields(moment, ("polynomial", "expectation"), "OUQ_MOMENT_FIELDS")
        moments.append(_polynomial(moment["polynomial"], dimension, budget))
        bands.append(_interval(moment["expectation"], "OUQ_MOMENT_BAND", budget))
    return model["objective_type"], domain, objective, moments, bands


def _primal(atoms, domain, polynomials, budget):
    require(type(atoms) is list and 1 <= len(atoms) <= MAX_ATOMS, "OUQ_PRIMAL_ATOMS")
    total = ZERO
    values = [ZERO for _ in polynomials]
    for atom in atoms:
        _fields(atom, ("point", "mass"), "OUQ_PRIMAL_ATOM_FIELDS")
        point = _vector(atom["point"], len(domain), "OUQ_PRIMAL_POINT", budget)
        require(all(lo <= value <= hi for value, (lo, hi) in zip(point, domain, strict=True)),
                "OUQ_PRIMAL_SUPPORT")
        mass = q(atom["mass"], budget)
        require(0 < mass <= 1, "OUQ_PRIMAL_MASS")
        total = budget.fraction(total + mass)
        for index, polynomial in enumerate(polynomials):
            weighted_value = budget.fraction(mass * _evaluate(polynomial, point, budget))
            values[index] = budget.fraction(values[index] + weighted_value)
    require(total == 1, "OUQ_PRIMAL_NORMALIZATION")
    return values


def _partition(cuts, domain, budget):
    require(type(cuts) is list and len(cuts) == len(domain), "OUQ_PARTITION")
    axes = []
    for raw, (lo, hi) in zip(cuts, domain, strict=True):
        require(type(raw) is list and len(raw) < MAX_CELLS, "OUQ_PARTITION")
        points = [lo, *(q(entry, budget) for entry in raw), hi]
        require(all(a < b for a, b in zip(points, points[1:])), "OUQ_PARTITION")
        axes.append(list(zip(points, points[1:])))
    count = prod(map(len, axes))
    require(count <= MAX_CELLS, "RESOURCE_LIMIT", "OUQ partition exceeds the cell limit")
    return axes, count


def _dual_polynomial(intercept, multipliers, objective, moments, dimension, budget):
    residual = {powers: -value for powers, value in objective.items()}
    origin = (0,) * dimension
    residual[origin] = budget.fraction(residual.get(origin, ZERO) + intercept)
    for multiplier, moment in zip(multipliers, moments, strict=True):
        for powers, coefficient in moment.items():
            term = budget.fraction(multiplier * coefficient)
            residual[powers] = budget.fraction(residual.get(powers, ZERO) + term)
    return {powers: value for powers, value in residual.items() if value}


def _global_sign(residual, axes, budget):
    lower = None
    for box in product(*axes):
        budget.tick()
        bound, _ = bernstein_bounds(residual, box, budget)
        lower = bound if lower is None else min(lower, bound)
        if bound < 0:
            center = tuple(budget.fraction((lo + hi) / 2) for lo, hi in box)
            for point in (center, *product(*box)):
                value = _evaluate(residual, point, budget)
                if value < 0:
                    return None, {
                        "point": [format_q(x) for x in point],
                        "dual_minus_objective": format_q(value),
                    }
    return lower, None


def verify_polynomial_ouq(source, *, request, attachments, budget=None):
    """Recompute a global bracket over all probability laws on the declared box."""
    budget = budget or Budget()
    require(type(source) is bytes and type(request) is bytes, "OUQ_ORIGINAL_BYTES")
    packet, claim = (decode(raw, budget.limits) for raw in (source, request))
    _fields(packet, ("format", "model_sha256", "primal", "dual"), "OUQ_CERTIFICATE_FIELDS")
    _fields(claim, ("format", "model_sha256", "objective_type", "maximum_upper", "maximum_gap"),
            "OUQ_REQUEST_FIELDS")
    require(packet["format"] == FORMAT and claim["format"] == REQUEST, "OUQ_FORMAT")
    model_digest = claim["model_sha256"]
    require(type(model_digest) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", model_digest)
            and packet["model_sha256"] == model_digest, "OUQ_MODEL_BINDING")
    require(isinstance(attachments, (Mapping, StoredAttachments)), "OUQ_MODEL_REQUIRED")
    if isinstance(attachments, StoredAttachments):
        raw = attachments.get_bounded(model_digest, budget.limits.bytes)
    else:
        raw = attachments.get(model_digest)
    require(type(raw) is bytes and len(raw) <= budget.limits.bytes, "OUQ_MODEL_REQUIRED")
    require(raw_digest(raw) == model_digest, "OUQ_MODEL_BINDING")
    objective_type, domain, objective, moments, bands = _model(raw, budget)
    require(measure_type(objective_type) == measure_type(claim["objective_type"]), "OUQ_OBJECTIVE_TYPE")
    maximum_upper, maximum_gap = (q(claim[key], budget) for key in ("maximum_upper", "maximum_gap"))
    require(maximum_gap >= 0, "OUQ_REQUEST_GAP")
    feasible, *observed_moments = _primal(packet["primal"], domain, [objective, *moments], budget)
    require(all(lo <= value <= hi for value, (lo, hi) in zip(observed_moments, bands, strict=True)),
            "OUQ_PRIMAL_MOMENT")

    dual = packet["dual"]
    _fields(dual, ("intercept", "multipliers", "cuts"), "OUQ_DUAL_FIELDS")
    intercept = q(dual["intercept"], budget)
    multipliers = _vector(dual["multipliers"], len(moments), "OUQ_DUAL_MULTIPLIERS", budget)
    axes, count = _partition(dual["cuts"], domain, budget)
    residual = _dual_polynomial(intercept, multipliers, objective, moments, len(domain), budget)
    lower, violation = _global_sign(residual, axes, budget)
    result = {
        "source_sha256": raw_digest(source),
        "request_sha256": raw_digest(request),
        "model_sha256": model_digest,
        "objective_type": objective_type,
        "scope": "all-probability-laws-on-the-declared-compact-box-with-polynomial-moment-bands",
        "feasible_lower": format_q(feasible),
        "primal_moments": [format_q(value) for value in observed_moments],
        "global_upper": None,
        "duality_gap": None,
        "global_upper_certified": False,
        "optimality_established": False,
        "request_met": False,
        "kernel_checked": False,
        "empirical_qualification": "NOT_ESTABLISHED",
        "qualification_status": "NOT_QUALIFIED",
    }
    if violation is not None:
        return {**result, "status": "REJECTED", "reason": "DUAL_POINT_VIOLATION", "counterexample": violation}
    if lower < 0:
        return {**result, "status": "OPEN", "reason": "DUAL_SIGN_UNRESOLVED",
                "residual_bernstein_lower": format_q(lower)}

    upper = intercept
    for multiplier, (lo, hi) in zip(multipliers, bands, strict=True):
        extremum = budget.fraction(multiplier * (hi if multiplier >= 0 else lo))
        upper = budget.fraction(upper + extremum)
    gap = budget.fraction(upper - feasible)
    require(gap >= 0, "OUQ_DUALITY_GAP")
    met = upper <= maximum_upper and gap <= maximum_gap
    return {
        **result,
        "status": "BOUND_VERIFIED" if met else "REJECTED",
        "global_upper": format_q(upper),
        "duality_gap": format_q(gap),
        "global_upper_certified": True,
        "optimality_established": gap == 0,
        "checked_cells": count,
        "residual_bernstein_lower": format_q(lower),
        "request_met": met,
        **({} if met else {"reason": "OUQ_REQUEST_LIMIT"}),
    }
