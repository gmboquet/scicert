"""Original-source-bound feasibility for static and pointwise affine systems."""

from fractions import Fraction

from scicert.core.budget import Budget, Limits
from scicert.core.codec import raw_digest
from scicert.numerics import affine_feasibility, affine_projection
from scicert.numerics.rational import format_q, rational

from . import physical_models as pm
from .ast import LanguageError


REQUEST_FORMAT = "scicert-physical-affine-slice-request/1"
RESULT_FORMAT = "scicert-physical-affine-slice-result/1"
STATIC_REQUEST_FORMAT = "scicert-physical-affine-static-request/1"
STATIC_RESULT_FORMAT = "scicert-physical-affine-static-result/1"
ZERO = Fraction(0)
ONE = Fraction(1)


def linearize(expression, fixed, variables, limits):
    """Reduce a dimension-checked expression to reference-unit affine coordinates."""
    variables = frozenset(variables)

    def bounded(value):
        return pm._check_bits(value, limits, "affine coefficient")

    def scale(form, factor):
        constant, terms = form
        return bounded(constant * factor), (
            {name: bounded(coefficient * factor) for name, coefficient in terms.items()} if factor else {}
        )

    def lower(value):
        kind = type(value)
        if kind is pm.Constant:
            return value.value.reference_value, {}
        if kind is pm.Reference:
            if value.name in fixed:
                return fixed[value.name], {}
            pm._require(value.name in variables, "PHYSICAL_UNKNOWN_REFERENCE", f"Unknown column {value.name}")
            return ZERO, {value.name: ONE}
        if kind is pm.Negate:
            return scale(lower(value.value), -ONE)
        if kind in (pm.Add, pm.Subtract):
            left, terms = lower(value.left)
            right, additions = lower(value.right)
            sign = ONE if kind is pm.Add else -ONE
            for name, coefficient in additions.items():
                combined = bounded(terms.get(name, ZERO) + sign * coefficient)
                if combined:
                    terms[name] = combined
                else:
                    terms.pop(name, None)
            return bounded(left + sign * right), terms
        if kind is pm.Multiply:
            left, right = lower(value.left), lower(value.right)
            pm._require(not (left[1] and right[1]), "PHYSICAL_NON_AFFINE_EXPRESSION",
                        "An affine product requires a constant factor")
            return scale(left, right[0]) if not right[1] else scale(right, left[0])
        if kind is pm.Divide:
            denominator, terms = lower(value.denominator)
            pm._require(not terms, "PHYSICAL_NON_AFFINE_EXPRESSION",
                        "An affine quotient requires a constant denominator")
            pm._require(denominator != 0, "PHYSICAL_ZERO_DIVISION", "An affine quotient denominator is zero")
            return scale(lower(value.numerator), ONE / denominator)
        raise LanguageError("PHYSICAL_NON_AFFINE_EXPRESSION", "Unsupported operation in an affine expression")

    return lower(expression)


def _row_certificate(rows, width, strict, budget):
    if not any(strict):
        witness = affine_feasibility.solve(rows, width, budget=budget)
        key, = witness
        return witness.get("point"), {"kind": key, "values": list(map(format_q, witness[key]))}

    # In reference-unit coordinates each original strict inequality a·x < b
    # becomes a·x + s <= b. A finite set of strict rows has a solution exactly
    # when the augmented closed system has a solution with 0 < s <= 1.
    # The shared slack is a logical device without a physical unit or tolerance.
    augmented = [(a + (ONE if open_bound else ZERO,), b)
                 for (a, b), open_bound in zip(rows, strict, strict=True)]
    augmented.extend([((ZERO,) * width + (-ONE,), ZERO), ((ZERO,) * width + (ONE,), ONE)])
    projection = affine_projection.project_or_exclude(
        augmented, width + 1, ZERO, (ZERO,) * width + (ONE,), budget=budget,
    )
    if "multipliers" in projection:
        return None, {"kind": "strict_slack_relaxation_multipliers",
                      "values": list(map(format_q, projection["multipliers"]))}
    maximum, witness, multipliers = projection["upper"]
    certificate = {"kind": "strict_slack_upper_bound", "maximum": format_q(maximum),
                   "point": list(map(format_q, witness)), "multipliers": list(map(format_q, multipliers))}
    return witness[:width] if maximum > 0 else None, certificate


def verify_slice(model, request, target):
    """Check the requested existential claim at one time, including applicable initials."""
    code = "PHYSICAL_AFFINE_SLICE_REQUEST"
    pm._require(target.keys() == {"format", "model", "model_source_sha256", "time_s", "claim"}
                and target["format"] == REQUEST_FORMAT and target["model"] == model.model_id
                and target["model_source_sha256"] == model.source_sha256
                and target["claim"] in ("feasible", "infeasible") and type(target["time_s"]) is str,
                code, "Select the exact original model, target time and requested claim")
    pm._require(model.predicates and model.time_variable == "t" and len(model.domains) == 1
                and not model.couplings and all(item.family == "algebraic" for item in model.residuals)
                and all(type(item) is pm.InitialConstraint and item.tolerance is None for item in model.constraints),
                "PHYSICAL_UNSUPPORTED_AFFINE_SLICE",
                "Select a single time domain with affine algebraic equations and only exact initial conditions")
    limits = pm.DEFAULT_LIMITS
    time = rational(target["time_s"], max_bits=limits.max_rational_bits)
    domain = model.domains[0]
    pm._require(domain.lower.reference_value <= time <= domain.upper.reference_value,
                "PHYSICAL_DOMAIN", "Requested affine time lies outside the original closed domain")
    return _verify_system(model, request, target, time=time)


def verify_static(model, request, target):
    """Decide a source-declared affine balance over real state coordinates with no clock."""
    pm._require(target.keys() == {"format", "model", "model_source_sha256", "claim"}
                and target["format"] == STATIC_REQUEST_FORMAT and target["model"] == model.model_id
                and target["model_source_sha256"] == model.source_sha256
                and target["claim"] in ("feasible", "infeasible"),
                "PHYSICAL_AFFINE_STATIC_REQUEST", "Select the original clockless model and requested feasibility claim")
    pm._require(not model.domains and model.time_variable is None and not model.constraints and not model.couplings
                and all(item.family in ("algebraic", "constitutive") for item in model.residuals),
                "PHYSICAL_UNSUPPORTED_AFFINE_STATIC", "Select one clockless affine model without sampled constraints")
    return _verify_system(model, request, target, time=None)


def _verify_system(model, request, target, *, time):
    limits = pm.DEFAULT_LIMITS
    infos = pm.validate_model(model, limits=limits)
    fields = model.states
    variables = tuple(item.name for item in fields)
    fixed = {item.name: item.value.reference_value for item in model.parameters}
    if time is not None:
        fixed["t"] = time
    selected = [(item.name, "constitutive" if item.family == "constitutive" else "equation", "==", item.expression)
                for item in model.residuals]
    selected.extend((item.name, "predicate", item.relation, item.difference) for item in model.predicates)
    selected.extend((item.name, "initial", "==", item.expression) for item in model.constraints
                    if item.at["t"].reference_value == time)
    rows, strict, typed_rows = [], [], []
    for name, kind, relation, expression in selected:
        constant, terms = linearize(expression, fixed, variables, limits)
        signs = (ONE, -ONE) if relation == "==" else ((-ONE,) if relation in (">", ">=") else (ONE,))
        for sign in signs:
            coefficients = tuple(sign * terms.get(variable, ZERO) for variable in variables)
            upper = -sign * constant
            rows.append((coefficients, upper))
            strict.append(relation in ("<", ">"))
            typed_rows.append({
                "name": name, "kind": kind, "relation": relation, "orientation": int(sign),
                "dimension_si": list(infos[name].dimension),
                "coefficients_in_si_basis": list(map(format_q, coefficients)),
                "upper_si": format_q(upper), "strict": strict[-1],
            })

    budget = Budget(Limits(nodes=100_000, arithmetic_bits=limits.max_rational_bits, steps=1_000_000))
    point, certificate = _row_certificate(rows, len(variables), strict, budget)
    assignment = None
    if point is not None:
        states = {field.name: pm.Quantity(value, field.dimension) for field, value in zip(fields, point, strict=True)}
        coordinates = {} if time is None else {"t": pm.Quantity(time, pm.TIME)}
        candidate = pm.CandidatePoint(coordinates, states, {})
        for _, _, relation, expression in selected:
            observed = pm._evaluate(expression, candidate, model, limits)
            pm._require(pm.PREDICATE_RELATIONS[relation](observed.reference_value, 0),
                        "PHYSICAL_AFFINE_SLICE_WITNESS", "Affine point disagrees with the typed original expression")
        assignment = {name: pm._q(value) for name, value in states.items()}
    feasible = point is not None
    observed_claim = "feasible" if feasible else "infeasible"
    static = time is None
    mode = "physical_affine_static" if static else "physical_affine_slice"
    return {
        "status": "LOCAL_DECISION_VERIFIED" if observed_claim == target["claim"] else "REJECTED",
        "request_sha256": raw_digest(request),
        "verification_scope": ("declared clockless affine constraints and algebraic equations" if static else
                               "pointwise affine constraints and algebraic equations at one selected original time"),
        mode: {
            "format": STATIC_RESULT_FORMAT if static else RESULT_FORMAT,
            "model": model.model_id, "model_source_sha256": model.source_sha256, "model_digest": model.digest,
            **({} if static else {"time_s": format_q(time)}), "requested_claim": target["claim"],
            "observed_claim": observed_claim, "point": assignment,
            "columns": [{"name": field.name, "dimension_si": list(field.dimension)} for field in fields],
            "rows": typed_rows, "certificate": certificate,
            "continuous_trajectory_established": False, "native_proof_established": False,
        },
    }
