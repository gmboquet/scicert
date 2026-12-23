"""Solve autonomous affine balances and enclose the continuous solution.

For y' = Ay+b and local polynomial p of order m, the residual is
-s**m A**m f(y_n)/m!. The induced norm of exp(As) is at most
exp(mu*s) for the logarithmic matrix norm mu. Integrating the defect
bounds every point of the step, including the endpoint.
"""
from dataclasses import replace
from fractions import Fraction as Q
from math import factorial

from .. import physical_models as pm
from ..ast import LanguageError
from ..physical_affine import linearize
from ..physical_source import lower_model


def require(ok, message, node=None):
    if not ok:
        if node is not None:
            raise LanguageError("STUDY_CONTRACT", message, node.span)
        raise LanguageError("STUDY_CONTRACT", message)


def bounded(value):
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
            "Exact arithmetic limit reached. Use smaller coefficients or fewer steps")
    return value


def wire(q):
    return f"{q.numerator}/{q.denominator}"


def prepare(source, block, inputs):
    """Bind declared forcings, then use the physical language's unit and model checks."""
    members, used = [], set()
    for item in block["members"]:
        if item.kind == "property":
            require(item["name"] in {"domain", "initial"}, "Unsupported model property", item)
        if item.kind == "model_variable" and item["role"] == "input":
            name = item["name"]
            require(name in inputs and item["value"] is None, "Bind each forcing exactly once", item)
            used.add(name)
            item = replace(item, fields={**item.fields, "role": "parameter", "value": inputs[name]})
        members.append(item)
    require(used == inputs.keys(), "Experiment inputs must match the model's external forcings", block)
    model = lower_model(source, replace(block, fields={**block.fields, "members": members}))
    require(len(model.domains) == 1 and model.time_variable == "t" and not model.predicates,
            "Use one bounded time interval and explicit balance equations", block)
    names = [x.name for x in model.states]
    require(1 <= len(names) <= 12 and len({x.dimension for x in model.states}) == 1,
            "Use 1 to 12 states of a common physical dimension", block)
    require(model.domains[0].lower.reference_value < model.domains[0].upper.reference_value,
            "The experiment must cover a positive time interval")
    fixed = {x.name: x.value.reference_value for x in model.parameters}
    initial, rates, identities = {}, {}, {}
    for condition in model.constraints:
        expr = condition.expression
        constant, terms = linearize(expr.right, fixed, (), pm.DEFAULT_LIMITS)
        require(not terms and expr.left.name not in initial, "Initial state must be unambiguous")
        initial[expr.left.name] = constant
    require(initial.keys() == set(names), "An initial value is required for each state", block)
    by_name = {m["name"]: m for m in block["members"] if m.kind == "equation"}

    def lower(expr, rule):
        try:
            return linearize(expr, fixed, names, pm.DEFAULT_LIMITS)
        except LanguageError as error:
            source = by_name.get(rule.name, block)
            message = f"{rule.name}: {error.message}"
            if error.code == "PHYSICAL_NON_AFFINE_EXPRESSION":
                message += ". For nonlinear rates use enclosed-study/v1"
            raise LanguageError(error.code, message, source.span) from error

    for rule in model.residuals:
        expr = rule.expression
        if type(expr.left) is pm.Derivative:
            target = expr.left.state
            require(target not in rates and expr.left.variable == "t" and expr.left.order == 1,
                    "Use one first-order time derivative per state")
            rates[target] = lower(expr.right, rule)
        else:
            identities[rule.name] = lower(expr, rule)
    require(rates.keys() == set(names), "Each state needs a balance of the form dt(state) == rate")
    require(identities, "Declare at least one independent algebraic balance to check", block)
    return model, names, initial, rates, identities


def apply(terms, vector):
    return bounded(sum((bounded(a * vector[name]) for name, a in terms.items()), Q(0)))


def invariants(names, initial, rates, identities):
    """For g(y)=c+Cy, require g(y0)=0 and C(Ay+b)=0 identically."""
    checks = {}
    for label, (offset, row) in identities.items():
        require(row, "A constant equality cannot serve as a balance")
        start = bounded(offset + apply(row, initial))
        drift = apply(row, {key: value for key, (value, _) in rates.items()})
        slopes = {j: apply(row, {i: terms.get(j, Q(0)) for i, (_, terms) in rates.items()})
                  for j in names}
        checks[label] = {"initial_residual": wire(start), "drift": wire(drift),
                         "coefficients": {j: wire(v) for j, v in slopes.items()},
                         "preserved": not start and not drift and not any(slopes.values())}
    return checks


def logarithmic_growth_rate(names, rates):
    # Taking the smaller logarithmic norm is valid because either vector norm
    # bounds every component. The defect must use the same norm throughout.
    rows = [[rates[i][1].get(j, Q(0)) for j in names] for i in names]

    def measure(matrix):
        return max(sum((x if i == j else abs(x) for j, x in enumerate(row)), Q(0))
                   for i, row in enumerate(matrix))

    one, inf = measure(zip(*rows)), measure(rows)
    return ("one" if one < inf else "infinity"), max(Q(0), min(one, inf))


def growth_bound(names, rates, h):
    norm, rate = logarithmic_growth_rate(names, rates)
    z = bounded(h * rate)
    require(z < 1, "The growth bound requires a smaller initial timestep")
    return norm, bounded(1 / (1 - z))


def taylor_step(names, current, rates, h, order):
    """Return the exact step and coefficients of the affine modified equation."""
    slope = {i: bounded(rates[i][0] + apply(rates[i][1], current)) for i in names}
    second = {i: apply(rates[i][1], slope) for i in names}
    defect = second if order == 1 else {i: apply(rates[i][1], second) for i in names}
    closing = {i: bounded(current[i] + h * slope[i] + (h*h*second[i]/2 if order == 2 else 0))
               for i in names}
    return closing, slope, second, defect


def integrate(names, initial, rates, duration, steps, order):
    require(type(order) is int and order in (1, 2) and type(steps) is int and 1 <= steps <= 256,
            "Invalid integration order or step count")
    require(type(duration) in (int, Q) and duration > 0, "Require exact positive duration")
    duration = Q(duration)
    h = bounded(duration / steps)
    norm, growth = growth_bound(names, rates, h)
    trace, error = [], Q(0)
    current = dict(initial)

    for _ in range(steps):
        current, _, _, defect = taylor_step(names, current, rates, h, order)
        magnitudes = [abs(v) for v in defect.values()]
        size = sum(magnitudes, Q(0)) if norm == "one" else max(magnitudes)
        local = bounded(size * h ** (order + 1) / factorial(order + 1))
        error = bounded(growth * (error + local))
        trace.append((current, error))
    return trace, {"steps": steps, "step_s": wire(h), "norm": norm, "growth_upper": wire(growth),
                   "max_error_upper_si": wire(error),
                   "final_state_si": {i: wire(x) for i, x in current.items()}}


def first_passage(trace, state, initial, rates, start, stop, level):
    """Enclose the first time the continuous solution meets or exceeds level.

    The control points of a quadratic on [0,h] are p(0), p(0)+h*p'(0)/2
    and p(h). Their convex hull also works for a linear interpolant. The
    whole-step error bound covers any interior maximum and either endpoint.
    """
    h = (stop - start) / len(trace)
    previous = initial
    offset, row = rates[state]
    earliest = None
    for index, (values, error) in enumerate(trace):
        y0, y1 = previous[state], values[state]
        control = bounded(y0 + h * (offset + apply(row, previous)) / 2)
        if earliest is None and max(y0, control, y1) + error >= level:
            earliest = start + index * h
        if y1 - error >= level:
            end = start + (index + 1) * h
            return {"status": "BRACKETED", "interval_s": [wire(earliest), wire(end)],
                    "width_s": wire(end - earliest)}
        previous = values
    return {"status": "EXCLUDED" if earliest is None else "UNRESOLVED"}
