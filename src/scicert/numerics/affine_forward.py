"""Exact observations of a staged, coupled affine difference equation.

Each state is an affine function of one shared dimensionless vector. A stage
specifies a simultaneous update x' = A x + B(1, z). Its step is the elapsed
physical time per update; B is the increment per step.
"""
from fractions import Fraction
import re

from ..core.errors import require
from ..core.measures import unit
from ..core.types import unit_type
from .rational import rational


FORMAT = "scicert-affine-dynamics/1"
ZERO = Fraction(0)


def _fields(doc, keys):
    require(type(doc) is dict and doc.keys() == set(keys), "AFFINE_FORWARD_FIELDS")


def _label(name):
    return type(name) is str and 0 < len(name) <= 160 and name.strip() == name


def _number(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _forms(doc, states, axes, budget):
    """Rows are constant followed by one coefficient per registered axis."""
    _fields(doc, states)
    columns = {name: index for index, name in enumerate(axes, start=1)}
    forms = []
    for state in states:
        expression = doc[state]
        _fields(expression, ("constant", "coefficients"))
        terms = expression["coefficients"]
        require(type(terms) is dict and terms.keys() <= columns.keys(), "AFFINE_FORWARD_AXIS")
        row = {0: _number(expression["constant"], budget)}
        row.update({columns[name]: _number(terms[name], budget) for name in sorted(terms)})
        forms.append({j: v for j, v in row.items() if v})
    return forms


def _transition(doc, states, types, budget):
    _fields(doc, states)
    columns = {state: j for j, state in enumerate(states)}
    transition = []
    for dest in states:
        row = doc[dest]
        require(type(row) is dict and row.keys() <= types.keys(), "AFFINE_FORWARD_TRANSITION")
        coeffs = {}
        for src in sorted(row):
            entry = row[src]
            _fields(entry, ("value", "dimension"))
            dimension = unit_type(entry["dimension"])
            require(dimension == tuple(d-s for d, s in zip(types[dest][1], types[src][1], strict=True)),
                    "AFFINE_FORWARD_COEFFICIENT_UNIT")
            value = _number(entry["value"], budget)
            if value:
                coeffs[columns[src]] = value
        transition.append(coeffs)
    return transition


def _product(matrix, rows, budget, *, increment=None):
    """Multiply sparse rational rows, optionally adding an affine increment."""
    result = []
    for i, row in enumerate(matrix):
        total = {} if increment is None else dict(increment[i])
        budget.tick(1 + len(total) + len(row))
        for k, weight in row.items():
            for j, value in rows[k].items():
                new = budget.fraction(total.get(j, ZERO) + budget.fraction(weight * value))
                if new:
                    total[j] = new
                else:
                    total.pop(j, None)
        result.append(total)
    return result


def _advance(budget, powers, forms, steps):
    # If T(x) = Ax+B, then T²(x) = A²x + AB+B. Every power acts on the same z.
    bit = 0
    while steps:
        if bit == len(powers):
            a, b = powers[-1]
            powers.append((_product(a, a, budget), _product(a, b, budget, increment=b)))
        if steps & 1:
            a, b = powers[bit]
            forms = _product(a, forms, budget, increment=b)
        steps >>= 1
        bit += 1
    return forms


def evaluate(model, axes, probes, budget):
    """Evaluate timed probes in physical reference units, in the caller's axis order."""
    _fields(model, ("format", "states", "supports", "time_unit", "time_datum", "start", "initial", "stages"))
    datum = model["time_datum"]
    require(model["format"] == FORMAT and model["time_unit"] == "s" and type(datum) is str
            and re.fullmatch(r"sha256:[0-9a-f]{64}", datum), "AFFINE_FORWARD_CLOCK")
    charts = model["states"]
    require(type(charts) is dict and 1 <= len(charts) <= 64 and all(_label(k) for k in charts),
            "AFFINE_FORWARD_STATES")
    require(isinstance(axes, (tuple, list)) and len(axes) <= 64 and all(_label(k) for k in axes)
            and len(set(axes)) == len(axes), "AFFINE_FORWARD_AXIS")
    states = sorted(charts)
    supports = model["supports"]
    _fields(supports, states)
    require(all(_label(v) for v in supports.values()), "AFFINE_FORWARD_SUPPORT")
    types = {}
    for state in states:
        kind, scale, offset = unit(charts[state], budget)
        require(kind[0] == "difference" and scale == 1 and offset == 0, "AFFINE_FORWARD_STATE_UNIT")
        types[state] = kind
    forms = _forms(model["initial"], states, axes, budget)
    start = _number(model["start"], budget)
    require(type(probes) is dict and probes, "AFFINE_FORWARD_PROBES")
    by_time = {}
    for label, probe in probes.items():
        _fields(probe, ("state", "support", "time", "time_datum"))
        state = probe["state"]
        require(_label(state) and state in types, "AFFINE_FORWARD_PROBE_STATE")
        require(probe["time_datum"] == datum and probe["support"] == supports[state], "AFFINE_FORWARD_PROBE_BINDING")
        at = _number(probe["time"], budget)
        by_time.setdefault(at, []).append((label, states.index(state)))
    times = sorted(by_time)
    require(times[0] >= start, "AFFINE_FORWARD_PROBE_TIME")
    stages = model["stages"]
    require(type(stages) is list and stages, "AFFINE_FORWARD_STAGES")
    schedule = []
    end = start
    for stage in stages:
        _fields(stage, ("step", "count", "transition", "increment"))
        step, count = _number(stage["step"], budget), stage["count"]
        require(step > 0 and type(count) is int and 0 < count < 2**63, "AFFINE_FORWARD_STAGE_TIME")
        end = budget.fraction(end + budget.fraction(step * count))
        schedule.append((stage, step, count, end))
    require(times[-1] <= end, "AFFINE_FORWARD_PROBE_TIME")
    results = {}
    cursor = 0
    for stage, step, count, end in schedule:
        powers = [(_transition(stage["transition"], states, types, budget),
                   _forms(stage["increment"], states, axes, budget))]
        knot = 0
        while cursor < len(times) and times[cursor] <= end:
            at = times[cursor]
            index = budget.fraction(budget.fraction(at-start) / step)
            require(index.denominator == 1, "AFFINE_FORWARD_PROBE_KNOT")
            forms = _advance(budget, powers, forms, index.numerator-knot)
            knot = index.numerator
            for label, pos in by_time[at]:
                form = forms[pos]
                results[label] = (types[states[pos]], form.get(0, ZERO),
                                  tuple(form.get(j, ZERO) for j in range(1, len(axes)+1)))
            cursor += 1
        if cursor < len(times):
            forms = _advance(budget, powers, forms, count-knot)
        start = end
    return results
