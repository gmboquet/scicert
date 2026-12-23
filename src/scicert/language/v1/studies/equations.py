"""Compile smooth, dimensioned expressions once for both interval and derivative evaluation."""
from collections import defaultdict
from fractions import Fraction as Q
from operator import add, sub, mul, truediv

from ..ast import LanguageError
from ..physical_source import _literal, _record
from ..types import unit_info
from .balance import require
from .enclosure import Jet, Unresolved, advance, point
from .experiment import fields

TIME = unit_info("s")[0]
LENGTH = unit_info("m")[0]
SCALAR = (0,) * len(TIME)
OPS = {"+": add, "-": sub, "*": mul, "/": truediv}


def dimension(node):
    term = node["type"]
    require(term["name"] == "Quantity" and len(term["args"]) == 1 and type(term["args"][0]) is str,
            'Use Quantity<"1"> or specify a physical unit', node)
    try:
        return unit_info(term["args"][0])[0]
    except LanguageError as error:
        raise LanguageError(error.code, error.message, term.span) from error


def combine(a, b, op):
    return tuple(op(x, y) for x, y in zip(a, b, strict=True))


def expression(node, dims, expected=None):
    """Return the dimension and a pure evaluator with the original operation location."""
    def lower(n):
        if n.kind in {"number", "quantity"}:
            literal = _literal(n)
            value = point(literal.reference_value)
            return literal.dimension, lambda env: Jet(value, point(0)) if isinstance(env.get("t"), Jet) else value
        if n.kind == "name":
            key = n["name"]
            require(key in dims, "Unknown or unavailable quantity " + key, n)
            return dims[key], lambda env: env[key]
        if n.kind == "unary" and n["op"] in {"+", "-"}:
            dim, fn = lower(n["operand"])
            return dim, fn if n["op"] == "+" else lambda env: -fn(env)
        require(n.kind == "binary" and n["op"] in {"+", "-", "/", "*", "^"},
                "Use smooth arithmetic with literal integer powers", n)
        a, left = lower(n["left"])
        op = n["op"]
        if op == "^":
            power = _literal(n["right"])
            k = int(power.reference_value)
            require(power.dimension == SCALAR and k == power.reference_value and -8 <= k <= 8,
                    "Use an integer exponent from -8 to 8", n["right"])
            dim = tuple(k*x for x in a)
            def apply(env):
                return left(env) ** k
        else:
            b, right = lower(n["right"])
            if op in {"+", "-"}:
                require(a == b, "Incompatible dimensions for addition or subtraction", n)
                dim = a
            else:
                dim = combine(a, b, add if op == "*" else sub)
            def apply(env):
                return OPS[op](left(env), right(env))

        def evaluate(env):
            try:
                return apply(env)
            except Unresolved as error:
                if not hasattr(error, "span"):
                    error.span = n.span
                raise

        return dim, evaluate

    dim, fn = lower(node)
    require(all(-127 <= e <= 127 for e in dim), "Dimension exponent out of range", node)
    require(expected is None or dim == expected,
            f"Dimension mismatch. Expected SI exponents {expected}, got {dim}", node)
    return dim, fn


def _key(n):
    if n.kind == "name":
        return n["name"]
    if n.kind in {"number", "quantity"}:
        return _literal(n).reference_value
    if n.kind == "unary":
        return n["op"], _key(n["operand"])
    return n["op"], _key(n["left"]), _key(n["right"])


def _sum(n, factor, terms):
    """Collect signed terms. Only cancel structurally identical nonlinear fluxes."""
    if n.kind == "binary" and n["op"] in {"+", "-"}:
        _sum(n["left"], factor, terms)
        _sum(n["right"], factor if n["op"] == "+" else -factor, terms)
    elif n.kind == "unary":
        _sum(n["operand"], factor if n["op"] == "+" else -factor, terms)
    elif n.kind in {"number", "quantity"}:
        terms[None] += factor * _literal(n).reference_value
    else:
        terms[_key(n)] += factor


def check_law(law, dims, initial, rates):
    """Check g(y(0))=0 and dg/dt=0 as identities for every admissible input."""
    dim, _ = expression(law["left"], dims)
    expression(law["right"], dims, dim)
    terms, start, drift = (defaultdict(Q) for _ in range(3))
    _sum(law["left"], 1, terms)
    _sum(law["right"], -1, terms)
    require(any(terms.get(k) for k in initial), "Inventory must involve a state", law)
    for key, factor in terms.items():
        require(key is None or isinstance(key, str), "Use signed sums of states and constants for inventories", law)
        if key in initial:
            _sum(initial[key], factor, start)
            _sum(rates[key], factor, drift)
        else:
            start[key] += factor
    for label, residual in (("initial condition", start), ("time derivative", drift)):
        if any(residual.values()):
            raise LanguageError("STUDY_CONSERVATION",
                                f'{law["name"]} fails cancellation in the {label}. Check paired fluxes and signs',
                                law.span)


class System:
    def __init__(self, block):
        self.block = block
        self.inputs, self.parameters, self.outputs = {}, {}, {}
        self.states, self.boundaries, self.rates = {}, {}, {}
        props, equations, names = {}, [], {"t", "dt"}
        for m in block["members"]:
            key = m["name"]
            require(key not in names, "Duplicate or reserved model name " + key, m)
            names.add(key)
            if m.kind == "property":
                require(key in {"initial", "domain", "boundaries"}, "Unknown model property " + key, m)
                props[key] = m["value"]
            elif m.kind == "equation":
                equations.append(m)
            else:
                require(m.kind == "model_variable", "Expected a typed field or an equation", m)
                role = m["role"]
                if role == "state":
                    self.states[key] = dimension(m)
                elif role == "input":
                    require(m["value"] is None, "Bind inputs through unknowns or a solid", m)
                    self.inputs[key] = dimension(m)
                else:
                    require(m["value"] is not None, "Give a defining expression", m)
                    target = self.parameters if role == "parameter" else self.outputs
                    target[key] = m
        require(self.outputs and len(self.states) <= 16, "Use at least one output and at most 16 states", block)
        dims = dict(self.inputs)
        for name, entry in self.parameters.items():
            dims[name], self.parameters[name] = expression(entry["value"], dims, dimension(entry))
        constants = dict(dims)
        self.initial, self.laws = {}, {}
        self.start = self.end = Q(0)
        if self.states:
            require({"domain", "initial"} <= props.keys(), "Give a time domain and all initial conditions", block)
            domain = fields(props["domain"], "start end")
            values = [_literal(domain[k]) for k in ("start", "end")]
            require(all(v.dimension == TIME for v in values), "Expected time limits", props["domain"])
            self.start, self.end = [v.reference_value for v in values]
            require(self.start < self.end, "Expected increasing time limits", props["domain"])
            initial = _record(props["initial"])
            require(initial.keys() == self.states.keys(), "Supply every initial state exactly once", props["initial"])
            self.initial = {k: expression(n, dims, self.states[k])[1] for k, n in initial.items()}
            dims.update(t=TIME)
            dims.update(self.states)
        else:
            require(not props and not equations, "Static studies use parameters and outputs only", block)
        if "boundaries" in props:
            faces = _record(props["boundaries"])
            pairs = [(a+"_min", a+"_max") for a in "xyz" if a+"_min" in faces]
            require(pairs and {face for pair in pairs for face in pair} == faces.keys(),
                    "Use paired x_min, x_max faces or y and z pairs", props["boundaries"])
            for lo, hi in pairs:
                require(not {lo, hi} & names, "A boundary name conflicts with another field", props["boundaries"])
                self.boundaries[lo, hi] = (expression(faces[lo], dims, LENGTH)[1],
                                           expression(faces[hi], dims, LENGTH)[1], faces[hi].span)
                dims[lo] = dims[hi] = LENGTH
        self.dimensions = {}
        for name, entry in self.outputs.items():
            dim, fn = expression(entry["value"], dims, dimension(entry))
            dims[name] = self.dimensions[name] = dim
            self.outputs[name] = fn
        rates, laws = {}, []
        for rule in equations:
            lhs = rule["left"]
            if lhs.kind != "call":
                laws.append(rule)
                continue
            args = lhs["arguments"]
            require(lhs["callee"].get("name") == "dt" and lhs["callee"].kind == "name"
                    and len(args) == 1 and args[0]["name"] is None and args[0]["value"].kind == "name",
                    "Use dt(state) on the left of each rate", lhs)
            key = args[0]["value"]["name"]
            require(key in self.states and key not in rates, "Unknown state or repeated rate", lhs)
            rates[key] = rule["right"]
            self.rates[key] = expression(rule["right"], dims, combine(self.states[key], TIME, sub))[1]
        require(self.states.keys() == rates.keys(), "Each state must have one rate equation", block)
        require(not self.states or laws, "Give an inventory equation for conservation", block)
        for law in laws:
            check_law(law, {**constants, **self.states}, initial, rates)
            self.laws[law["name"]] = law.span.line

    def evaluate(self, inputs, schedule, steps, *, trace=None):
        if trace is not None:
            trace.begin(self, inputs)
        params = dict(inputs)
        for key, fn in self.parameters.items():
            params[key] = fn(params)
        dual = {key: Jet(value, point(0)) for key, value in params.items()}

        def outputs(state, time):
            env = {**(dual if isinstance(time, Jet) else params), **state, "t": time}
            for (lo, hi), (a, b, span) in self.boundaries.items():
                env[lo], env[hi] = a(env), b(env)
                left = env[lo].value if isinstance(time, Jet) else env[lo]
                right = env[hi].value if isinstance(time, Jet) else env[hi]
                if left.hi >= right.lo:
                    error = Unresolved("Moving domain faces cannot be proven ordered")
                    error.span = span
                    raise error
            for key, fn in self.outputs.items():
                env[key] = fn(env)
            return env

        def field(state, time):
            env = outputs(state, time)
            return {name: fn(env) for name, fn in self.rates.items()}

        state = {k: fn(params) for k, fn in self.initial.items()}
        t = self.start
        results = {}
        for time in sorted(schedule):
            if self.states and time != t:
                h = (time - t) / steps
                for _ in range(steps):
                    state = advance(field, state, t, h, trace=trace)
                    t += h
            env = outputs(state, point(time))
            for key, target in schedule[time].items():
                results[key] = env[target]
        return results
