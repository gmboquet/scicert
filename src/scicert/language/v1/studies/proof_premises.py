"""Host-side specialization of the normalized reservoir theorem.

Only a dimensionally checked System reaches this matcher. Polynomial identities
here are restricted to products, exact constant divisors and small powers.
The report is a translation witness, never a proof of the host translation.
"""
from __future__ import annotations

from fractions import Fraction
from importlib.resources import files

from scicert.core.codec import raw_digest
from ..ast import LanguageError, export
from ..modules import digest
from ..physical_source import _literal, _record
from ..types import unit_info
from .balance import wire
from .enclosure import Interval

TANK = "SciCert.Dynamics.TankRange."
STEP = "SciCert.Dynamics.EnclosedStep."
ANALYTIC = ("balances", "unique_upper", "unique_solution", "all_endpoints", "solution_endpoint")
STEPS = ("advance", "member_valid")
FALLBACK = STEP + "advance"
VOLUME = unit_info("m^3")[0]
DISCHARGE = unit_info("m^3/s")[0]
RATE = unit_info("1/s")[0]
HOST = ["The host lowered the original dimensional equations to the reported SI values.",
        "The inputs and step records refer to the selected source, trial and times."]
CONDITIONS = [
    "A trajectory exists on each step. Its value and velocity are continuous on the closed step.",
    "Velocity and acceleration are its successive derivatives on the interior.",
    "Initial state and rate are enclosed. The rate and acceleration ranges hold throughout the step.",
]


class _Outside(Exception):
    pass


def _term(node, names):
    """Canonical SI coefficient and a sorted multiset of at most four symbolic factors."""
    if node.kind in {"number", "quantity"}:
        return _literal(node).reference_value, ()
    if node.kind == "name" and node["name"] in names:
        return names[node["name"]]
    if node.kind == "unary" and node["op"] in {"+", "-"}:
        coefficient, factors = _term(node["operand"], names)
        return (-coefficient if node["op"] == "-" else coefficient), factors
    if node.kind != "binary" or node["op"] not in {"*", "/", "^"}:
        raise _Outside
    left, a = _term(node["left"], names)
    right, b = _term(node["right"], names)
    if node["op"] == "*":
        value, factors = left * right, tuple(sorted((*a, *b)))
    elif node["op"] == "/" and not b and right != 0:
        value, factors = left / right, a
    elif node["op"] == "^" and not b and right in (1, 2):
        value, factors = left ** int(right), a * int(right)
    else:
        # Cancelling a variable divisor would erase a possible singularity.
        raise _Outside
    if len(factors) > 4 or max(value.numerator.bit_length(), value.denominator.bit_length()) > 4096:
        raise _Outside
    return value, factors


def _units(members):
    result = {}
    for name, term in members.items():
        unit = term["type"]["args"][0]
        dimension, scale = unit_info(unit)
        result[name] = {"written": unit, "to_si": wire(Fraction(scale)), "dimension": list(dimension)}
    return result


def _location(node):
    return export(node.span)


class Match:
    """One immutable system and one monotone applicability decision per trace."""

    def __init__(self, system):
        self.system = system
        self.roles, self.facts = {}, []
        self.first = None
        self.lower = None
        self.rate = None
        self._inspect()

    def fail(self, premise, node, action, **details):
        if self.first is None:
            self.first = {"premise": premise, "span": _location(node), "remedy": action, **details}

    def evidence(self, premise, node, **data):
        self.facts.append({"premise": premise, "span": _location(node), **data})

    def _inspect(self):
        s = self.system
        members = s.block["members"]
        properties = {m["name"]: m["value"] for m in members if m.kind == "property"}
        variables = {m["name"]: m for m in members if m.kind == "model_variable"}
        if len(s.states) != 2:
            return self.fail("states", s.block, "Use the general enclosure argument for a different state space.")
        if s.start != 0 or s.end <= s.start:
            return self.fail("domain", properties["domain"], "Justify a time translation or select a theorem "
                             "with the declared initial time.", start_si=wire(s.start), end_si=wire(s.end))
        self.evidence("domain", properties["domain"], start_si=wire(s.start), end_si=wire(s.end))
        if s.boundaries:
            return self.fail("boundaries", properties["boundaries"],
                             "Supply a boundary-flux argument for the moving domain.")
        self.evidence("boundaries", s.block, moving_faces=[], condition="Closed pair with internal transfer only")
        units = _units(variables)
        if set(s.states.values()) != {VOLUME}:
            return self.fail("units", s.block, "Bind both stores to physical volumes in SI coordinates.", units=units)
        self.evidence("units", s.block, fields=units)
        initial = _record(properties["initial"])
        try:
            values = {k: _term(n, {}) for k, n in initial.items()}
        except _Outside:
            values = {}
        if set(values.values()) != {(1, ()), (0, ())}:
            return self.fail("initial", properties["initial"], "Check the initial inventory in cubic metres. "
                             "Other initial data need a different solution or an explicitly justified rescaling.",
                             volumes_si={k: wire(value) for k, (value, factors) in values.items() if not factors})
        upper = next(k for k, v in values.items() if v[0] == 1)
        lower = next(k for k in initial if k != upper)
        self.roles.update(upper=upper, lower=lower)
        self.evidence("initial", properties["initial"], volumes_si={upper: "1/1", lower: "0/1"})
        if len(s.outputs) != 3 or list(s.dimensions.values()).count(DISCHARGE) != 1:
            return self.fail("outputs", s.block, "Identify one discharge and one reading per reservoir.")
        names = {k: (Fraction(1), (k,)) for k in (*s.states, *s.inputs, *s.parameters)}
        rates = [k for k in (*s.inputs, *s.parameters) if tuple(units[k]["dimension"]) == RATE]
        if not rates:
            return self.fail("rate_binding", s.block, "Declare a constant inverse-time input or parameter.")
        seen = set()
        for key in s.outputs:
            item = variables[key]
            try:
                term = _term(item["value"], names)
            except _Outside:
                return self.fail("transformation", item, "Retain exact products and constant denominators. "
                                 "Use separate evidence for cancellation, time dependence or additional terms.")
            names[key] = term
            if s.dimensions[key] == DISCHARGE:
                candidates = [k for k in rates if term[1] == tuple(sorted((k, upper, upper)))]
                if len(candidates) != 1 or term[0] != 1:
                    return self.fail("transfer", item, "Check the draining store, quadratic power and unit "
                                     "normalizer of one cubic metre.", coefficient_si=wire(term[0]),
                                     factors=list(term[1]))
                self.rate, = candidates
                self.roles.update(rate=self.rate, discharge=key)
                self.evidence("transfer", item, coefficient_si=wire(term[0]), factors=list(term[1]))
            elif s.dimensions[key] == VOLUME and term in ((1, (upper,)), (1, (lower,))):
                state = term[1][0]
                seen.add(state)
                self.roles["upper_output" if state == upper else "lower_output"] = key
            else:
                return self.fail("outputs", item, "Justify the measurement transformation independently.")
        if seen != {upper, lower}:
            return self.fail("outputs", s.block, "Read both distinct physical stores.")
        self.evidence("outputs", s.block, bindings=dict(self.roles))
        self.evidence("rate_binding", variables[self.rate], role=variables[self.rate]["role"],
                      name=self.rate, unit=units[self.rate])
        rate = names[self.roles["discharge"]]
        for rule in (m for m in members if m.kind == "equation"):
            left, right = rule["left"], rule["right"]
            if left.kind != "call":
                # System.check_law already required zero initial and derivative residuals.
                if (len(s.laws) != 1 or left.kind != "binary" or left["op"] != "+"
                        or {left["left"].get("name"), left["right"].get("name")} != {upper, lower}):
                    return self.fail("inventory", rule, "Supply the sum of both stores as the conserved inventory.")
                try:
                    target = _term(right, {})
                except _Outside:
                    target = None
                if target != (1, ()):
                    return self.fail("inventory", rule, "Bind the inventory to one cubic metre.")
                self.evidence("inventory", rule, volume_si="1/1")
                continue
            state = left["arguments"][0]["value"]["name"]
            try:
                flux = _term(right, names)
            except _Outside:
                flux = None
            if flux != ((-1 if state == upper else 1), rate[1]):
                return self.fail("signed_flux", rule, "Use the same internal discharge with opposite signs. "
                                 "An external flux requires its own balance and theorem.", state=state)
            self.evidence("signed_flux", rule, state=state, sign=-1 if state == upper else 1)
        self.lower = {upper: False, lower: True}

    def bind(self, inputs):
        if self.first:
            return None
        s = self.system
        entry = next(m for m in s.block["members"] if m["name"] == self.rate)
        if set(inputs) != set(s.inputs) or any(type(value) is not Interval for value in inputs.values()):
            return self.fail("parameter_binding", entry, "Bind every declared input exactly once in SI units.")
        params = dict(inputs)
        try:
            for key, evaluate in s.parameters.items():
                params[key] = evaluate(params)
        except (LanguageError, ArithmeticError):
            return self.fail("parameter_domain", entry, "Show the parameter expression is defined over the full box.")
        rate = params[self.rate]
        if rate.lo != rate.hi or rate.lo <= 0:
            return self.fail("positive_singleton_rate", entry, "Retain the interval enclosure. A point argument "
                             "cannot cover an uncertain or nonpositive coefficient.",
                             rate_si=[wire(rate.lo), wire(rate.hi)])
        return rate.lo



def report(match, pin, calls, count, bindings_pin, trials, trace_pin):
    """Keep the interpreter's observations separate from an independent Lean check."""
    from copy import deepcopy

    analytic = match.first is None and calls > 0
    dynamic = bool(match.system.states)
    support = {"source_sha256": pin, "model": match.system.block["name"],
               "model_span": _location(match.system.block),
               "model_ast_sha256": digest(export(match.system.block)),
               "parameter_bindings_sha256": bindings_pin, "steps_sha256": trace_pin}
    evidence = {name: raw_digest(files(__package__).joinpath(name + ".lean").read_bytes())
                for name in ("TankRange", "TankUnique", "EnclosedStep")}
    fallback = {"theorem": FALLBACK, "action": "Retain only the conditional step enclosure and "
                "establish the trajectory and derivative bounds independently.",
                "assumptions": CONDITIONS}
    if not dynamic:
        fallback = {"theorem": None, "action": "Use a static arithmetic or interval argument.",
                    "assumptions": ["Every evaluated expression is defined throughout its input box."]}
    arguments = []
    for name in (*ANALYTIC, *STEPS):
        general = name in STEPS
        theorem = (STEP if general else TANK) + name
        origin = ("EnclosedStep" if general else "TankRange" if name in {"balances", "all_endpoints"}
                  else "TankUnique")
        premises = {
            "balances": ["positive constant k", "nonnegative time", "normalized closed balance"],
            "unique_upper": ["positive constant k", "initial upper volume 1", "continuous upper solution",
                             "upper derivative equals minus k times upper squared on the interior"],
            "unique_solution": ["unique_upper premises", "continuous receiver starting at zero",
                                "equal and opposite interior transfer"],
            "all_endpoints": ["the kernel checks every Sample.valid in the batch"],
            "solution_endpoint": ["unique_solution premises", "Sample.valid and its component flag"],
            "member_valid": ["the kernel checks every Step.valid in the batch", "membership in the batch"],
            "advance": ["Step.valid", *CONDITIONS],
        }[name]
        arguments.append({"theorem": theorem, "theorem_source": origin + ".lean",
                          "theorem_sha256": evidence[origin], "premises": premises,
                          "evidence": support, "host_assumptions": HOST,
                          "route": ("conditional" if general and dynamic else "applicable" if analytic else "unmatched"),
                          "fallback": ("Leave endpoint coverage open." if general else fallback["theorem"])})
    result = {"format": "scicert-enclosed-premises/1", **support, "arguments": arguments,
              "analytic_applicable": analytic, "roles": match.roles, "source_facts": match.facts,
              "first_unmet": match.first, "lost_conclusions": [] if analytic else [TANK + k for k in ANALYTIC],
              "host_assumptions": HOST, "fallback": fallback, "evaluations": calls, "step_count": count,
              "trial_bindings": trials, "omitted_binding_count": calls - len(trials),
              "kernel_checked": False, "physical_validity_established": False}
    # The detailed certificate retains each selected rate and original step.
    # The ordinary view bounds the preview and includes the entire sequence pin.
    return deepcopy({**result, "identity": digest(result)})


def preview(module):
    """Plan from the declared parameter grid alone, without solving or opening assets."""
    from itertools import product
    from math import prod
    from .enclosed import _axes, _parts
    from .step_proof import Trace

    _, props, system, _ = _parts(module)
    trace = Trace(module, collect=False)
    if set(_record(props["unknowns"])) != set(system.inputs):
        trace.begin(system, {})
    else:
        axes, _ = _axes(props["unknowns"], system, {})
        if prod(map(len, axes.values())) > 256:
            raise LanguageError("STUDY_CONTRACT", "Reduce the starting grid to 256 cells", props["unknowns"].span)
        for values in product(*axes.values()):
            trace.begin(system, dict(zip(axes, values, strict=True)))
    return trace.premises()


def refusal(module, error):
    """A dimensional or conservation error precedes any trial or theorem selection."""
    return {"format": "scicert-enclosed-premises/1", "source_sha256": module.source_sha256,
            "analytic_applicable": False, "arguments": [], "kernel_checked": False,
            "physical_validity_established": False, "host_assumptions": list(HOST),
            "first_unmet": {"premise": "typed_model", "code": error.code, "span": export(error.span),
                            "remedy": error.message},
            "lost_conclusions": [TANK + k for k in ANALYTIC] + [STEP + k for k in STEPS],
            "fallback": {"theorem": None, "action": "Correct the original source before requesting a proof."}}
