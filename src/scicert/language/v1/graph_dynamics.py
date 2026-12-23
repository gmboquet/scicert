"""Enclosures of simultaneous lumped balances, on the grid and between steps."""
from __future__ import annotations

from fractions import Fraction as Q

from .ast import LanguageError, Span
from .exact_wire import format_rational as wire
from .graph_arithmetic import Box, Jet, evaluate, exponential

ZERO = Box.point(0)
ONE = Box.point(1)


def need(row, condition, code, reason, **evidence):
    if condition:
        return
    error = LanguageError("GRAPH_" + code, reason, Span(**row["span"]))
    error.source_sha256 = row["source_sha256"]
    error.evidence = {"operation": row["operation"], "member": row["name"], **evidence}
    raise error


def _check(row, value, code):
    need(row, value is True, "OPEN_" + code if value is None else code,
         f'{row["name"]} is not established over the entire state enclosure')


def _vector(values):
    return {k: v.wire() for k, v in values.items()}


def _inflate(start, reachable, old):
    """Inflate only the moving endpoints, preserving exact one-sided faces."""
    width = reachable.hi - reachable.lo
    extra = max(width / 4, Q(1, 2**100))
    return Box(reachable.lo - extra if reachable.lo < old.lo else old.lo,
               reachable.hi + extra if reachable.hi > old.hi else old.hi).hull(start)


class Dynamics:
    """A single solve evaluated in original equation order against immutable stage states."""

    def __init__(self, graph, rows, request, charge):
        self.charge, self.rows = charge, rows
        self.request = request
        self.solve = rows[request["fields"]["solution"]]
        fields = self.solve["fields"]
        self.method = rows[fields["method"]]
        self.iterations = fields["iterations"]
        self.equations = {rows[k]["fields"]["field"]: rows[k] for k in fields["equations"]}
        self.guards = [rows[k] for k in fields["guards"]]
        self.ledgers = [rows[k] for k in fields["boundaries"]]
        self.states = list(self.equations)
        self.initial = {key: rows[key]["fields"]["initial"] for key in self.states}
        self.members = set(request["simulation"]["members"])
        self.laws, self.summaries = [], []
        used_helpers = {symbol for key in self.members | {request["name"]} for symbol in rows[key]["helpers"]}
        self.helpers = {key: expr for key, expr in graph.get("simulation_helpers", {}).items() if key in used_helpers}
        for row in graph["nodes"]:
            if row["name"] not in self.members:
                continue
            if row["operation"] in ("law", "exponential"):
                self.laws.append(row)
            if row["operation"] == "summary":
                self.summaries.append(row)
        need(self.solve, 1 <= len(self.states) <= 16 and self.iterations <= 128,
             "SYSTEM_LIMIT", "Use up to 16 coupled states and at most 128 implicit iterations")
        need(self.method, self.method["fields"]["space"] == "lumped", "SPACE",
             "A spatial solve needs a mesh, face fluxes and a separate stability argument")
        need(self.solve, self.ledgers and self.guards, "COVERAGE", "Supply guards and inventory ledgers")
        for row in self.ledgers:
            need(row, row["fields"]["family"] == "ledger", "BOUNDARY",
                 "Bind the signed net flux and corresponding inventory on a lumped control volume")
            if "inventory" not in row["fields"]:
                rates = [eq["field_types"]["rate"] for eq in self.equations.values()]
                need(row, len(self.ledgers) == 1 and all(t == row["field_types"]["value"] for t in rates)
                     and all(rows[k]["dimension"] == rows[self.states[0]]["dimension"] for k in self.states),
                     "BOUNDARY", "A mixed system needs separate dimensioned inventory ledgers")
        need(self.solve, len({b["fields"]["part"] for b in self.ledgers}) == len(self.ledgers),
             "BOUNDARY", "Each inventory needs a distinct ledger part")
        self._covered()
        self.constants = {}
        for key, expr in self.helpers.items():
            self.constants[key] = evaluate(expr, self.constants, self.solve, charge)

    def _covered(self):
        accounted = set()
        for ledger in self.ledgers:
            if "inventory" not in ledger["fields"]:
                accounted.update(self.states)
                continue
            todo = [d["name"] for d in ledger["dependencies"] if d["field"] == "inventory"]
            seen = set()
            while todo:
                key = todo.pop()
                if key in seen:
                    continue
                seen.add(key)
                row = self.rows[key]
                if key in self.states:
                    accounted.add(key)
                elif row["operation"] in ("law", "exponential"):
                    todo.extend(d["name"] for d in row["dependencies"])
        need(self.solve, set(self.states) == accounted, "BOUNDARY",
             "Each stock needs an independent inventory check", uncovered=sorted(set(self.states) - accounted))

    def _eval(self, row, field, env):
        return evaluate(row["fields"][field], env, row, self.charge)

    def environment(self, inputs, states, *, guards=False):
        env = {**self.constants, **inputs, **states}
        for law in self.laws:
            if guards and (contract := law.get("component")):
                ports = {"$port_" + p: env[k] for p, k in contract["ports"].items()}
                _check(law, evaluate(contract["applies"], {**self.constants, **ports}, law, self.charge),
                       "APPLICABILITY")
            if law["operation"] == "law":
                value = self._eval(law, "value", env)
            else:
                value = exponential(self._eval(law, "argument", env), law, self.charge)
            env[law["name"]] = value
        if guards:
            for row in self.guards:
                _check(row, self._eval(row, "test", env), "GUARD")
        return env

    def static(self, inputs):
        """Expose only closure values independent of time and the state trajectory."""
        env = {**self.constants, **inputs}
        for law in self.laws:
            if all(d["name"] in env for d in law["dependencies"]):
                env[law["name"]] = (self._eval(law, "value", env) if law["operation"] == "law"
                                    else exponential(self._eval(law, "argument", env), law, self.charge))
        return env

    def rhs(self, env):
        return {k: self._eval(eq, "rate", env) for k, eq in self.equations.items()}

    def observe(self, env):
        return {r["name"]: self._eval(r, "value", env) for r in self.summaries}

    def _tube(self, inputs, start, h):
        """Prove a self-map for all elapsed times in the slice, plus a contraction bound.

        The same box contains the explicit Euler endpoint, the true solution
        and the backward Euler fixed point. A finite iteration alone proves none of these.
        """
        tube = start
        interval = Box(0, h)
        for count in range(1, 17):
            self.charge(self.solve, 4 * len(start))
            rates = self.rhs(self.environment(inputs, tube))
            image = {k: start[k] + interval * f for k, f in rates.items()}
            if all(v.subset(tube[k]) for k, v in image.items()):
                break
            tube = {k: _inflate(start[k], image[k], v) for k, v in tube.items()}
        else:
            need(self.method, False, "STEP", "Cannot enclose one step. Shorten the grid interval.",
                 step_s=wire(h), state_si=_vector(start))
        jets = {k: Jet(v, {k: ONE}) for k, v in tube.items()}
        jac = self.rhs(self.environment(inputs, jets))
        weights = {k: max(Q(1), start[k].mag) for k in start}
        norm = Q(0)
        for i, row in jac.items():
            if isinstance(row, Jet):
                self.charge(self.solve, 3 * len(row.derivatives))
                # Upper endpoint of the outward rounded scaled row sum.
                bound = ZERO
                for j, derivative in row.derivatives.items():
                    bound += Box.point(derivative.mag) * weights[j] / weights[i]
                norm = max(norm, bound.hi)
        factor = (Box.point(h) * norm).hi
        need(self.method, factor < 1, "STABILITY",
             "The step times the scaled derivative bound must be below one. Refine before updating.",
             step_s=wire(h), contraction_upper=wire(factor))
        # Run all physical assumptions on the image rather than the artificial padding.
        env = self.environment(inputs, image, guards=True)
        return image, env, count, factor

    def _iterate(self, inputs, grid, continuous, h, scheme, start):
        together = {k: grid[k].hull(continuous[k]) for k in self.states}
        image, enclosed, passes, factor = self._tube(inputs, together, h)
        exact = {k: continuous[k] + h * v for k, v in self.rhs(enclosed).items()}
        if scheme == "euler":
            used = 1
            new = {k: grid[k] + h * v for k, v in self.rhs(start).items()}
        else:
            # The implicit root lies in the self-map image. Intersections
            # retain every root even if the iteration budget is exhausted.
            new = image
            for used in range(1, self.iterations + 1):
                self.charge(self.solve, 3 * len(grid))
                rates = self.rhs(self.environment(inputs, new))
                tighter = {k: new[k].intersect(grid[k] + h * v) for k, v in rates.items()}
                need(self.solve, all(v is not None for v in tighter.values()),
                     "IMPLICIT", "Empty intersection in backward Euler inclusion")
                if new == tighter:
                    break
                new = tighter
        return new, exact, image, enclosed, {
            "inclusion_passes": passes, "contraction_upper": wire(factor), "iterations": used}

    def _advance(self, inputs, grid, continuous, h, scheme, elapsed, selection):
        start = self.environment(inputs, grid, guards=True)
        if selection and all(v.lo == v.hi for v in inputs.values()):
            from .graph_affine import advance
            step = advance(self, inputs, grid, continuous, h, scheme, elapsed, selection)
        else:
            step = self._iterate(inputs, grid, continuous, h, scheme, start)
        new, exact, image, enclosed, calculation = step
        end = self.environment(inputs, new, guards=True)
        flux = start if scheme == "euler" else end
        residuals = {}
        for key, rate in self.rhs(flux).items():
            residual = new[key] - grid[key] - h * rate
            need(self.equations[key], residual.lo <= 0 <= residual.hi, "STEP_RESIDUAL",
                 "The update does not enclose a solution to its signed balance", residual_si=residual.wire())
            residuals[key] = residual.wire()
        budgets = {}
        for ledger in self.ledgers:
            if "inventory" in ledger["fields"]:
                before = self._eval(ledger, "inventory", start)
                after = self._eval(ledger, "inventory", end)
                limit = Q(ledger["residual_limit_si"])
            else:
                before, after = sum(grid.values(), ZERO), sum(new.values(), ZERO)
                limit = Q(0)
            supply = h * self._eval(ledger, "value", flux)
            gap = after - before - supply
            # For a single state sharing the exact signed rate, the same
            # flux appears in both the update and the net-input identity.
            # Subtracting two independent interval copies loses that fact.
            # Keep the raw check as well as the algebraic cancellation.
            shared = ("inventory" not in ledger["fields"] and len(self.states) == 1 and
                      self.equations[self.states[0]]["fields"]["rate"] == ledger["fields"]["value"])
            unpaired = gap
            if shared and gap.lo <= 0 <= gap.hi:
                gap = ZERO
            record = {"unpaired_residual_si": unpaired.wire(), "identical_flux": shared,
                      "inventory_before_si": before.wire(), "inventory_after_si": after.wire(),
                      "net_input_si": supply.wire(), "residual_si": gap.wire(), "limit_si": wire(limit)}
            need(ledger, gap.lo <= limit and gap.hi >= -limit, "CONSERVATION",
                 "Inventory change and integrated net input disagree beyond the declared residual", **record)
            record["status"] = "ENCLOSED" if gap.mag <= limit else "INCONCLUSIVE"
            budgets[ledger["name"]] = record
        self.charge(self.solve, len(self.states) * 9 + len(self.ledgers) * 5)
        details = {**calculation,
                   "grid_si": _vector(new), "end_si": _vector(exact), "tube_si": _vector(image),
                   "update_residuals_si": residuals, "ledgers": budgets}
        return new, exact, end, enclosed, details

    def integrate(self, inputs, h, count, scheme, path, level, trace, selection=None):
        """Produce a discrete sample sequence and continuous enclosures on identical support."""
        initial = {key: inputs[source] for key, source in self.initial.items()}
        grid = continuous = initial
        opening = self.environment(inputs, initial, guards=True)
        observations = {key: [value] for key, value in self.observe(opening).items()}
        intervals = {key: [] for key in observations}
        points = {key: [values[0]] for key, values in observations.items()}
        peak = {key: ZERO for key in self.states}
        ledger_peak, open_ledgers = {}, set()
        max_contraction = Q(0)
        for index in range(count):
            self.charge.site = {"level": level, "path": path, "step": index + 1, "step_s": wire(h)}
            grid, continuous, end, enclosed, details = self._advance(inputs, grid, continuous, h, scheme, index * h, selection)
            exact = self.environment(inputs, continuous, guards=True)
            for name, values in ((observations, end), (intervals, enclosed), (points, exact)):
                for key, value in self.observe(values).items():
                    name[key].append(value)
            for key, state in grid.items():
                peak[key] = peak[key].hull(state - continuous[key])
            if details["contraction_upper"] is None:
                max_contraction = None
            else:
                max_contraction = max(max_contraction, Q(details["contraction_upper"]))
            for key, item in details["ledgers"].items():
                gap = Box(*map(Q, item["residual_si"]))
                ledger_peak[key] = ledger_peak.get(key, gap).hull(gap)
                if item["status"] != "ENCLOSED":
                    open_ledgers.add(key)
            trace.append({"operation": "step", **self.charge.site, **details, "scheme": scheme,
                          "work": self.charge.work, "solve": self.solve["identity"],
                          "guards": [r["identity"] for r in self.guards],
                          "closure_ranges_si": _vector({r["name"]: enclosed[r["name"]] for r in self.laws}),
                          "summary_si": _vector({k: v[-1] for k, v in observations.items()})})
        record = {"path": path, "opening_si": _vector(initial), "grid_si": _vector(grid),
                  "continuous_end_si": _vector(continuous), "grid_minus_continuous_si": _vector(peak),
                  "max_contraction": None if max_contraction is None else wire(max_contraction), "residuals_si": _vector(ledger_peak),
                  "open_ledgers": sorted(open_ledgers), "guards": "ENCLOSED"}
        return record, observations, intervals, points
